package checker

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// trial is what is known so far about the test whose lines are read.
type trial struct {
	// asks counts the requests so far, and requests are those that need an expect about their answer.
	asks     int
	requests []*tree.Node
	// at says of each request its number, and of each read, list and count how many came before it.
	at map[*tree.Node]int
	// rows says that the test makes some or looks at some.
	rows bool
	// last is the procedure that was asked last, or nil.
	last *program.Procedure
	// timed says that the time was given.
	timed bool
	// expecting says that this stands behind expect, and compared of which requests one is about the answer. 0 stands for
	// a function.
	expecting bool
	compared  map[int]bool
}

func (s *scope) test(line *tree.Node) program.Step {
	in := s.block()
	// A test begins with an empty database, so it sees no row that was made outside of it.
	in.names, in.trial = map[string]name{}, &trial{at: map[*tree.Node]int{}, compared: map[int]bool{}}
	steps := in.steps(line.Block, false)
	for i, step := range steps {
		if table, ours := step.(program.Someone); ours {
			table.Then = steps[i+1:]
			steps = append(steps[:i:i], table)
			break
		}
	}
	var needs []int
	for _, request := range in.trial.requests {
		at := in.trial.at[request]
		if !in.trial.compared[at] {
			fail(request, "an expect has to compare the answer to this request with something known before it")
		}
		needs = append(needs, at)
	}
	if in.trial.asks == 0 {
		if in.trial.rows {
			fail(line, "nobody asks for anything in this test. One about a function alone has no rows")
		}
		if !in.trial.compared[0] {
			fail(line, "a test needs an expect that compares what a function gives with a value known without one, or somebody who asks")
		}
		needs = []int{0}
	}
	return program.Test{Title: line.Parts[0].Word, Steps: steps, Needs: needs}
}

// judged says whether a condition stands in this value, other than in what a function takes.
func (s *scope) judged(node *tree.Node) bool {
	if node != nil && s.ours(node) {
		return false
	}
	return s.within(node, func(node *tree.Node) bool {
		return judges(node) || node.Kind == tree.Name && s.names[node.Word].judged
	})
}

// ours says whether this uses a function of the program.
func (s *scope) ours(node *tree.Node) bool {
	return node.Kind == tree.Brackets && node.Word == "(" && node.Of != nil && s.functions[node.Of.Word] != nil
}

// judges says whether this is a condition.
func judges(node *tree.Node) bool {
	if node.Kind == tree.Brackets && node.Word == "(" && node.Of != nil {
		return node.Of.Word == "every"
	}
	return node.Kind == tree.Symbol && slices.Contains([]string{"==", "!=", "<", "<=", ">", ">=", "in", "&&", "||", "!"}, node.Word)
}

// within says whether this is so for a value, or for one it is made of.
func (s *scope) within(node *tree.Node, is func(*tree.Node) bool) bool {
	if node == nil {
		return false
	}
	if is(node) {
		return true
	}
	inside := func(node *tree.Node) bool { return s.within(node, is) }
	if node.Kind == tree.Symbol && node.Word == "." {
		// Behind the dot stands the name of a field, which can be called like a value.
		return inside(node.Parts[0])
	}
	if node.Kind == tree.Phrase && node.Word == "pick" {
		return inside(node.Of)
	}
	return inside(node.Of) || slices.ContainsFunc(node.Parts, inside)
}

// settled refuses a condition that is true or false before the test runs.
func (s *scope) settled(node *tree.Node) {
	if s.trial == nil {
		return
	}
	if node = bare(node); node.Kind == tree.Name && (node.Word == "true" || node.Word == "false") {
		fail(node, "in a test no condition is simply %s, since that is settled before it runs", node.Word)
	}
}

// again asks the last request once more, with the same number.
func (s *scope) again(node *tree.Node) (program.Value, program.Type) {
	if s.trial == nil {
		fail(node, "again stands only in a test")
	}
	if s.trial.last == nil {
		fail(node, "again sends the last request once more, and nobody has asked for anything yet")
	}
	if s.tabled {
		fail(node, "someone asks is the only question in its test")
	}
	s.trial.asks++
	s.trial.at[node] = s.trial.asks
	s.trial.requests = append(s.trial.requests, node)
	return program.Again{}, program.Answer{Gives: s.trial.last.Gives}
}

// already reads the rows behind AlreadyDone.
func (s *scope) already(node *tree.Node) (program.Value, program.Type) {
	if s.trial == nil {
		fail(node, "AlreadyDone is the answer to a request that comes a second time, so its rows stand only in a test")
	}
	made := program.Already{Rows: []program.Value{}}
	for _, part := range node.Parts {
		value, kind := s.value(part)
		if pointsTo(kind) == nil {
			fail(part, "behind AlreadyDone stand the rows that were added, and this is %s", called(kind))
		}
		made.Rows = append(made.Rows, value)
	}
	return made, program.Outcome{}
}
