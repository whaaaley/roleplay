package checker

import (
	"maps"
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
	// latest is the number of that request, and unsure says that another one may have run after it, such as one in an if.
	latest int
	unsure bool
	// timed says that the time was given.
	timed bool
	// expecting says that this stands behind expect, and compared of which requests one is about the answer. 0 stands for
	// a function.
	expecting bool
	compared  map[int]bool
	// every says that the test is about every case, and given what it goes through. begun says that a line other than given stands above.
	every, begun bool
	given        []program.Parameter
}

func (s *scope) test(line *tree.Node) program.Step {
	in := s.block()
	// A test begins with an empty database, so it sees no row that was made outside of it.
	in.names, in.trial = map[string]name{}, &trial{at: map[*tree.Node]int{}, compared: map[int]bool{}, every: slices.ContainsFunc(line.Block, typed)}
	steps := in.steps(line.Block, false)
	for i, step := range steps {
		if table, ours := step.(program.Someone); ours {
			table.Then = steps[i+1:]
			steps = append(steps[:i:i], table)
			break
		}
	}
	if in.trial.every {
		return in.everyCase(line, steps)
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

// typed says whether this is a given with a type.
func typed(line *tree.Node) bool {
	return line.Kind == tree.Phrase && line.Word == "given" && slices.ContainsFunc(line.Parts, func(part *tree.Node) bool { return part.Kind == tree.Label })
}

// everyCase ends a test about every case. What nobody looks at isn't covered there, so one expect about what came of it is enough.
func (s *scope) everyCase(line *tree.Node, steps []program.Step) program.Step {
	if s.trial.asks == 0 && s.trial.rows {
		fail(line, "nobody asks for anything in this test. One about a function alone has no rows")
	}
	if len(s.trial.compared) == 0 {
		fail(line, "a test needs an expect that compares what came of it, such as an answer or a row that is read below the request, with a value known without it")
	}
	made := program.Test{Title: line.Parts[0].Word, Steps: steps, Given: s.trial.given, Called: map[any]string{}, Names: map[string]bool{}}
	if s.trial.rows || s.trial.asks > 0 {
		made.Tables = s.stands()
	}
	for word, table := range s.tables {
		made.Called[table] = word
	}
	for word, enum := range s.enums {
		made.Called[enum] = word
	}
	within(line, made.Names)
	return made
}

// stands gives all tables of the program, in the order they stand there.
func (s *scope) stands() []*program.Table {
	made := []*program.Table{s.tables["User"]}
	if s.waiting == nil {
		for _, word := range slices.Sorted(maps.Keys(s.tables)) {
			if word != "User" {
				made = append(made, s.tables[word])
			}
		}
		return made
	}
	for _, file := range s.waiting.files {
		for _, line := range file.waiting.lines["table"] {
			if table := file.tables[line.Parts[0].Word]; table != made[0] {
				made = append(made, table)
			}
		}
	}
	return made
}

// within notes all names that stand in these lines.
func within(node *tree.Node, names map[string]bool) {
	if node == nil {
		return
	}
	names[node.Word] = true
	within(node.Of, names)
	for _, part := range slices.Concat(node.Parts, node.Block) {
		within(part, names)
	}
}

// forks reads an if of a test. Nothing ends there, so below it all goes on as above. In a test with rows of its own it has to hold, since it is clear what happens there.
func (s *scope) forks(line, head *tree.Node) program.Step {
	s.settled(head)
	s.trial.expecting = !s.trial.every
	holds, name, nothing := s.holds(head)
	s.trial.expecting = false
	inner, latest := s.block(), s.trial.latest
	if name != "" && !nothing {
		inner.ruleOut(name)
	}
	inner.narrow(head, true)
	steps := inner.steps(line.Block, false)
	if s.trial.every {
		s.perhaps(latest)
	}
	return program.If{Holds: holds, Steps: steps, Line: line.Place.Line, At: lines(line), Must: !s.trial.every}
}

// plays reads a role behind in, such as asker.id in editor(design.id), or says that there is none.
func (s *scope) plays(node *tree.Node) (program.Value, bool) {
	of := bare(node.Parts[1])
	if of.Kind != tree.Brackets || of.Word != "(" || of.Of == nil || of.Of.Kind != tree.Name || s.roles[of.Of.Word] == nil {
		return nil, false
	}
	if s.trial == nil {
		fail(of, "only a test asks whether somebody has a role. In a program it stands under can")
	}
	role := s.roles[of.Of.Word]
	s.home(of.Of.Word)
	if role.Take == "holder" {
		fail(of, "%s is whoever sends a secret, and no person has it for good", role.Name)
	}
	who, kind := s.value(node.Parts[0])
	if table := pointsTo(kind); table == nil || table.Name != "User" {
		fail(node.Parts[0], "a user has to stand here, and this is %s", called(kind))
	}
	if len(of.Parts) != 1 {
		fail(of, "%s takes 1, and here stand %d", role.Name, len(of.Parts))
	}
	given, kind := s.value(of.Parts[0])
	if optional, ours := kind.(program.Optional); ours {
		kind = optional.Of
	}
	if pointsTo(kind) != role.Of {
		fail(of.Parts[0], "%s takes the id of a %s, and this is %s", role.Name, role.Of.Name, called(kind))
	}
	s.trial.rows, s.trial.at[of] = true, s.trial.asks
	tests, _ := s.against(node.Parts[0], of)
	return program.Plays{Who: who, Role: role, Of: given, Tests: tests}, true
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

// perhaps says that what was read since this request doesn't always run.
func (s *scope) perhaps(latest int) {
	if s.trial != nil && s.trial.latest != latest {
		s.trial.unsure = true
	}
}

// since gives the number of the last request.
func (s *scope) since() int {
	if s.trial == nil {
		return 0
	}
	return s.trial.latest
}

// again asks the last request once more, with the same number.
func (s *scope) again(node *tree.Node) (program.Value, program.Type) {
	if s.trial == nil {
		fail(node, "again stands only in a test")
	}
	if s.trial.unsure {
		fail(node, "nobody knows here which request came last, since one of them doesn't always run")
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
	return program.Again{Number: s.trial.asks}, program.Answer{Gives: s.trial.last.Gives}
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
