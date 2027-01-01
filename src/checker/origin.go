package checker

import (
	"maps"
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// origin says where a value of a test comes from.
type origin struct {
	// answers are the numbers of the requests whose answer it holds, and 0 stands for a function.
	answers map[int]bool
	// latest is the last request that came before it was read.
	latest int
	// packed says that an answer was put into a set or a list of the test's own, where other things can stand beside it.
	packed bool
	// stored is the last request above the read that it is a part of, and mixed says that it was put into something of the test's own.
	stored int
	mixed  bool
}

// and puts the origins of two parts together.
func (o *origin) and(other origin) {
	if len(other.answers) > 0 && o.answers == nil {
		o.answers = map[int]bool{}
	}
	maps.Copy(o.answers, other.answers)
	o.latest, o.packed = max(o.latest, other.latest), o.packed || other.packed
	o.stored, o.mixed = max(o.stored, other.stored), o.mixed || other.mixed
}

// beside adds where a value comes from that only helped to find or make this one, as in where { title: answer.title } or in
// what sum works out for each item. When an answer did, the comparison is about more than one thing, or never looks at it.
func (o *origin) beside(other origin) {
	for at := range other.answers {
		other.packed = other.packed || at > 0
	}
	other.stored, other.mixed = 0, false
	o.and(other)
}

// from finds out where a value comes from. Only a few ways of going on with an answer leave a part of it: a name, a field,
// pick, where, limit, newest, first, rest, length, start, asText, each, sum, every and working with a number. All else makes something
// of it that is the test's own.
func (s *scope) from(node *tree.Node) origin {
	var made origin
	if node == nil || s.trial == nil {
		return made
	}
	node = bare(node)
	part := func(of *tree.Node) { made.and(s.from(of)) }
	at, begins := s.trial.at[node]
	switch {
	case begins && (node.Kind == tree.Symbol || node.Kind == tree.Name):
		// What was handed in isn't part of the answer, and the procedure may not even have looked at it.
		return origin{answers: map[int]bool{at: true}, latest: at}
	case node.Kind == tree.Name:
		return s.names[node.Word].from
	case node.Kind == tree.Symbol && node.Word == ".":
		// Behind the dot stands the name of a field, which can be called like a value.
		part(node.Parts[0])
		return made
	case node.Kind == tree.Phrase && node.Word == "pick" && node.Of != nil:
		part(node.Of)
		return made
	case node.Kind == tree.Phrase && slices.Contains([]string{"where", "limit", "newest"}, node.Word) && node.Of != nil:
		part(node.Of)
		for _, one := range node.Parts {
			made.beside(s.from(one))
		}
		return made
	case begins && node.Kind == tree.Brackets:
		// A role is looked up in the rows, like a read.
		made.beside(s.from(node.Parts[0]))
		made.latest, made.stored = max(made.latest, at), at
		return made
	case begins && node.Kind == tree.Phrase:
		return origin{latest: at, stored: at}
	case node.Kind == tree.Brackets && node.Word == "(" && node.Of != nil && node.Of.Kind == tree.Name && !s.ours(node):
		return s.fromWord(node)
	case node.Kind == tree.Symbol && slices.Contains([]string{"-", "*", "/", "%"}, node.Word), node.Kind == tree.Symbol && s.numeric(node):
		for _, one := range node.Parts {
			part(one)
		}
		return made
	}
	if s.ours(node) {
		made.answers = map[int]bool{0: true}
	}
	part(node.Of)
	for _, one := range node.Parts {
		part(one)
	}
	made.packed = made.packed || len(made.answers) > 0
	made.mixed = made.mixed || made.stored > 0
	return made
}

// fromWord finds out where that comes from which a word of the language with ( ) gives.
func (s *scope) fromWord(node *tree.Node) origin {
	parts := node.Parts
	if len(parts) == 0 {
		return origin{}
	}
	if !slices.Contains([]string{"each", "sum", "every"}, node.Of.Word) {
		// The first is what is looked at, and the others say how far.
		made := s.from(parts[0])
		for _, one := range parts[1:] {
			made.beside(s.from(one))
		}
		return made
	}
	if parts[0].Word == "of" && len(parts[0].Parts) == 2 {
		made := s.from(parts[0].Parts[1])
		for _, one := range parts[1:] {
			made.beside(s.from(one))
			made.packed = made.packed || makes(one)
		}
		return made
	}
	return origin{}
}

// numeric says whether a + adds numbers. One of texts or lists puts something beside the answer.
func (s *scope) numeric(node *tree.Node) bool {
	_, ours := s.checked[node].(program.Number)
	return ours && node.Word == "+"
}

// makes says whether a set or a list is written in here, in which something can stand beside an answer.
func makes(node *tree.Node) bool {
	return node != nil && (node.Kind == tree.Brackets && node.Word != "(" || makes(node.Of) || slices.ContainsFunc(node.Parts, makes))
}

// shows gives what comparing a value with another one says something about: a function, when only the first comes from
// one, and a request that the other was known before. What two answers went into, or one and a function of the program,
// says nothing about either, and neither does a set or a list that the test made of one: the comparison may only look at
// what stands beside it. In an expect of its own each is clear.
func (o origin) shows(other origin) []int {
	var made []int
	for at := range o.answers {
		if at == 0 && !other.answers[0] || at > other.latest && len(o.answers) == 1 && !o.packed {
			made = append(made, at)
		}
	}
	return made
}

// left says whether a comparison looks at rows that a request left, and holds them against something known before it.
func (o origin) left(other origin) []int {
	if o.stored > other.latest && !o.mixed {
		return []int{program.Stored}
	}
	return nil
}

// against says how an expect compares these two, and which requests or function that tests. When what comes from there is
// itself a condition, such as f(1) == 2 || 1 == 1, it says which side it is, since then more has to be looked at.
func (s *scope) against(a, b *tree.Node) (tests []int, weighs program.Side) {
	if s.trial == nil || !s.trial.expecting {
		return nil, program.NoSide
	}
	from, other := s.from(a), s.from(b)
	left, right := from.shows(other), other.shows(from)
	if s.trial.every {
		left, right = append(left, from.left(other)...), append(right, other.left(from)...)
	}
	for _, one := range []struct {
		node  *tree.Node
		shows []int
		side  program.Side
	}{{bare(a), left, program.LeftSide}, {bare(b), right, program.RightSide}} {
		if len(one.shows) == 0 {
			continue
		}
		if judges(one.node) {
			return nil, one.side
		}
		if !s.judged(one.node) {
			tests = append(tests, one.shows...)
		}
	}
	for _, at := range tests {
		s.trial.compared[at] = true
	}
	slices.Sort(tests)
	return tests, program.NoSide
}
