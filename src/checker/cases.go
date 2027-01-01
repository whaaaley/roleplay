package checker

import (
	"slices"
	"strconv"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// one is a single case of a function with a test about every case: what goes in, and what comes out of each from the smallest on.
type one struct {
	is    int64
	first int64
	all   []int64
}

// gives is what comes out when exactly this number goes in, or nil when nobody knows.
func (o *one) gives(kind program.Type) program.Type {
	is, ours := kind.(program.Number)
	if !ours || is.Low != is.High || is.Low < o.first || is.Low-o.first >= int64(len(o.all)) {
		return nil
	}
	return exactly(o.all[is.Low-o.first])
}

func exactly(is int64) program.Number { return program.Number{Low: is, High: is} }

// cased checks a function that the limits alone say too little about. When a test in the same file says what it gives for each number that can go in, every case is checked by itself, and the calls inside give what the test says. So nothing of the test is taken on trust.
func (s *scope) cased(line *tree.Node, title *tree.Node, mistake *tree.Mistake) *program.Function {
	first, all := s.cases(line, title.Word)
	if all == nil {
		panic(mistake)
	}
	made := s.built(line, title, nil, true)
	for i := range all {
		s.built(line, title, &one{is: first + int64(i), first: first, all: all}, false)
	}
	made.Cases = all
	return made
}

// tried gives what made doesn't work, or nil. A function that was begun inside of it is no longer open.
func (s *scope) tried(line *tree.Node, title *tree.Node) (made *program.Function, mistake *tree.Mistake) {
	if s.waiting != nil {
		open := slices.Clone(s.waiting.open)
		defer func() { s.waiting.open = open }()
	}
	defer caught(func(found *tree.Mistake) { made, mistake = nil, found })
	return s.built(line, title, nil, false), nil
}

// cases looks for a test that has one expect for each number that can go into this function, and nothing else.
func (s *scope) cases(line *tree.Node, name string) (first int64, all []int64) {
	if s.waiting == nil || len(line.Parts) < 2 || len(line.Parts[0].Parts) != 1 || len(line.Parts[0].Parts[0].Parts) != 1 {
		return 0, nil
	}
	kind, _ := s.kind(line.Parts[0].Parts[0].Parts[0])
	takes, ours := kind.(program.Number)
	if !ours {
		return 0, nil
	}
	for _, test := range s.waiting.lines["test"] {
		// As many lines as numbers, and no number twice, are all of them.
		if int64(len(test.Block)) != takes.High-takes.Low+1 {
			continue
		}
		found := map[int64]int64{}
		for _, line := range test.Block {
			if in, out, ours := says(line, name); ours && in >= takes.Low && in <= takes.High {
				found[in] = out
			}
		}
		if len(found) != len(test.Block) {
			continue
		}
		for in := takes.Low; in <= takes.High; in++ {
			all = append(all, found[in])
		}
		return takes.Low, all
	}
	return 0, nil
}

// says reads expect product(3) == 6.
func says(line *tree.Node, name string) (in, out int64, ours bool) {
	if line.Kind != tree.Phrase || line.Word != "expect" || len(line.Parts) != 1 || len(line.Block) > 0 {
		return 0, 0, false
	}
	same := bare(line.Parts[0])
	if same.Kind != tree.Symbol || same.Word != "==" {
		return 0, 0, false
	}
	call := bare(same.Parts[0])
	if call.Kind != tree.Brackets || call.Word != "(" || call.Of == nil || call.Of.Kind != tree.Name || call.Of.Word != name || len(call.Parts) != 1 {
		return 0, 0, false
	}
	in, one := literal(call.Parts[0])
	out, other := literal(same.Parts[1])
	return in, out, one && other
}

// literal reads a number that is written out, with its minus.
func literal(node *tree.Node) (is int64, ours bool) {
	node = bare(node)
	sign := int64(1)
	if node.Kind == tree.Symbol && node.Word == "-" && len(node.Parts) == 1 {
		sign, node = -1, bare(node.Parts[0])
	}
	if node.Kind != tree.Number {
		return 0, false
	}
	is, err := strconv.ParseInt(node.Word, 10, 64)
	return sign * is, err == nil && is <= program.Most
}
