package checker

import (
	"math/big"
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// listed gives what a list holds and how long it can be, and says whether this is one.
func listed(kind program.Type) (of program.Type, low, high int64, ours bool) {
	switch kind := kind.(type) {
	case program.List:
		return kind.Of, kind.Low, kind.High, true
	case program.Rows:
		return kind.Of, kind.Low, kind.High, true
	case program.Answer:
		return listed(kind.Gives)
	}
	return nil, 0, 0, false
}

// list checks a list that a word stands before or behind.
func (s *scope) list(node *tree.Node, word string) (value program.Value, kind, of program.Type, low, high int64) {
	value, kind = s.value(node)
	of, low, high = s.lists(node, word, kind)
	return value, kind, of, low, high
}

// lists gives what is in a list that is worked out already, so nothing inside it is checked twice.
func (s *scope) lists(node *tree.Node, word string, kind program.Type) (of program.Type, low, high int64) {
	of, low, high, ours := listed(kind)
	if !ours {
		if span, both := kind.(program.Span); both && slices.Contains(goers, word) {
			return span.Of, span.Low, span.High
		}
		with := "a list"
		if word == "limit" {
			with = "a text or a list"
		}
		fail(node, "%s goes with %s, and this is %s", word, with, called(kind))
	}
	return of, low, high
}

// goers are the words that go over the items of a list.
var goers = []string{"for", "sum", "each", "every"}

// going reads (item of items) and gives a scope in which the item has its name.
func (s *scope) going(of *tree.Node, word string) (list program.Value, inner *scope, slot program.Slot, low, high int64) {
	list, _, item, low, high := s.list(of.Parts[1], word)
	if item == nil {
		fail(of.Parts[1], "nothing says what would be in this list")
	}
	inner = s.block()
	slot = inner.make(of.Parts[0], item)
	one := inner.names[of.Parts[0].Word]
	one.from, one.judged, one.mark = s.from(of.Parts[1]), s.judged(of.Parts[1]), s.marks[of.Parts[1]].each()
	if word == "for" {
		one.mark = s.marks[of.Parts[1]].one()
	}
	inner.names[of.Parts[0].Word] = one
	return list, inner, slot, low, high
}

// overs reads sum, each and every, as in sum (item of items, item.price).
func (s *scope) overs(node *tree.Node) (program.Value, program.Type) {
	how := node.Of.Word
	if len(node.Parts) != 2 || node.Parts[0].Kind != tree.Symbol || node.Parts[0].Word != "of" {
		fail(node, "%s says what it goes over and what it works out, such as %s (item of items, item > 0)", how, how)
	}
	list, inner, slot, low, high := s.going(node.Parts[0], how)
	part := node.Parts[1]
	if how == "every" {
		s.settled(part)
	}
	latest := s.since()
	is, kind := inner.value(part)
	s.perhaps(latest)
	made := program.Over{How: how, Slot: slot, In: list, Is: is}
	switch how {
	case "each":
		return made, small(node, program.List{Of: item(part, kind), Low: low, High: high})
	case "every":
		if _, ours := kind.(program.Boolean); !ours {
			fail(part, "every takes what is true or false, and this is %s", called(kind))
		}
		return made, program.Boolean{}
	}
	number, ours := kind.(program.Number)
	if !ours {
		fail(part, "sum adds up numbers, and this is %s", called(kind))
	}
	for _, most := range []int64{number.Low, number.High} {
		if all := new(big.Int).Mul(big.NewInt(most), big.NewInt(high)); all.CmpAbs(big.NewInt(program.Most)) > 0 {
			fail(node, "this could get larger than a number can hold, which is %d", int64(program.Most))
		}
	}
	return made, program.Number{Low: min(low*number.Low, high*number.Low), High: max(low*number.High, high*number.High)}
}

// item refuses what can't be in a list.
func item(node *tree.Node, kind program.Type) program.Type {
	if whole(kind) {
		fail(node, "a row can't be put into a list. pick { } makes a set of fields of it")
	}
	switch kind.(type) {
	case program.Span, program.Answer, program.Outcome:
		fail(node, "%s can't be put into a list", called(kind))
	}
	return kind
}

// small refuses a type with too many fields in it.
func small(node *tree.Node, kind program.Type) program.Type {
	if size(kind, largest) > largest {
		fail(node, "with all that stands inside of it, this has more than %d fields", largest)
	}
	return kind
}

// items reads [a, b].
func (s *scope) items(node *tree.Node) (program.Value, program.Type) {
	made, kind := program.Items{}, program.List{Low: int64(len(node.Parts)), High: int64(len(node.Parts))}
	for i, part := range node.Parts {
		value, is := s.value(part)
		is = item(part, is)
		if i > 0 {
			both, ours := joined(kind.Of, is)
			if !ours {
				fail(part, "all items of a list are of one kind. One before is %s, and this is %s", called(kind.Of), called(is))
			}
			is = both
		}
		made.Is, kind.Of = append(made.Is, value), is
	}
	return made, small(node, kind)
}

// chain puts two lists together.
func chain(node *tree.Node, left, right program.Value, a, b program.Type) (program.Value, program.Type) {
	first, ours := a.(program.List)
	second, both := b.(program.List)
	if _, answer := a.(program.Answer); answer {
		fail(node, "an answer can't be put together with a list")
	}
	if _, answer := b.(program.Answer); answer {
		fail(node, "an answer can't be put together with a list")
	}
	if !ours || !both {
		fail(node, "rows can't be put together. pick { } behind the list makes sets of fields of them")
	}
	made := program.List{Low: first.Low + second.Low, High: first.High + second.High}
	made.Of, ours = joinedItems(first.Of, second.Of)
	if !ours {
		fail(node, "all items of a list are of one kind. On the left is %s, and on the right %s", called(a), called(b))
	}
	if made.High > program.Most {
		fail(node, "this list could get longer than %d items", int64(program.Most))
	}
	return program.Chain{Left: left, Right: right}, made
}

// joinedItems is joined for what stands in two lists, of which one can be [ ].
func joinedItems(a, b program.Type) (program.Type, bool) {
	if a == nil {
		return b, true
	}
	if b == nil {
		return a, true
	}
	return joined(a, b)
}

// end reads first(items) and rest(items).
func (s *scope) end(node *tree.Node) (program.Value, program.Type) {
	if len(node.Parts) != 1 {
		fail(node, "%s takes one list", node.Of.Word)
	}
	value, kind, of, low, high := s.list(node.Parts[0], node.Of.Word)
	if low == 0 {
		fail(node.Parts[0], "this list could be empty. if (items == []) rules that out")
	}
	if node.Of.Word == "first" {
		return program.First{Of: value}, of
	}
	return program.Rest{Of: value}, long(kind, low-1, high-1)
}

// long gives the same kind of list with another length.
func long(kind program.Type, low, high int64) program.Type {
	switch kind := kind.(type) {
	case program.Answer:
		return long(kind.Gives, low, high)
	case program.Rows:
		kind.Low, kind.High = low, high
		return kind
	case program.List:
		kind.Low, kind.High = low, high
		return kind
	}
	return kind
}

// cut reads things limit 3, which gives the first ones of a list, or the first letters of a text.
func (s *scope) cut(node *tree.Node) (program.Value, program.Type) {
	value, kind := s.value(node.Of)
	text, letters := kind.(program.Text)
	var low, high int64
	if !letters {
		_, low, high = s.lists(node.Of, "limit", kind)
	}
	count, is := s.value(node.Parts[0])
	number, ours := is.(program.Number)
	if !ours || number.Low < 0 {
		fail(node.Parts[0], "a limit is a number from 0 on, and this is %s", called(is))
	}
	if letters {
		return program.Start{Of: value, Count: count}, program.Text{Low: min(text.Low, number.Low), High: min(text.High, number.High)}
	}
	return program.Cut{Of: value, Count: count}, long(kind, min(low, number.Low), min(high, number.High))
}

func (s *scope) where(node *tree.Node) (program.Value, program.Type) {
	value, kind, of, _, high := s.list(node.Of, "where")
	pairs := s.matching(node.Parts[0], func(part *tree.Node) program.Type { return s.part(part, of, part.Word) }, true)
	s.openly(node.Parts[0], func(field string) program.Type {
		for _, part := range node.Parts[0].Parts {
			if part.Word == field {
				return s.part(part, of, field)
			}
		}
		return nil
	})
	return program.Where{Of: value, Pairs: pairs}, long(kind, 0, high)
}

// among reads the list of a condition such as { receiver: in friends }.
func (s *scope) among(node *tree.Node, name string, place program.Type) program.Value {
	list, _, of, _, _ := s.list(node.Parts[0], "in")
	if of != nil && !alike(of, place) {
		fail(node, "%s is %s, and in this list each is %s", name, called(place), called(of))
	}
	return list
}

func (s *scope) in(node *tree.Node) (program.Value, program.Type) {
	if value, ours := s.plays(node); ours {
		return value, program.Boolean{}
	}
	one, kind := s.value(node.Parts[0])
	list, _, of, _, _ := s.list(node.Parts[1], "in")
	if of != nil {
		if !alike(kind, of) {
			fail(node, "%s can't be in this list, where each is %s", called(kind), called(of))
		}
		s.whole(node, kind, of)
	}
	tests, weighs := s.against(node.Parts[0], node.Parts[1])
	return program.In{Item: one, List: list, Tests: tests, Weighs: weighs == program.LeftSide}, program.Boolean{}
}

// whole refuses, outside of tests, to compare what consists of several values.
func (s *scope) whole(node *tree.Node, a, b program.Type) {
	if (s.inside != nil || s.building != nil) && several(a) && several(b) {
		fail(node, "only a test compares whole rows, sets and lists")
	}
}

func several(kind program.Type) bool {
	switch kind := kind.(type) {
	case program.Optional:
		return several(kind.Of)
	case program.Row, program.Rows, program.Set, program.List:
		return true
	}
	return false
}

// empty says whether [ ] stands here.
func empty(node *tree.Node) bool {
	node = bare(node)
	return node.Kind == tree.Brackets && node.Word == "[" && node.Of == nil && len(node.Parts) == 0
}

// unknown says whether there is a list in it of which nobody knows what would be in it.
func unknown(kind program.Type) bool {
	switch kind := kind.(type) {
	case program.Optional:
		return unknown(kind.Of)
	case program.List:
		return kind.Of == nil || unknown(kind.Of)
	case program.Set:
		return slices.ContainsFunc(kind.Kinds, unknown)
	}
	return false
}

// part gives the type of a field of a row or a set that is here already.
func (s *scope) part(node *tree.Node, of program.Type, field string) program.Type {
	switch of := of.(type) {
	case nil:
		fail(node, "nothing says what would be in this list")
	case program.Row:
		return s.known(node, of, field)
	case program.Set:
		if at := slices.Index(of.Names, field); at >= 0 {
			return of.Kinds[at]
		}
		fail(node, "there is no field %s here", field)
	case program.Optional:
		fail(node, "this could be Nothing. if ( … == Nothing) rules that out")
	}
	fail(node, "%s has no fields", called(of))
	return nil
}

// picks gives the set of fields that a pick makes of a row or of another set.
func (s *scope) picks(braces *tree.Node, of program.Type) (program.Set, []program.Picked) {
	set := program.Set{}
	var picked []program.Picked
	if len(braces.Parts) == 0 {
		fail(braces, "at least one field has to stand here")
	}
	for _, part := range braces.Parts {
		name := part
		if part.Kind == tree.Brackets && part.Word == "{" && part.Of != nil {
			name = part.Of
		}
		if name.Kind != tree.Name {
			fail(part, "the name of a field has to stand here")
		}
		if slices.Contains(set.Names, name.Word) {
			fail(name, "%s stands here twice", name.Word)
		}
		one, kind := program.Picked{Name: name.Word}, s.part(name, of, name.Word)
		if name != part {
			inside, ours := sure(kind).(program.Set)
			if !ours {
				fail(name, "%s wasn't opened where it was read, so nothing of it can be picked", name.Word)
			}
			inside, one.Open = s.picks(part, inside)
			if _, optional := kind.(program.Optional); optional {
				kind = program.Optional{Of: inside}
			} else {
				kind = inside
			}
		}
		picked = append(picked, one)
		set.Names, set.Kinds = append(set.Names, name.Word), append(set.Kinds, kind)
	}
	return set, picked
}

// changed reads a with behind a set of fields. What is set can have other limits than before.
func (s *scope) changed(node *tree.Node, of program.Value, set program.Set) (program.Value, program.Type) {
	pairs, kinds := s.sets(node), slices.Clone(set.Kinds)
	made := program.With{Of: of}
	for _, part := range pairs {
		old := s.part(part, set, part.Word)
		if slices.ContainsFunc(made.Fields, func(p program.Pair) bool { return p.Name == part.Word }) {
			fail(part, "%s stands here twice", part.Word)
		}
		value, kind := s.value(part.Parts[0])
		if row, ours := kind.(program.Row); ours {
			kind = program.Points{To: row.Of}
		}
		if _, ours := joined(old, kind); !ours {
			fail(part.Parts[0], "%s is %s, and this is %s", part.Word, called(old), called(kind))
		}
		if unknown(kind) {
			kind, _ = joined(old, kind)
		}
		made.Fields = append(made.Fields, program.Pair{Name: part.Word, Is: value})
		kinds[slices.Index(set.Names, part.Word)] = kind
	}
	return made, small(node, program.Set{Names: set.Names, Kinds: kinds})
}

// sets gives what stands in a with, each a field and its new value.
func (s *scope) sets(node *tree.Node) []*tree.Node {
	parts := node.Parts[0].Parts
	if len(parts) == 0 {
		fail(node, "with { } has to say what changes")
	}
	for _, part := range parts {
		if part.Kind == tree.Name {
			fail(part, "with says what is set, such as %s: newValue", part.Word)
		}
		if part.Kind != tree.Label || part.Of != nil {
			fail(part, "a field has to stand here, such as title: newTitle")
		}
	}
	return parts
}
