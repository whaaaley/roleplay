package checker

import (
	"maps"
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// building is the function whose lines are read, with what is known of the calls to itself.
type building struct {
	*program.Function
	// calls are the calls to itself, and smaller the parameters that get smaller or shorter in each of them.
	calls   []*tree.Node
	smaller map[program.Slot]bool
	// told says that what it gives stands behind gives.
	told bool
	// one is the case that is looked at, or nil when it is about all that can go in.
	one *one
	// loose says that no limit is looked at, since each case is looked at by itself.
	loose bool
}

// title gives the name behind a word such as function, and refuses one that is taken.
func (s *scope) title(head *tree.Node, what string) *tree.Node {
	if head.Kind != tree.Brackets || head.Word != "(" || head.Of == nil || head.Of.Kind != tree.Name {
		fail(head, "behind %s stands a name with ( ), and in them what it takes", what)
	}
	name := head.Of
	if s.words[name.Word] || name.Word[0] < 'a' {
		fail(name, "%s can't be the name of a %s", name.Word, what)
	}
	_, procedure := s.procedures[name.Word]
	_, function := s.functions[name.Word]
	if s.fresh[name.Word] || procedure && what != "procedure" || function && what != "function" {
		fail(name, "something is called %s already", name.Word)
	}
	return name
}

// parameters gives each its slot. They can be called as a word of the language is, unless that word is a value.
func (s *scope) parameters(head *tree.Node) []program.Parameter {
	var takes []program.Parameter
	for _, part := range head.Parts {
		if part.Kind != tree.Label || part.Of != nil || len(part.Parts) != 1 {
			fail(part, "a parameter has to stand here, such as title: Note.title")
		}
		if slices.Contains(fixedWords, part.Word) {
			fail(part, "%s is a value of the language, so it can't be a name", part.Word)
		}
		if _, there := s.names[part.Word]; there {
			fail(part, "%s stands here twice", part.Word)
		}
		kind, _ := s.kind(part.Parts[0])
		if _, secret := kind.(program.Secret); !secret && carries(kind) {
			fail(part, "a secret comes in by itself, and in nothing else")
		}
		s.slots++
		s.names[part.Word] = name{slot: s.slots, kind: kind, entry: s.entry}
		takes = append(takes, program.Parameter{Name: part.Word, Slot: s.slots, Kind: kind})
	}
	return takes
}

func (s *scope) function(line *tree.Node) {
	title := s.title(line.Parts[0], "function")
	made, mistake := s.tried(line, title)
	if mistake != nil {
		made = s.cased(line, title, mistake)
	}
	// Whatever was checked against an older one of this name was checked against something else.
	if old := s.functions[title.Word]; old != nil {
		s.forget(old)
	}
	s.functions[title.Word], s.fresh[title.Word] = made, true
}

// built checks a function, for all that can go in or for one case only.
func (s *scope) built(line, title *tree.Node, only *one, loose bool) *program.Function {
	made := &program.Function{Name: title.Word, Uses: program.Uses{}, Size: weight(line), First: s.slots + 1}
	in := s.block()
	in.names, in.uses, in.building = map[string]name{}, made.Uses, &building{Function: made, smaller: map[program.Slot]bool{}, one: only, loose: loose}
	made.Takes = in.parameters(line.Parts[0])
	if only != nil {
		word := made.Takes[0].Name
		is := in.names[word]
		is.kind = exactly(only.is)
		in.names[word] = is
	}
	if len(line.Block) == 0 {
		fail(line, "a function has its steps below it. One written by hand doesn't work here yet")
	}
	for _, parameter := range made.Takes {
		in.building.smaller[parameter.Slot] = true
	}
	if len(line.Parts) > 1 {
		made.Gives, _ = in.kind(line.Parts[1])
		in.building.told = true
	}
	made.Steps = in.steps(line.Block, false)
	if only != nil {
		return made
	}
	if _, ends := made.Steps[len(made.Steps)-1].(program.Return); !ends {
		fail(line.Block[len(line.Block)-1], "a function ends in a return")
	}
	if calls := in.building.calls; len(calls) > 0 && len(in.building.smaller) == 0 {
		fail(calls[0], "%s calls itself, so each time a number has to get smaller, such as n - 1, or a list shorter, such as rest(items), or it might never end", title.Word)
	}
	made.Last = s.slots
	if unknown(made.Gives) {
		fail(title, "nothing says what would be in the list that %s gives. gives behind its ( ) can say it", title.Word)
	}
	return made
}

// forget takes away what was checked against this table or function.
func (s *scope) forget(old any) {
	for word, one := range s.functions {
		if one.Uses[old] {
			delete(s.functions, word)
			s.forget(one)
		}
	}
	maps.DeleteFunc(s.procedures, func(_ string, one *program.Procedure) bool { return one.Uses[old] })
}

func (s *scope) give(line *tree.Node) program.Step {
	value, kind := s.value(line.Parts[0])
	switch kind.(type) {
	case program.Row, program.Rows, program.Span:
		fail(line.Parts[0], "a function can't give %s", called(kind))
	}
	made := s.building
	if made.loose {
		return program.Return{Is: value}
	}
	if made.told {
		fit(line.Parts[0], made.Name, kind, made.Gives, "gives")
		if made.one != nil {
			fit(line.Parts[0], made.Name, kind, made.one.gives(exactly(made.one.is)), "gives")
		}
		return program.Return{Is: value}
	}
	if made.Gives != nil {
		both, ours := joined(made.Gives, kind)
		if !ours {
			fail(line.Parts[0], "each return gives the same kind of value. One above gives %s, and this is %s", called(made.Gives), called(kind))
		}
		kind = both
	}
	made.Gives = kind
	return program.Return{Is: value}
}

func (s *scope) call(node *tree.Node) (program.Value, program.Type) {
	itself := s.building != nil && s.building.Name == node.Of.Word
	if !itself {
		s.early(node.Of)
	}
	function := s.functions[node.Of.Word]
	if itself {
		function = s.building.Function
		if !s.building.told {
			fail(node, "a function that calls itself says what comes back, such as gives number(0 to 100), behind its ( )")
		}
	}
	if function == nil {
		if s.words[node.Of.Word] {
			fail(node.Of, "this doesn't work yet")
		}
		fail(node.Of, "nothing is called %s%s", node.Of.Word, s.elsewhere(node.Of.Word))
	}
	s.used(function)
	if len(node.Parts) != len(function.Takes) {
		fail(node, "%s takes %d, and here stand %d", function.Name, len(function.Takes), len(node.Parts))
	}
	made, gives := program.Call{Function: function}, function.Gives
	for i, part := range node.Parts {
		value, kind := s.value(part)
		if _, row := kind.(program.Row); row {
			fail(part, "a row can't be handed to a function, but its fields can")
		}
		takes := function.Takes[i]
		if !itself || !s.building.loose {
			fit(part, takes.Name, kind, takes.Kind, "takes")
		}
		made.Given = append(made.Given, value)
		if itself && s.lower(part) != (lower{takes.Slot, true}) {
			delete(s.building.smaller, takes.Slot)
		}
		if itself && s.building.one != nil {
			if is := s.building.one.gives(kind); is != nil {
				gives = is
			}
		}
	}
	if itself {
		s.building.calls = append(s.building.calls, node)
	}
	return made, gives
}

// used notes that what is being checked depends on this table or function.
func (s *scope) used(one any) {
	if s.uses != nil {
		s.uses[one] = true
	}
}

// lower says that a value is no larger than a parameter, and with less that it is smaller by at least 1. Of a list it says so about how long it is.
type lower struct {
	than program.Slot
	less bool
}

// lower looks for the parameter that this value came from. That it doesn't go below the smallest number is seen where it
// is handed on, since it has to fit.
func (s *scope) lower(node *tree.Node) lower {
	node = bare(node)
	if s.building == nil {
		return lower{}
	}
	if node.Kind == tree.Name {
		one := s.names[node.Word]
		if slices.ContainsFunc(s.building.Takes, func(p program.Parameter) bool { return p.Slot == one.slot }) {
			return lower{than: one.slot}
		}
		return one.lower
	}
	if node.Kind == tree.Brackets && node.Of != nil && node.Of.Kind == tree.Name && node.Of.Word == "rest" {
		from := s.lower(node.Parts[0])
		from.less = from.than != 0
		return from
	}
	if node.Kind != tree.Symbol || node.Word != "-" || len(node.Parts) != 2 {
		return lower{}
	}
	from := s.lower(node.Parts[0])
	by, ours := s.checked[node.Parts[1]].(program.Number)
	if !ours || by.Low < 0 {
		return lower{}
	}
	from.less = from.less || by.Low > 0
	return from
}

// bare takes ( ) away that only hold one value together.
func bare(node *tree.Node) *tree.Node {
	for node.Kind == tree.Brackets && node.Of == nil && node.Word == "(" && len(node.Parts) == 1 {
		node = node.Parts[0]
	}
	return node
}

// text reads length(name) and start(name, 1). length counts the items of a list as well.
func (s *scope) text(node *tree.Node) (program.Value, program.Type) {
	takes := map[string]int{"length": 1, "start": 2}[node.Of.Word]
	if len(node.Parts) != takes {
		fail(node, "%s takes %d, and here stand %d", node.Of.Word, takes, len(node.Parts))
	}
	value, kind := s.value(node.Parts[0])
	if _, low, high, ours := listed(kind); ours && takes == 1 {
		return program.Length{Of: value}, program.Number{Low: low, High: high}
	}
	text, ours := kind.(program.Text)
	if !ours {
		fail(node.Parts[0], "%s takes a text%s, and this is %s", node.Of.Word, map[int]string{1: " or a list"}[takes], called(kind))
	}
	if takes == 1 {
		return program.Length{Of: value}, program.Number{Low: text.Low, High: text.High}
	}
	count, kind := s.value(node.Parts[1])
	number, ours := kind.(program.Number)
	if !ours || number.Low < 0 {
		fail(node.Parts[1], "how many letters start takes is a number from 0 on, and this is %s", called(kind))
	}
	return program.Start{Of: value, Count: count}, program.Text{Low: min(text.Low, number.Low), High: min(text.High, number.High)}
}

// Function gives a function that was checked, or nil.
func (c *Checker) Function(name string) *program.Function { return c.functions[name] }
