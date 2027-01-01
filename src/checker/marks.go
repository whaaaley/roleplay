package checker

import (
	"maps"
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// mark says what of a value is private. It sticks to all that is made from it, but for a yes or no and a count.
type mark struct {
	// all says that the whole value is, and fields which parts of it.
	all    bool
	fields map[string]mark
}

func (m mark) any() bool { return m.all || len(m.fields) > 0 }

// field gives the mark of one field.
func (m mark) field(name string) mark {
	if m.all {
		return mark{all: true}
	}
	return m.fields[name]
}

// and puts two marks together, as for a list with two items.
func (m mark) and(other mark) mark {
	made := mark{all: m.all || other.all}
	for _, one := range []mark{m, other} {
		for name, inside := range one.fields {
			made.set(name, made.fields[name].and(inside))
		}
	}
	return made
}

func (m *mark) set(name string, is mark) {
	if !is.any() {
		return
	}
	if m.fields == nil {
		m.fields = map[string]mark{}
	}
	m.fields[name] = is
}

// flat is the mark of something worked out from a value with this one.
func (m mark) flat() mark { return mark{all: m.any()} }

// stored gives the mark of a field of a row, with what was opened behind it.
func stored(table *program.Table, name string, kind program.Type) mark {
	field := table.Field(name)
	if field == nil {
		return mark{}
	}
	if field.Private {
		return mark{all: true}
	}
	set, opened := sure(kind).(program.Set)
	if !opened {
		return mark{}
	}
	var made mark
	for i, inside := range set.Names {
		made.set(inside, stored(pointsTo(sure(field.Kind)), inside, set.Kinds[i]))
	}
	return made
}

// marked gives the mark of a value whose parts have theirs already.
func (s *scope) marked(node *tree.Node, kind program.Type) mark {
	switch kind.(type) {
	case program.Boolean, program.Row, program.Rows, program.Answer:
		// What of a row is private stands in its table.
		return mark{}
	}
	part := func(at int) mark { return s.marks[node.Parts[at]] }
	switch node.Kind {
	case tree.Name:
		return s.names[node.Word].mark
	case tree.Symbol:
		if node.Word == "." {
			if row, ours := sure(s.checked[node.Parts[0]]).(program.Row); ours {
				return stored(row.Of, node.Parts[1].Word, kind)
			}
			return part(0).field(node.Parts[1].Word)
		}
	case tree.Brackets:
		if node.Word == "{" && node.Of == nil {
			var made mark
			for i, one := range node.Parts {
				if one.Kind == tree.Label {
					made.set(one.Word, s.marks[one.Parts[0]])
				} else {
					made.set(one.Word, part(i))
				}
			}
			return made
		}
		if node.Of != nil {
			return s.worked(node)
		}
	case tree.Phrase:
		return s.behind(node, kind)
	}
	var made mark
	for i := range node.Parts {
		made = made.and(part(i))
	}
	return made
}

// worked gives the mark of what a function, or a word such as each, makes.
func (s *scope) worked(node *tree.Node) mark {
	switch node.Of.Word {
	case "first", "rest":
		return s.marks[node.Parts[0]]
	case "sum", "each":
		return s.marks[node.Parts[1]]
	}
	var made mark
	for _, one := range node.Parts {
		made.all = made.all || s.marks[one].any()
	}
	return made
}

// behind gives the mark of what a pick, a with and the like make of a value.
func (s *scope) behind(node *tree.Node, kind program.Type) mark {
	if node.Of == nil {
		return mark{}
	}
	before := s.marks[node.Of]
	switch node.Word {
	case "pick":
		of, _, _, ours := listed(s.checked[node.Of])
		if !ours {
			of = s.checked[node.Of]
		}
		picked, _, _, ours := listed(kind)
		if !ours {
			picked = kind
		}
		set, ours := picked.(program.Set)
		if !ours {
			return mark{}
		}
		var made mark
		for i, name := range set.Names {
			if row, rows := of.(program.Row); rows {
				made.set(name, stored(row.Of, name, set.Kinds[i]))
			} else {
				made.set(name, before.field(name))
			}
		}
		return made
	case "with":
		made := before.and(mark{})
		for _, part := range node.Parts[0].Parts {
			delete(made.fields, part.Word)
			made.set(part.Word, s.marks[part.Parts[0]])
		}
		return made
	}
	return before
}

// discreetly refuses to store something private in a field that isn't.
func (s *scope) discreetly(fields *tree.Node, table *program.Table) {
	for _, part := range fields.Parts {
		is := part
		if part.Kind == tree.Label {
			is = part.Parts[0]
		}
		if field := table.Field(part.Word); s.trial == nil && field != nil && !field.Private && s.marks[is].any() {
			fail(is, "this is private, and %s of %s isn't, so it can't be stored there", field.Name, table.Name)
		}
	}
}

// discreet refuses a return that gives something private out without naming it.
func (s *scope) discreet(node *tree.Node) {
	node = bare(node)
	if node.Kind == tree.Phrase && node.Word == "pick" {
		return
	}
	if node.Kind == tree.Brackets && node.Word == "{" && node.Of == nil {
		for _, one := range node.Parts {
			if one.Kind == tree.Label {
				one = one.Parts[0]
			}
			if several(s.checked[one]) {
				s.discreet(one)
			}
		}
		return
	}
	is := s.marks[node]
	if is.all {
		fail(node, "something private is in this, so the return has to name its fields, such as pick { name }")
	}
	for _, name := range slices.Sorted(maps.Keys(is.fields)) {
		fail(node, "%s in this is private, so the return has to name it, such as pick { %s }", name, name)
	}
}
