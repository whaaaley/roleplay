package checker

import (
	"maps"
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// mark says what of a value is private. It sticks to all that is made from it, but for what a comparison says.
type mark struct {
	// all says that the whole value is, and fields which parts of it.
	all    bool
	fields map[string]mark
	// which says that it is private which items are in this list, and how many.
	which bool
}

func (m mark) any() bool { return m.all || m.which || len(m.fields) > 0 }

// one is the mark of an item that was taken out of a list. That it is this one says something about which there are.
func (m mark) one() mark { return mark{all: m.all || m.which, fields: m.fields} }

// each is the mark of an item while all of them are gone through, and the list that comes of it keeps the rest.
func (m mark) each() mark { return mark{all: m.all, fields: m.fields} }

// field gives the mark of one field.
func (m mark) field(name string) mark {
	is := m.fields[name]
	is.all = is.all || m.all
	return is
}

// and puts two marks together, as for a list with two items.
func (m mark) and(other mark) mark {
	made := mark{all: m.all || other.all, which: m.which || other.which}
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

// only is the mark of what a pick leaves. Without braces it leaves all.
func (m mark) only(braces *tree.Node) mark {
	if braces == nil {
		return m
	}
	made := mark{all: m.all, which: m.which}
	for _, part := range braces.Parts {
		one, inside := naming(part)
		made.set(one.Word, m.fields[one.Word].only(inside))
	}
	return made
}

// naming gives the name of a field in a pick, and the braces with what is picked of it, or nil.
func naming(part *tree.Node) (name, braces *tree.Node) {
	if part.Kind == tree.Brackets && part.Of != nil {
		return part.Of, part
	}
	return part, nil
}

// flat is the mark of something worked out from a value with this one.
func (m mark) flat() mark { return mark{all: m.any()} }

// stored gives the mark of a field of a row, with what was opened behind it.
func stored(table *program.Table, name string, kind program.Type) mark {
	field := table.Field(name)
	if field == nil {
		return mark{}
	}
	made := mark{all: field.Private}
	set, opened := sure(kind).(program.Set)
	if !opened {
		return made
	}
	for i, inside := range set.Names {
		made.set(inside, stored(pointsTo(sure(field.Kind)), inside, set.Kinds[i]))
	}
	return made
}

// marked gives the mark of a value whose parts have theirs already.
func (s *scope) marked(node *tree.Node, kind program.Type) mark {
	if compares(node) {
		return mark{}
	}
	made := s.inherits(node, kind)
	switch sure(kind).(type) {
	case program.Row, program.Rows:
		// Which fields of a row are private stands in its table.
		made.fields = nil
	}
	return made
}

// compares says whether this is a comparison. Its yes or no is none of what was compared.
func compares(node *tree.Node) bool {
	return node.Kind == tree.Symbol && len(node.Parts) == 2 && slices.Contains([]string{"==", "!=", "<", "<=", ">", ">=", "in"}, node.Word)
}

// inherits gives the mark that comes from the parts of a value.
func (s *scope) inherits(node *tree.Node, kind program.Type) mark {
	part := func(at int) mark { return s.marks[node.Parts[at]] }
	switch node.Kind {
	case tree.Name:
		return s.names[node.Word].mark
	case tree.Symbol:
		if node.Word == "." {
			if row, ours := sure(s.checked[node.Parts[0]]).(program.Row); ours {
				return stored(row.Of, node.Parts[1].Word, kind).and(mark{all: part(0).all})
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
	case tree.Number, tree.Text, tree.Label:
		// Only its parts can bring a mark.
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
	case "first":
		return s.marks[node.Parts[0]].one()
	case "rest":
		return s.marks[node.Parts[0]]
	case "sum", "each", "every":
		over := s.marks[node.Parts[0].Parts[1]]
		made := s.marks[node.Parts[1]]
		switch node.Of.Word {
		case "each":
			made.which = made.which || over.which || over.all
		default:
			// A sum, and a yes or no about all of them, say something about which there are.
			made.all = made.any() || over.which || over.all
		}
		return made
	}
	var made mark
	for _, one := range node.Parts {
		made.all = made.all || s.marks[one].any()
	}
	return made
}

// behind gives the mark of what a pick, a with and the like make of a value.
func (s *scope) behind(node *tree.Node, kind program.Type) mark {
	if find, where, limit := finding(node); find != nil {
		return s.looked(find, where, limit)
	}
	if node.Of == nil {
		return mark{}
	}
	before := s.marks[node.Of]
	switch node.Word {
	case "where":
		of, _, _, _ := listed(s.checked[node.Of])
		before.which = before.which || s.criteria(node.Parts[0], func(field string) bool {
			if row, ours := of.(program.Row); ours {
				return private(row.Of, field)
			}
			return before.field(field).any()
		})
		return before
	case "limit":
		if _, letters := s.checked[node.Of].(program.Text); letters {
			// How long the text is now says something about the number.
			before.all = before.any() || s.marks[node.Parts[0]].any()
			return before
		}
		before.which = before.which || s.marks[node.Parts[0]].any()
		return before
	case "pick":
		of, _, _, ours := listed(s.checked[node.Of])
		if !ours {
			of = s.checked[node.Of]
		}
		picked, _, _, ours := listed(kind)
		if !ours {
			picked = kind
		}
		set, _ := picked.(program.Set)
		made := mark{which: before.which || before.all && ours}
		for i, name := range set.Names {
			if row, rows := of.(program.Row); rows {
				made.set(name, stored(row.Of, name, set.Kinds[i]).and(mark{all: before.all}))
			} else {
				one, inside := naming(node.Parts[0].Parts[i])
				made.set(one.Word, before.field(one.Word).only(inside))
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

// private says whether this field of a row is.
func private(table *program.Table, name string) bool {
	field := table.Field(name)
	return field != nil && field.Private
}

// criteria says whether a where compares something private: one of its fields, or what stands behind one.
func (s *scope) criteria(braces *tree.Node, private func(string) bool) bool {
	return slices.ContainsFunc(braces.Parts, func(part *tree.Node) bool {
		is := part
		if part.Kind == tree.Label {
			is = part.Parts[0]
		}
		if is.Kind == tree.Phrase && is.Word == "in" && is.Of == nil {
			is = is.Parts[0]
		}
		return private(part.Word) || s.marks[is].any()
	})
}

// finding gives the read, list or count that this is, with the braces of its where and its limit, or nil.
func finding(node *tree.Node) (find, where, limit *tree.Node) {
	for find = node; find.Of != nil && find.Kind == tree.Phrase; find = find.Of {
		if find.Word == "where" {
			where = find.Parts[0]
		}
		if find.Word == "limit" {
			limit = find.Parts[0]
		}
	}
	if find.Kind != tree.Phrase || find.Word != "read" && find.Word != "list" && find.Word != "count" {
		return nil, nil, nil
	}
	return find, where, limit
}

// looked gives the mark of what the database gives. Which row it is, or which rows are in a list, and how many, says something about what its where compares and about its limit.
func (s *scope) looked(find, where, limit *tree.Node) mark {
	picked := where != nil && s.criteria(where, func(field string) bool { return private(s.tables[find.Parts[0].Word], field) })
	if !picked && !s.marks[limit].any() {
		return mark{}
	}
	if find.Word != "list" {
		return mark{all: true}
	}
	return mark{fields: map[string]mark{"rows": {which: true}, "next": {all: true}}}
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

// inner gives the set of fields that this is, or that a list holds. An empty one has nothing to name.
func inner(kind program.Type) (program.Set, bool) {
	kind = sure(kind)
	if of, _, _, ours := listed(kind); ours {
		return inner(of)
	}
	set, ours := kind.(program.Set)
	return set, ours && len(set.Names) > 0
}

// named refuses a pick in a return that takes a field as a whole, though something further in is private.
func named(braces *tree.Node, is mark, kind program.Type) {
	set, _ := inner(kind)
	for _, part := range braces.Parts {
		one, inside := naming(part)
		field := set.Kinds[slices.Index(set.Names, one.Word)]
		if inside != nil {
			named(inside, is.field(one.Word), field)
			continue
		}
		for _, name := range slices.Sorted(maps.Keys(is.field(one.Word).fields)) {
			fail(part, "%s in %s is private, so the return has to name it, such as %s { %s }", name, one.Word, one.Word, name)
		}
		if deeper, ours := inner(field); ours && is.field(one.Word).all {
			fail(part, "something private is in %s, so the return has to name its fields, such as %s { %s }", one.Word, one.Word, deeper.Names[0])
		}
	}
}

// discreet refuses a return that gives something private out without naming it.
func (s *scope) discreet(node *tree.Node) {
	node = bare(node)
	if node.Kind == tree.Phrase && node.Word == "pick" {
		kind := s.checked[node]
		if find, _, _ := finding(node); find != nil {
			// What is picked of a row stands there by name already.
			return
		}
		named(node.Parts[0], s.marks[node], kind)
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
	if _, ours := inner(s.checked[node]); ours && is.all {
		fail(node, "something private is in this, so the return has to name its fields, such as pick { name }")
	}
	for _, name := range slices.Sorted(maps.Keys(is.fields)) {
		fail(node, "%s in this is private, so the return has to name it, such as pick { %s }", name, name)
	}
}
