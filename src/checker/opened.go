package checker

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// opening reads the pick behind a read or a list, in which a field that points to a row can be opened, such as
// owner { name }. It gives what is asked for, and the types of the fields that were opened.
func (s *scope) opening(braces *tree.Node, table *program.Table) (picked []program.Picked, opened []program.Field) {
	if len(braces.Parts) == 0 {
		fail(braces, "at least one field has to stand here")
	}
	for _, part := range braces.Parts {
		name := part
		if part.Kind == tree.Brackets && part.Word == "{" && part.Of != nil {
			name = part.Of
		}
		if name.Kind != tree.Name || name.Word != "id" && name.Word != "madeAt" && table.Field(name.Word) == nil {
			fail(name, "a field of %s has to stand here", table.Name)
		}
		if slices.ContainsFunc(picked, func(p program.Picked) bool { return p.Name == name.Word }) {
			fail(name, "%s stands here twice", name.Word)
		}
		one := program.Picked{Name: name.Word}
		if name != part {
			var to *program.Table
			if field := table.Field(name.Word); field != nil {
				to = pointsTo(sure(field.Kind))
			}
			if to == nil {
				fail(name, "%s points to no row, so there is nothing to open", name.Word)
			}
			s.used(to)
			inside, further := s.opening(part, to)
			row := program.Row{Of: to, Known: names(inside), Opened: further}
			one.Open = inside
			opened = append(opened, program.Field{Name: name.Word, Kind: program.Optional{Of: s.fields(part, row)}})
		}
		picked = append(picked, one)
	}
	return picked, opened
}

func names(picked []program.Picked) []string {
	made := make([]string, len(picked))
	for i, one := range picked {
		made[i] = one.Name
	}
	return made
}

// all gives every field of a table, as in a test without a pick.
func all(table *program.Table) []program.Picked {
	made := []program.Picked{{Name: "id"}}
	for _, field := range table.Fields {
		made = append(made, program.Picked{Name: field.Name})
	}
	return made
}

// fields gives the set that the known fields of a row make.
func (s *scope) fields(node *tree.Node, row program.Row) program.Set {
	set := program.Set{Names: row.Known}
	for _, field := range row.Known {
		set.Kinds = append(set.Kinds, s.known(node, row, field))
	}
	return set
}

// sure is a type without the Nothing that it could be.
func sure(kind program.Type) program.Type {
	if optional, ours := kind.(program.Optional); ours {
		return optional.Of
	}
	return kind
}

// page is the type of a list with a limit: its rows, and where it goes on.
func page(rows program.Rows) program.Set {
	return program.Set{Names: []string{"rows", "next"}, Kinds: []program.Type{rows, program.Optional{Of: program.Place{Of: rows.Of.Of}}}}
}

// whole says whether there are whole rows in this value, which never go out.
func whole(kind program.Type) bool {
	switch kind := kind.(type) {
	case program.Optional:
		return whole(kind.Of)
	case program.Row, program.Rows:
		return true
	case program.Set:
		return slices.ContainsFunc(kind.Kinds, whole)
	}
	return false
}
