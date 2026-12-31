package checker

import (
	"maps"
	"slices"
	"strconv"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// always reads what is true for each row of a table.
func (s *scope) always(line *tree.Node, table *program.Table) {
	for _, part := range line.Block {
		if part.Kind != tree.Phrase || part.Word != "always" {
			continue
		}
		if table.Always != nil {
			fail(part, "always stands once in a table")
		}
		for _, one := range part.Block {
			table.Always = append(table.Always, s.rule(one, table))
		}
	}
}

// rule reads taken == Nothing || taken <= seats, of which all but the last comparison can be missing.
func (s *scope) rule(node *tree.Node, table *program.Table) program.Rule {
	var made program.Rule
	last := bare(node)
	for last.Kind == tree.Symbol && last.Word == "||" {
		// A row of || leans to the left, so the last comparison is on the right.
		made.Unless = append(s.unless(last.Parts[0], table), made.Unless...)
		last = bare(last.Parts[1])
	}
	if last.Kind != tree.Symbol || opposite[last.Word] == "" || last.Parts[0].Kind != tree.Name || table.Field(last.Parts[0].Word) == nil {
		fail(node, "a line under always compares a field with another one or with a fixed value, such as taken <= seats")
	}
	left := table.Field(last.Parts[0].Word)
	made.Sign, made.Left = last.Word, left.Name
	var kind program.Type
	if other := last.Parts[1]; other.Kind == tree.Name && table.Field(other.Word) != nil {
		made.Right, kind = other.Word, table.Field(other.Word).Kind
		if made.Right == made.Left {
			fail(node, "%s is compared with itself", made.Left)
		}
		made.Says = made.Left + " " + made.Sign + " " + made.Right
	} else {
		made.Is, kind = s.fixed(other, table)
		made.Says = made.Left + " " + made.Sign + " " + plainly(other)
	}
	if !alike(left.Kind, kind) {
		fail(node, "%s can't be compared with %s", called(left.Kind), called(kind))
	}
	s.settles(node, left, kind, made)
	return made
}

// unless reads the fields in front of the comparison that make it true when they are Nothing.
func (s *scope) unless(node *tree.Node, table *program.Table) []string {
	node = bare(node)
	if node.Kind == tree.Symbol && node.Word == "||" {
		return append(s.unless(node.Parts[0], table), s.unless(node.Parts[1], table)...)
	}
	if node.Kind != tree.Symbol || node.Word != "==" || node.Parts[0].Kind != tree.Name || node.Parts[1].Kind != tree.Name || node.Parts[1].Word != "Nothing" {
		fail(node, "in front of the comparison stands only a field with == Nothing, such as taken == Nothing || taken <= seats")
	}
	field := table.Field(node.Parts[0].Word)
	if field == nil {
		fail(node, "%s has no field %s", table.Name, node.Parts[0].Word)
	}
	return []string{field.Name}
}

// settles refuses a rule that could be neither true nor false, or that stops being true when a row it points to goes.
func (s *scope) settles(node *tree.Node, left *program.Field, kind program.Type, made program.Rule) {
	fields := map[string]program.Type{made.Left: left.Kind}
	if made.Right != "" {
		fields[made.Right] = kind
	}
	for i, name := range made.Unless {
		if fields[name] == nil || slices.Contains(made.Unless[:i], name) {
			fail(node, "each field with == Nothing stands once in front, and again in the comparison")
		}
		if _, optional := fields[name].(program.Optional); !optional {
			fail(node, "%s is never Nothing", name)
		}
	}
	equals := made.Sign == "==" || made.Sign == "!="
	for _, name := range slices.Sorted(maps.Keys(fields)) {
		optional, ours := fields[name].(program.Optional)
		if !ours || slices.Contains(made.Unless, name) {
			continue
		}
		if !equals {
			fail(node, "%s could be Nothing. %s == Nothing || in front of it rules that out", name, name)
		}
		if pointsTo(optional.Of) == nil {
			continue
		}
		other := left.Kind
		if name == made.Left {
			other = kindOf(made, fields)
		}
		if _, both := other.(program.Optional); made.Sign == "==" && !missing(other) || made.Sign == "!=" && (both || missing(other)) {
			fail(node, "%s becomes Nothing when the row it points to goes, and then this could be false. %s == Nothing || in front of it rules that out", name, name)
		}
	}
	if equals {
		return
	}
	for _, kind := range fields {
		if optional, ours := kind.(program.Optional); ours {
			kind = optional.Of
		}
		_, number := kind.(program.Number)
		_, time := kind.(program.Time)
		if !number && !time {
			fail(node, "%s has no order, so %s doesn't work with it", called(kind), made.Sign)
		}
	}
}

// kindOf gives the type of the right side.
func kindOf(made program.Rule, fields map[string]program.Type) program.Type {
	if made.Right != "" {
		return fields[made.Right]
	}
	if _, nothing := made.Is.(program.FixedNothing); nothing {
		return program.Missing{}
	}
	return program.Boolean{}
}

// fixed reads a value that is the same for every row: a number, a text, true, false, Nothing or a value of an enum.
func (s *scope) fixed(node *tree.Node, table *program.Table) (program.Value, program.Type) {
	switch {
	case node.Kind == tree.Number, node.Kind == tree.Text:
	case node.Kind == tree.Symbol && node.Word == "-" && len(node.Parts) == 1 && node.Parts[0].Kind == tree.Number:
		_, kind := s.value(node)
		return program.FixedNumber{Is: kind.(program.Number).Low}, kind
	case node.Kind == tree.Name && slices.Contains([]string{"true", "false", "Nothing"}, node.Word):
	case node.Kind == tree.Symbol && node.Word == "." && node.Parts[0].Kind == tree.Name && s.enums[node.Parts[0].Word] != nil:
	default:
		fail(node, "a field of %s or a fixed value has to stand here", table.Name)
	}
	return s.value(node)
}

// plainly writes a fixed value as it stands in the program.
func plainly(node *tree.Node) string {
	switch {
	case node.Kind == tree.Text:
		return strconv.Quote(node.Word)
	case node.Kind == tree.Symbol && len(node.Parts) == 1:
		return "-" + node.Parts[0].Word
	case node.Kind == tree.Symbol:
		return node.Parts[0].Word + "." + node.Parts[1].Word
	}
	return node.Word
}
