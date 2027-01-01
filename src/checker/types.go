package checker

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// kind reads a type, such as text(1 to 256), optional Team or Note.title.
func (s *scope) kind(node *tree.Node) (kind program.Type, partOf bool) {
	switch node.Kind {
	case tree.Name:
		if node.Word == "secret" {
			fail(node, "secret stands only behind a field of a table")
		}
		if node.Word == "boolean" {
			return program.Boolean{}, false
		}
		if node.Word == "time" {
			return program.Time{}, false
		}
		if enum := s.enums[node.Word]; enum != nil {
			s.home(node.Word)
			s.used(enum)
			return program.Choice{Of: enum}, false
		}
		if table := s.tables[node.Word]; table != nil {
			return program.Points{To: s.table(node)}, false
		}
		if s.words[node.Word] {
			fail(node, "%s doesn't work yet as a type", node.Word)
		}
		fail(node, "no table or enum is called %s%s", node.Word, s.elsewhere(node.Word))
	case tree.Phrase:
		if node.Word == "private" {
			fail(node, "private stands only behind a field of a table, in front of all else")
		}
		if node.Word == "optional" && node.Of == nil {
			of, part := s.kind(node.Parts[0])
			if part {
				fail(node, "optional and partOf don't go together")
			}
			if _, twice := of.(program.Optional); twice {
				fail(node, "this is optional already")
			}
			return program.Optional{Of: of}, false
		}
		if node.Word == "partOf" && node.Of == nil {
			of, _ := s.kind(node.Parts[0])
			if _, ours := of.(program.Points); !ours {
				fail(node, "behind partOf stands a table")
			}
			return of, true
		}
		fail(node, "%s doesn't work yet as a type", node.Word)
	case tree.Symbol:
		if node.Word == "." && node.Parts[0].Kind == tree.Name {
			table := s.table(node.Parts[0])
			name := node.Parts[1].Word
			if name == "id" {
				return program.Points{To: table}, false
			}
			if field := table.Field(name); field != nil {
				return field.Kind, false
			}
			fail(node.Parts[1], "%s has no field %s", table.Name, name)
		}
	case tree.Brackets:
		if node.Word == "[" && node.Of != nil {
			return s.listOf(node), false
		}
		if node.Word == "{" && node.Of == nil {
			return s.setOf(node), false
		}
		if node.Of != nil && node.Of.Kind == tree.Name && node.Word == "(" && len(node.Parts) == 1 {
			low, high := s.limits(node.Parts[0])
			if node.Of.Word == "number" {
				return program.Number{Low: low, High: high}, false
			}
			if node.Of.Word == "text" {
				if low < 0 || high > program.Longest {
					fail(node.Parts[0], "a text has from 0 to %d characters", program.Longest)
				}
				return program.Text{Low: low, High: high}, false
			}
		}
	case tree.Number, tree.Text, tree.Label:
	}
	fail(node, "a type has to stand here, such as text(1 to 256), number(0 to 9) or User")
	return nil, false
}

// listOf reads a type such as Note.id[0 to 50].
func (s *scope) listOf(node *tree.Node) program.Type {
	of, partOf := s.kind(bare(node.Of))
	if partOf {
		fail(node, "partOf and a list don't go together")
	}
	if len(node.Parts) != 1 {
		fail(node, "between [ and ] stands how many there can be, such as 0 to 50")
	}
	low, high := s.limits(node.Parts[0])
	if low < 0 {
		fail(node.Parts[0], "a list has 0 items at least")
	}
	return small(node, program.List{Of: of, Low: low, High: high})
}

// setOf reads a type such as { price: number(0 to 100), title: Note.title }.
func (s *scope) setOf(node *tree.Node) program.Type {
	set := program.Set{}
	if len(node.Parts) == 0 {
		fail(node, "at least one field has to stand here")
	}
	for _, part := range node.Parts {
		if part.Kind != tree.Label || part.Of != nil || len(part.Parts) != 1 {
			fail(part, "a field and its type have to stand here, such as price: number(0 to 100)")
		}
		if slices.Contains(set.Names, part.Word) {
			fail(part, "%s stands here twice", part.Word)
		}
		kind, partOf := s.kind(part.Parts[0])
		if partOf {
			fail(part, "partOf stands only in a table")
		}
		set.Names, set.Kinds = append(set.Names, part.Word), append(set.Kinds, kind)
	}
	return small(node, set)
}

func (s *scope) limits(node *tree.Node) (low, high int64) {
	if node.Kind != tree.Symbol || node.Word != "to" {
		fail(node, "two limits have to stand here, such as 1 to 256")
	}
	fixed := func(side *tree.Node) int64 {
		_, kind := s.value(side)
		number, ours := kind.(program.Number)
		if !ours || number.Low != number.High {
			fail(side, "a limit is a fixed number")
		}
		return number.Low
	}
	low, high = fixed(node.Parts[0]), fixed(node.Parts[1])
	if low > high {
		fail(node, "the smaller number stands first")
	}
	return low, high
}

func (s *scope) table(node *tree.Node) *program.Table {
	if node.Kind != tree.Name {
		fail(node, "the name of a table has to stand here")
	}
	table := s.tables[node.Word]
	if table == nil {
		fail(node, "no table is called %s%s", node.Word, s.elsewhere(node.Word))
	}
	s.home(node.Word)
	s.settle(table)
	s.used(table)
	return table
}

// fit refuses a value that might not fit where it goes.
func fit(node *tree.Node, name string, value, place program.Type, does string) {
	if !fits(value, place) {
		fail(node, "%s %s %s, and this is %s", name, does, called(place), called(value))
	}
}

func fits(value, place program.Type) bool {
	if optional, ours := place.(program.Optional); ours {
		if _, nothing := value.(program.Missing); nothing {
			return true
		}
		if inner, both := value.(program.Optional); both {
			value = inner.Of
		}
		return fits(value, optional.Of)
	}
	switch place := place.(type) {
	case program.Number:
		number, ours := value.(program.Number)
		return ours && number.Low >= place.Low && number.High <= place.High
	case program.Text:
		text, ours := value.(program.Text)
		return ours && text.Low >= place.Low && text.High <= place.High
	case program.Boolean:
		_, ours := value.(program.Boolean)
		return ours
	case program.Time, program.Choice, program.Place, program.Secret:
		return value == place
	case program.Points:
		return pointsTo(value) == place.To
	case program.List:
		list, ours := value.(program.List)
		return ours && list.Low >= place.Low && list.High <= place.High && (list.Of == nil || fits(list.Of, place.Of))
	case program.Set:
		set, ours := value.(program.Set)
		return ours && len(set.Names) == len(place.Names) && !slices.ContainsFunc(set.Names, func(name string) bool {
			at := slices.Index(place.Names, name)
			return at < 0 || !fits(set.Kinds[slices.Index(set.Names, name)], place.Kinds[at])
		})
	}
	return false
}

// joined gives a type that holds the values of both, if there is one.
func joined(a, b program.Type) (program.Type, bool) {
	switch a := a.(type) {
	case program.Number:
		if b, ours := b.(program.Number); ours {
			return program.Number{Low: min(a.Low, b.Low), High: max(a.High, b.High), NotZero: !a.Zero() && !b.Zero()}, true
		}
	case program.Text:
		if b, ours := b.(program.Text); ours {
			return program.Text{Low: min(a.Low, b.Low), High: max(a.High, b.High)}, true
		}
	case program.Boolean:
		if _, ours := b.(program.Boolean); ours {
			return a, true
		}
	case program.Time, program.Choice, program.Place, program.Secret:
		if a == b {
			return a, true
		}
	case program.Points:
		if b, ours := b.(program.Points); ours && a.To == b.To {
			return a, true
		}
	case program.Missing:
		switch b := b.(type) {
		case program.Missing, program.Optional:
			return b, true
		}
		return program.Optional{Of: b}, true
	case program.Optional:
		if b, ours := b.(program.Optional); ours {
			of, both := joined(a.Of, b.Of)
			return program.Optional{Of: of}, both
		}
		if _, ours := b.(program.Missing); ours {
			return a, true
		}
		of, both := joined(a.Of, b)
		return program.Optional{Of: of}, both
	case program.Set:
		if b, ours := b.(program.Set); ours {
			return joinedSets(a, b)
		}
	case program.List:
		if b, ours := b.(program.List); ours {
			of, both := joinedItems(a.Of, b.Of)
			return program.List{Of: of, Low: min(a.Low, b.Low), High: max(a.High, b.High)}, both
		}
	}
	switch b.(type) {
	case program.Missing, program.Optional:
		return joined(b, a)
	}
	return nil, false
}

func joinedSets(a, b program.Set) (program.Type, bool) {
	made := program.Set{Names: a.Names}
	for i, name := range a.Names {
		at := slices.Index(b.Names, name)
		if at < 0 {
			return nil, false
		}
		both, ours := joined(a.Kinds[i], b.Kinds[at])
		if !ours {
			return nil, false
		}
		made.Kinds = append(made.Kinds, both)
	}
	return made, len(a.Names) == len(b.Names)
}

// pointsTo gives the table of a row or an id, or nil.
func pointsTo(kind program.Type) *program.Table {
	switch kind := kind.(type) {
	case program.Points:
		return kind.To
	case program.Row:
		return kind.Of
	}
	return nil
}

func called(kind program.Type) string {
	switch kind := kind.(type) {
	case program.Number:
		if kind.Low == kind.High {
			return fmt.Sprintf("the number %d", kind.Low)
		}
		return fmt.Sprintf("a number(%d to %d)", kind.Low, kind.High)
	case program.Text:
		if kind.Low == kind.High {
			return fmt.Sprintf("a text of %d characters", kind.Low)
		}
		return fmt.Sprintf("a text(%d to %d)", kind.Low, kind.High)
	case program.Boolean:
		return "true or false"
	case program.Missing:
		return "Nothing"
	case program.Optional:
		return called(kind.Of) + " or Nothing"
	case program.Points:
		return "the id of a " + kind.To.Name
	case program.Time:
		return "a time"
	case program.Secret:
		return "the secret of a " + kind.Of.Name
	case program.Choice:
		return "a " + kind.Of.Name
	case program.Place:
		return "where a list of " + kind.Of.Name + " goes on"
	case program.Row:
		return "a row of " + kind.Of.Name
	case program.Set:
		var parts []string
		for i, name := range kind.Names {
			parts = append(parts, name+": "+called(kind.Kinds[i]))
		}
		return "{ " + strings.Join(parts, ", ") + " }"
	case program.List:
		if kind.Of == nil {
			return "an empty list"
		}
		if kind.Low == kind.High {
			return fmt.Sprintf("a list of %d, each %s", kind.Low, called(kind.Of))
		}
		return fmt.Sprintf("a list of %d to %d, each %s", kind.Low, kind.High, called(kind.Of))
	case program.Answer, program.Outcome:
		return "an answer"
	}
	if rows, ours := kind.(program.Rows); ours {
		return "a list of rows of " + rows.Of.Of.Name
	}
	return "a list such as 1 to 10"
}

func (s *scope) tableOf(line *tree.Node) {
	old := s.tables[line.Parts[0].Word]
	table := s.titled(line)
	s.columns(line, table)
	s.always(line, table)
	s.rights(line, table)
	if old != nil {
		s.replace(line.Parts[0], old)
	}
}

// titled makes a table with its name alone, so that a field can point to its own kind.
func (s *scope) titled(line *tree.Node) *program.Table {
	head := line.Parts[0]
	if head.Kind != tree.Name || head.Word[0] > 'Z' {
		fail(head, "the name of a table begins with a capital")
	}
	if s.enums[head.Word] != nil || s.fresh[head.Word] {
		fail(head, "something is called %s already", head.Word)
	}
	table := &program.Table{Name: head.Word, Size: weight(line)}
	s.tables[head.Word], s.fresh[head.Word] = table, true
	return table
}

// columns reads the fields, and which of them are unique.
func (s *scope) columns(line *tree.Node, table *program.Table) {
	for _, part := range line.Block {
		if part.Kind == tree.Phrase && (part.Word == "can" || part.Word == "always") {
			continue
		}
		if part.Kind == tree.Brackets && part.Of != nil && part.Of.Word == "unique" && part.Word == "(" {
			unique := fieldsOf(part, table)
			for i, name := range unique {
				if name == "id" {
					continue
				}
				if _, optional := table.Field(name).Kind.(program.Optional); optional {
					fail(part.Parts[i], "%s is optional, so it can't be in a unique", name)
				}
			}
			table.Uniques = append(table.Uniques, unique)
			continue
		}
		if part.Kind != tree.Label || part.Of != nil || len(part.Parts) != 1 {
			fail(part, "a field has to stand here, such as title: text(1 to 256)")
		}
		if part.Word == "id" || part.Word == "madeAt" || table.Field(part.Word) != nil {
			fail(part, "%s has a field %s already", table.Name, part.Word)
		}
		of, private := part.Parts[0], false
		if of.Kind == tree.Phrase && of.Word == "private" && of.Of == nil {
			of, private = of.Parts[0], true
		}
		var kind program.Type
		var partOf bool
		if of.Kind == tree.Name && of.Word == "secret" {
			if other := table.Secret(); other != "" {
				fail(part, "%s has a secret already, which is %s", table.Name, other)
			}
			if private {
				fail(part, "a secret never goes out, so it needs no private")
			}
			kind = program.Secret{Of: table}
		} else {
			kind, partOf = s.kind(of)
		}
		if _, secret := kind.(program.Secret); !secret && carries(kind) || secret && of.Kind != tree.Name {
			fail(part, "a secret stands only in the table it opens")
		}
		if several(kind) {
			fail(part, "a field of a table holds one value, and no list or set")
		}
		if partOf && pointsTo(kind) == table {
			fail(part, "a table can't be part of itself")
		}
		table.Fields = append(table.Fields, program.Field{Name: part.Word, Kind: kind, PartOf: partOf, Private: private})
	}
}

// rights reads who may do what.
func (s *scope) rights(line *tree.Node, table *program.Table) {
	for _, part := range line.Block {
		if part.Kind == tree.Phrase && part.Word == "can" {
			for _, one := range part.Block {
				table.Rights = append(table.Rights, s.right(one, table))
			}
		}
	}
}

// replace takes an older table of the same name away, with all that was made for it.
func (s *scope) replace(head *tree.Node, old *program.Table) {
	for _, other := range s.tables {
		for _, field := range other.Fields {
			kind := field.Kind
			if optional, ours := kind.(program.Optional); ours {
				kind = optional.Of
			}
			if pointsTo(kind) == old && other.Name != old.Name {
				fail(head, "%s points to %s, so it can't be made anew", other.Name, old.Name)
			}
		}
	}
	s.forget(old)
	maps.DeleteFunc(s.names, func(_ string, one name) bool { return holds(one.kind, old) })
}

// holds says whether a value of this type has something to do with this table or enum.
func holds(kind program.Type, table any) bool {
	switch kind := kind.(type) {
	case program.Optional:
		return holds(kind.Of, table)
	case program.Rows:
		return kind.Of.Of == table
	case program.Choice:
		return kind.Of == table
	case program.Secret:
		return kind.Of == table
	case program.Place:
		return kind.Of == table
	case program.List:
		return kind.Of != nil && holds(kind.Of, table)
	case program.Answer:
		return kind.Gives != nil && holds(kind.Gives, table)
	case program.Set:
		return slices.ContainsFunc(kind.Kinds, func(one program.Type) bool { return holds(one, table) })
	}
	to := pointsTo(kind)
	return to != nil && to == table
}

func fieldsOf(node *tree.Node, table *program.Table) []string {
	var fields []string
	if len(node.Parts) == 0 {
		fail(node, "at least one field has to stand here")
	}
	for _, part := range node.Parts {
		if part.Kind != tree.Name || part.Word != "id" && table.Field(part.Word) == nil {
			fail(part, "a field of %s has to stand here", table.Name)
		}
		if slices.Contains(fields, part.Word) {
			fail(part, "%s stands here twice", part.Word)
		}
		fields = append(fields, part.Word)
	}
	return fields
}

func (s *scope) right(line *tree.Node, table *program.Table) program.Right {
	verbs := []program.Verb{program.Read, program.Add, program.Edit, program.Remove, program.Attach}
	if line.Kind != tree.Label || !slices.Contains(verbs, program.Verb(line.Word)) {
		fail(line, "a right has to stand here: read, add, edit, remove or attach, with a colon")
	}
	made := program.Right{Verb: program.Verb(line.Word), Line: line.Place.Line}
	if line.Of != nil {
		if made.Verb == program.Remove || made.Verb == program.Attach {
			fail(line.Of, "%s is about the whole row, so no fields stand behind it", line.Word)
		}
		named := *line.Of
		named.Parts = nil
		for _, part := range line.Of.Parts {
			if part.Kind == tree.Symbol && part.Word == "to" {
				if made.Verb == program.Read {
					fail(part, "reading sets no value, so nothing stands behind to")
				}
				if part.Parts[0].Kind != tree.Name || table.Field(part.Parts[0].Word) == nil {
					fail(part.Parts[0], "a field of %s has to stand here", table.Name)
				}
				made.To = append(made.To, program.Pair{Name: part.Parts[0].Word, Is: s.setTo(part.Parts[1], table.Field(part.Parts[0].Word))})
				part = part.Parts[0]
			} else if made.Verb == program.Add {
				fail(part, "add is about the whole row. A field stands behind it only with a value, such as add(done to false)")
			}
			named.Parts = append(named.Parts, part)
		}
		made.Fields = fieldsOf(&named, table)
	}
	for _, part := range line.Parts {
		made.Who = append(made.Who, s.who(part, table))
	}
	return made
}

// setTo reads the value behind to in a right.
func (s *scope) setTo(node *tree.Node, field *program.Field) program.Value {
	var value program.Value
	var kind program.Type
	switch {
	case node.Kind == tree.Name && node.Word == "me":
		value, kind = program.Me{}, program.Points{To: s.tables["User"]}
	case node.Kind == tree.Name && slices.Contains([]string{"true", "false", "Nothing", "now"}, node.Word):
		value, kind = s.value(node)
	case node.Kind == tree.Symbol && node.Word == "." && node.Parts[0].Kind == tree.Name && s.enums[node.Parts[0].Word] != nil:
		value, kind = s.value(node)
	default:
		fail(node, "behind to stands a value of an enum, true, false, Nothing, me or now")
	}
	fit(node, field.Name, kind, field.Kind, "takes")
	return value
}

func (s *scope) who(node *tree.Node, table *program.Table) []program.Who {
	if node.Kind == tree.Symbol && node.Word == "&&" {
		return append(s.who(node.Parts[0], table), s.who(node.Parts[1], table)...)
	}
	holdsUser := func(at *tree.Node, field *program.Field) *program.Table {
		if field == nil {
			with := s.elsewhere(at.Word)
			if secret := table.Secret(); with == "" && secret != "" && at == node {
				with = fmt.Sprintf(", or %s, which is the secret of %s", secret, table.Name)
			}
			fail(at, "a field that holds a user has to stand here, or anyone or signedIn%s", with)
		}
		return pointsTo(sure(field.Kind))
	}
	if node.Kind == tree.Name {
		caller, field := s.asker(node.Word), table.Field(node.Word)
		holds := node.Word == table.Secret()
		if caller != nil && field != nil {
			if to := pointsTo(sure(field.Kind)); holds || to != nil && to.Name == "User" {
				fail(node, "%s is a caller and also a field of %s, so nothing says which one has this right. Give one of them another name", node.Word, table.Name)
			}
		}
		if holds {
			return []program.Who{{Holder: true, Path: []string{node.Word}}}
		}
		if caller != nil {
			return []program.Who{{Caller: caller}}
		}
		if to := holdsUser(node, field); to == nil || to.Name != "User" {
			fail(node, "%s holds no user", node.Word)
		}
		return []program.Who{{Path: []string{node.Word}}}
	}
	if node.Kind == tree.Symbol && node.Word == "." && node.Parts[0].Kind == tree.Name {
		through := holdsUser(node.Parts[0], table.Field(node.Parts[0].Word))
		if through == nil {
			fail(node.Parts[0], "%s points to no row", node.Parts[0].Word)
		}
		if to := holdsUser(node.Parts[1], through.Field(node.Parts[1].Word)); to == nil || to.Name != "User" {
			fail(node.Parts[1], "%s holds no user", node.Parts[1].Word)
		}
		return []program.Who{{Path: []string{node.Parts[0].Word, node.Parts[1].Word}}}
	}
	if node.Kind == tree.Brackets && node.Word == "(" && node.Of != nil && node.Of.Kind == tree.Name {
		return []program.Who{s.playing(node, table)}
	}
	fail(node, "this doesn't work yet as somebody who has a right")
	return nil
}
