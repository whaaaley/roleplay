package checker

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// pairs reads { title: newTitle, id } for the fields of a table.
func (s *scope) pairs(node *tree.Node, table *program.Table, where bool) []program.Pair {
	return s.matching(node, func(part *tree.Node) program.Type {
		if part.Word == "id" && where {
			return program.Points{To: table}
		}
		field := table.Field(part.Word)
		if field == nil {
			fail(part, "%s has no field %s that can stand here", table.Name, part.Word)
		}
		return field.Kind
	}, where)
}

// matching reads fields with their values. kind gives the type of each field. A where compares, so limits don't matter there.
func (s *scope) matching(node *tree.Node, kind func(*tree.Node) program.Type, where bool) []program.Pair {
	var pairs []program.Pair
	for _, part := range node.Parts {
		is := part
		if part.Kind == tree.Label && part.Of == nil {
			is = part.Parts[0]
		} else if part.Kind != tree.Name {
			fail(part, "a field has to stand here, such as title: newTitle")
		}
		place := kind(part)
		if slices.ContainsFunc(pairs, func(p program.Pair) bool { return p.Name == part.Word }) {
			fail(part, "%s stands here twice", part.Word)
		}
		if where && several(place) {
			fail(part, "%s consists of several values, so a where can't compare it", part.Word)
		}
		if where && is.Kind == tree.Phrase && is.Word == "in" && is.Of == nil {
			pairs = append(pairs, program.Pair{Name: part.Word, Is: s.among(is, part.Word, place), In: true})
			continue
		}
		if _, secret := place.(program.Secret); secret && !where {
			pairs = append(pairs, program.Pair{Name: part.Word, Is: s.drawn(is, part.Word)})
			continue
		}
		value, given := s.value(is)
		if !where {
			fit(is, part.Word, given, place, "takes")
		} else if !alike(given, place) {
			fail(is, "%s is %s, and this is %s", part.Word, called(place), called(given))
		}
		pairs = append(pairs, program.Pair{Name: part.Word, Is: value})
	}
	return pairs
}

func (s *scope) fresher(node *tree.Node) (program.Value, program.Type) {
	of := node.Parts[0]
	if of.Kind != tree.Brackets || of.Word != "{" || of.Of == nil {
		fail(node, "behind new stands a table and its fields in { }")
	}
	table := s.table(of.Of)
	if s.trial != nil {
		if s.trial.every {
			fail(node, "in a test about every case its rows are made up, so it makes none itself. given design: Team is any row of Team")
		}
		s.trial.rows = true
	}
	pairs := s.pairs(of, table, false)
	s.discreetly(of, table)
	known := []string{"id", "madeAt"}
	for _, field := range table.Fields {
		known = append(known, field.Name)
		_, optional := field.Kind.(program.Optional)
		if _, secret := field.Kind.(program.Secret); secret && s.inside == nil {
			pairs = append(pairs, program.Pair{Name: field.Name, Is: program.NewSecret{}})
		}
		if !optional && !slices.ContainsFunc(pairs, func(p program.Pair) bool { return p.Name == field.Name }) {
			fail(of, "%s is missing here", field.Name)
		}
	}
	return program.New{Table: table, Fields: pairs}, program.Row{Of: table, Known: known, New: true}
}

// clauses are what can stand behind read, list and count, in this order. In another one, limit 2 where { } would look as if it took two rows first.
var clauses = []string{"where", "newest", "limit", "pick"}

// asking reads everything that belongs to one read, list or count.
func (s *scope) asking(node *tree.Node) (program.Value, program.Type, bool) {
	behind, order := map[string]*tree.Node{}, []string{}
	at := node
	for at != nil && at.Kind == tree.Phrase && at.Of != nil {
		if behind[at.Word] != nil {
			fail(at, "%s stands here twice", at.Word)
		}
		order = append(order, at.Word)
		behind[at.Word], at = at, at.Of
	}
	if at.Kind != tree.Phrase || at.Word != "read" && at.Word != "list" && at.Word != "count" {
		return nil, nil, false
	}
	if behind["with"] != nil {
		return nil, nil, false
	}
	if s.building != nil {
		s.value(at)
	}
	// The words were read from the last to the first.
	slices.Reverse(order)
	if !slices.IsSortedFunc(order, func(a, b string) int { return slices.Index(clauses, a) - slices.Index(clauses, b) }) {
		fail(node, "behind %s stand where, newest, limit and pick, in this order", at.Word)
	}
	table := s.table(at.Parts[0])
	if s.trial != nil {
		s.trial.rows = true
	}
	s.tooled(at, at.Word)
	free := s.inside == nil
	if !free {
		*s.touches = true
	}
	find := program.Find{How: at.Word, Table: table, Newest: behind["newest"] != nil, Free: free, At: program.Spot(at.Place)}
	if where := behind["where"]; where != nil {
		find.Where = s.pairs(where.Parts[0], table, true)
		if at.Word != "read" {
			s.openly(where.Parts[0], func(field string) program.Type {
				if one := table.Field(field); one != nil {
					return one.Kind
				}
				return nil
			})
		}
	}
	if at.Word == "read" {
		s.one(at, table, find.Where)
	}
	if s.trial != nil {
		s.trial.at[at] = s.trial.asks
	}
	row := program.Row{Of: table, Known: append(names(all(table)), "madeAt"), Listed: at.Word == "list" && !free}
	if pick := behind["pick"]; pick != nil {
		find.Pick, row.Opened = s.opening(pick.Parts[0], table)
		row.Known = names(find.Pick)
	} else if !free && at.Word != "count" {
		fail(node, "pick { } has to say which fields are read")
	}
	if limit := behind["limit"]; limit != nil {
		value, kind := s.value(limit.Parts[0])
		if number, ours := kind.(program.Number); !ours || number.Low < 1 {
			fail(limit, "a limit is a number from 1 on")
		}
		find.Limit = value
	} else if !free && at.Word == "list" {
		fail(node, "a list needs a limit, such as limit 100")
	}
	if at.Word != "list" && (behind["limit"] != nil || behind["newest"] != nil) {
		fail(node, "limit and newest belong to a list")
	}
	if !free {
		asked := names(find.Pick)
		for _, pair := range find.Where {
			// Who sends a secret has it already.
			if secret := table.Secret(); pair.Name != secret {
				asked = append(asked, pair.Name)
			}
		}
		s.needs(table, program.Read, asked)
	}
	switch at.Word {
	case "count":
		return find, program.Number{Low: 0, High: program.Most}, true
	case "list":
		most := int64(program.Most)
		if limit := behind["limit"]; limit != nil {
			most = s.checked[limit.Parts[0]].(program.Number).High
		}
		rows := program.Rows{Of: row, High: most}
		if find.Limit == nil {
			return find, rows, true
		}
		find.Paged = true
		return find, page(rows), true
	}
	return find, program.Optional{Of: row}, true
}

// one refuses a read that could find several rows.
func (s *scope) one(node *tree.Node, table *program.Table, where []program.Pair) {
	var names []string
	for _, pair := range where {
		if pair.In {
			fail(node, "%s is about one row, so in doesn't go with it", node.Word)
		}
		names = append(names, pair.Name)
	}
	slices.Sort(names)
	secret := table.Secret()
	if slices.Equal(names, []string{"id"}) || secret != "" && slices.Equal(names, []string{secret}) {
		return
	}
	for _, unique := range table.Uniques {
		sorted := slices.Sorted(slices.Values(unique))
		if slices.Equal(names, sorted) {
			return
		}
	}
	fail(node, "%s is about one row, so its where has the id or all fields of a unique", node.Word)
}

// change reads the words behind a row, a set or a list that is here already, such as found pick { }.
func (s *scope) change(node *tree.Node) (program.Value, program.Type) {
	switch node.Word {
	case "limit":
		return s.cut(node)
	case "where":
		return s.where(node)
	case "newest":
		fail(node, "newest belongs to a list from the database")
	}
	of, kind := s.value(node.Of)
	if item, low, high, ours := listed(kind); ours && node.Word == "pick" {
		set, picked := s.picks(node.Parts[0], item)
		return program.Pick{Of: of, Fields: picked}, program.List{Of: set, Low: low, High: high}
	}
	if set, ours := kind.(program.Set); ours {
		if node.Word == "with" {
			return s.changed(node, of, set)
		}
		set, picked := s.picks(node.Parts[0], set)
		return program.Pick{Of: of, Fields: picked}, set
	}
	row, ours := kind.(program.Row)
	if !ours {
		if _, optional := kind.(program.Optional); optional {
			fail(node, "this could be Nothing. if ( … == Nothing) rules that out")
		}
		fail(node, "%s stands behind a row, and this is %s", node.Word, called(kind))
	}
	if node.Word == "with" {
		s.sets(node)
		if secret := row.Of.Secret(); slices.ContainsFunc(node.Parts[0].Parts, func(part *tree.Node) bool { return secret != "" && part.Word == secret }) {
			fail(node.Parts[0], "a row keeps its secret as long as it is there")
		}
		pairs := s.pairs(node.Parts[0], row.Of, false)
		s.discreetly(node.Parts[0], row.Of)
		row.Known = slices.Clone(row.Known)
		for _, pair := range pairs {
			if !slices.Contains(row.Known, pair.Name) {
				row.Known = append(row.Known, pair.Name)
			}
			// What was opened there belongs to the row it pointed to before.
			row.Opened = slices.DeleteFunc(slices.Clone(row.Opened), func(one program.Field) bool { return one.Name == pair.Name })
		}
		row.Set = !row.New
		return program.With{Of: of, Fields: pairs}, row
	}
	set, picked := s.picks(node.Parts[0], row)
	return program.Pick{Of: of, Fields: picked}, set
}

// known gives the type of a field that this row was read with.
func (s *scope) known(node *tree.Node, row program.Row, field string) program.Type {
	if field != "id" && field != "madeAt" && row.Of.Field(field) == nil {
		fail(node, "%s has no field %s", row.Of.Name, field)
	}
	if !slices.Contains(row.Known, field) {
		fail(node, "%s wasn't read. The pick behind the read has to name it", field)
	}
	if field == "id" {
		return program.Points{To: row.Of}
	}
	if field == "madeAt" {
		return program.Time{}
	}
	for _, one := range row.Opened {
		if one.Name == field {
			return one.Kind
		}
	}
	return row.Of.Field(field).Kind
}

func (s *scope) dot(node *tree.Node) (program.Value, program.Type) {
	field := node.Parts[1]
	if node.Parts[0].Kind == tree.Name && s.enums[node.Parts[0].Word] != nil {
		enum := s.enums[node.Parts[0].Word]
		s.home(node.Parts[0].Word)
		if !contains(enum.Values, field.Word) {
			fail(field, "%s has no %s", enum.Name, field.Word)
		}
		s.used(enum)
		return program.FixedChoice{Of: enum, Is: field.Word}, program.Choice{Of: enum}
	}
	of, kind := s.value(node.Parts[0])
	if answer, ours := kind.(program.Answer); ours && answer.Gives != nil {
		kind = answer.Gives
	}
	switch kind := kind.(type) {
	case program.Row, program.Set:
		has := s.part(field, kind, field.Word)
		if one, there := s.names[s.path(node)]; there {
			has = one.kind
		}
		return program.FieldOf{Of: of, Name: field.Word}, has
	case program.Optional:
		fail(node, "this could be Nothing. if ( … == Nothing) rules that out")
	}
	fail(node, "%s has no fields", called(kind))
	return nil, nil
}

// largest is how many fields a set can have, with those of the sets inside. It keeps small what is compared and shown.
const largest = 1000

// size counts the fields of a type, and stops soon after most.
func size(kind program.Type, most int) int {
	switch kind := kind.(type) {
	case program.Optional:
		return size(kind.Of, most)
	case program.List:
		return 1 + size(kind.Of, most)
	case program.Answer:
		if kind.Gives != nil {
			return size(kind.Gives, most)
		}
	case program.Set:
		counted := 0
		for _, one := range kind.Kinds {
			if counted > most {
				break
			}
			counted += 1 + size(one, most)
		}
		return counted
	}
	return 0
}

func (s *scope) set(node *tree.Node) (program.Value, program.Type) {
	var pairs []program.Pair
	set := program.Set{}
	for _, part := range node.Parts {
		is := part
		if part.Kind == tree.Label && part.Of == nil {
			is = part.Parts[0]
		} else if part.Kind != tree.Name {
			fail(part, "a field has to stand here, such as count: 3")
		}
		if slices.Contains(set.Names, part.Word) {
			fail(part, "%s stands here twice", part.Word)
		}
		value, kind := s.value(is)
		if row, ours := kind.(program.Row); ours {
			// A row stands for its id, as in owner: ana.
			kind = program.Points{To: row.Of}
		}
		if whole(kind) {
			fail(is, "a list of whole rows never goes out. pick { } behind it says which fields do")
		}
		pairs = append(pairs, program.Pair{Name: part.Word, Is: value})
		set.Names, set.Kinds = append(set.Names, part.Word), append(set.Kinds, kind)
	}
	return program.Fields{Pairs: pairs}, small(node, set)
}

func (s *scope) asks(node *tree.Node) (program.Value, program.Type) {
	if s.inside != nil {
		fail(node, "a procedure asks no other one")
	}
	who := s.person(node.Parts[0])
	procedure, given, after := s.asked(node.Parts[1])
	number := 0
	if s.trial != nil {
		s.trial.asks++
		s.trial.last, s.trial.latest, s.trial.unsure = procedure, s.trial.asks, false
		s.trial.at[node] = s.trial.asks
		s.trial.requests = append(s.trial.requests, node)
		number = s.trial.asks
	}
	return program.Ask{Who: who, Procedure: procedure, Given: given, After: after, Number: number}, program.Answer{Gives: procedure.Gives}
}

func (s *scope) person(node *tree.Node) program.Value {
	if node.Kind == tree.Name && node.Word == "visitor" {
		return nil
	}
	who, kind := s.value(node)
	if table := pointsTo(kind); table == nil || table.Name != "User" {
		fail(node, "a user or visitor has to stand here")
	}
	return who
}

func (s *scope) asked(node *tree.Node) (procedure *program.Procedure, given []program.Value, after program.Value) {
	if s.tabled {
		fail(node, "someone asks is the only question in its test")
	}
	s.over = s.trial != nil
	if node.Kind != tree.Brackets || node.Word != "(" || node.Of == nil || node.Of.Kind != tree.Name {
		fail(node, "behind asks stands a procedure with ( )")
	}
	procedure = s.procedures[node.Of.Word]
	if procedure == nil {
		s.foreign(node.Of)
		fail(node.Of, "no procedure is called %s", node.Of.Word)
	}
	if s.waiting != nil {
		s.waiting.asked[procedure] = true
	}
	parts := node.Parts
	if last := len(parts) - 1; last >= 0 && parts[last].Kind == tree.Label && parts[last].Word == "after" && procedure.Pages != nil {
		value, kind := s.value(parts[last].Parts[0])
		fit(parts[last].Parts[0], "after", kind, program.Optional{Of: program.Place{Of: procedure.Pages}}, "takes")
		parts, after = parts[:last], value
	}
	if len(parts) != len(procedure.Takes) {
		fail(node, "%s takes %d, and here stand %d", procedure.Name, len(procedure.Takes), len(parts))
	}
	for i, part := range parts {
		value, kind := s.value(part)
		fit(part, procedure.Takes[i].Name, kind, procedure.Takes[i].Kind, "takes")
		given = append(given, value)
	}
	return procedure, given, after
}

func missing(kind program.Type) bool {
	_, ours := kind.(program.Missing)
	return ours
}

// empties says whether a value of this type can be Nothing.
func empties(kind program.Type) bool {
	_, ours := kind.(program.Optional)
	return ours || missing(kind)
}

// alike says whether two values can be compared. Their limits don't matter.
func alike(a, b program.Type) bool {
	if missing(a) || missing(b) {
		return empties(a) && empties(b)
	}
	if optional, ours := a.(program.Optional); ours {
		a = optional.Of
	}
	if optional, ours := b.(program.Optional); ours {
		b = optional.Of
	}
	if _, ours := b.(program.Answer); ours {
		a, b = b, a
	}
	if of, _, _, ours := listed(b); ours {
		other, _, _, both := listed(a)
		return both && (of == nil || other == nil || alike(other, of))
	}
	switch a := a.(type) {
	case program.Number:
		_, ours := b.(program.Number)
		return ours
	case program.Text:
		_, ours := b.(program.Text)
		return ours
	case program.Boolean:
		_, ours := b.(program.Boolean)
		return ours
	case program.Time, program.Choice, program.Place, program.Secret:
		return a == b
	case program.Points:
		return pointsTo(b) == a.To
	case program.Row:
		return pointsTo(b) == a.Of
	case program.Set:
		other, ours := b.(program.Set)
		return ours && sameFields(a, other)
	case program.Answer:
		switch b := b.(type) {
		case program.Outcome, program.Answer:
			return true
		case program.Set:
			gives, ours := a.Gives.(program.Set)
			return ours && sameFields(gives, b)
		}
	}
	return false
}

func sameFields(a, b program.Set) bool {
	if len(a.Names) != len(b.Names) {
		return false
	}
	for i, name := range a.Names {
		j := slices.Index(b.Names, name)
		if j < 0 || !alike(a.Kinds[i], b.Kinds[j]) {
			return false
		}
	}
	return true
}

func (s *scope) compare(node *tree.Node) (program.Value, program.Type) {
	for _, side := range node.Parts {
		if side = bare(side); side.Kind == tree.Name && side.Word == "Nothing" {
			fail(node, "a comparison with Nothing stands alone in its if or expect")
		}
	}
	left, leftKind := s.value(node.Parts[0])
	right, rightKind := s.value(node.Parts[1])
	if !alike(leftKind, rightKind) {
		fail(node, "%s and %s can't be compared", called(leftKind), called(rightKind))
	}
	if !empty(node.Parts[0]) && !empty(node.Parts[1]) {
		s.whole(node, leftKind, rightKind)
	}
	if node.Word != "==" && node.Word != "!=" {
		_, a := leftKind.(program.Number)
		_, b := rightKind.(program.Number)
		_, c := leftKind.(program.Time)
		_, d := rightKind.(program.Time)
		if (!a || !b) && (!c || !d) {
			fail(node, "%s compares two numbers or two times", node.Word)
		}
	}
	tests, weighs := s.against(node.Parts[0], node.Parts[1])
	return program.Compare{Sign: node.Word, Left: left, Right: right, Tests: tests, Weighs: weighs}, program.Boolean{}
}

func (s *scope) logic(node *tree.Node) (program.Value, program.Type) {
	var sides []program.Value
	for i, side := range node.Parts {
		s.settled(side)
		latest := s.since()
		value, kind := s.value(side)
		if i > 0 {
			s.perhaps(latest)
		}
		if _, ours := kind.(program.Boolean); !ours {
			fail(side, "%s takes what is true or false, and this is %s", node.Word, called(kind))
		}
		sides = append(sides, value)
	}
	if node.Word == "!" {
		return program.Not{Of: sides[0]}, program.Boolean{}
	}
	if node.Word == "&&" {
		return program.Both{Left: sides[0], Right: sides[1]}, program.Boolean{}
	}
	return program.Either{Left: sides[0], Right: sides[1]}, program.Boolean{}
}
