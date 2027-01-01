package checker

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

func (s *scope) procedure(line *tree.Node) {
	title := s.title(line.Parts[0], "procedure")
	made := &program.Procedure{Name: title.Word, Uses: program.Uses{}, Size: weight(line)}
	in := s.block()
	in.inside, in.uses, in.names, in.written, in.touches = made, made.Uses, map[string]name{}, false, new(bool)
	made.Takes = in.parameters(line.Parts[0])
	body := line.Block
	for len(body) > 0 && body[0].Kind == tree.Label {
		in.describes(body[0], made)
		body = body[1:]
	}
	if made.Fails == "" {
		fail(line, "a procedure needs a line such as fails: \"Failed to save the note.\"")
	}
	if len(body) == 0 {
		fail(line, "this procedure has no steps")
	}
	made.Steps = in.steps(body, false)
	if _, ends := made.Steps[len(made.Steps)-1].(program.Return); !ends {
		fail(body[len(body)-1], "a procedure ends in a return")
	}
	if made.AtMost > 0 && made.Only == nil {
		fail(line, "atMost: counts what is written, and without only: %s writes nothing", title.Word)
	}
	if made.AtMost > 0 && !made.NeedsUser && !made.Known {
		fail(line, "a visitor could write with %s, and one can't be told from another. So nobody can count how often each does", title.Word)
	}
	if secrets := slices.DeleteFunc(slices.Clone(made.Takes), func(one program.Parameter) bool { return !carries(one.Kind) }); made.AtMost > 0 && !made.NeedsUser && len(secrets) > 1 {
		fail(line, "atMost: counts somebody without an account by the secret they send, and %s takes %d of them", title.Word, len(secrets))
	}
	if made.Who != nil && *in.touches {
		fail(line, "%s touches a table, and there the rights say who may. So it has no who:", title.Word)
	}
	if made.Who == nil && !*in.touches {
		fail(line, "%s touches no table, so it says who may ask, such as who: signedIn", title.Word)
	}
	for _, parameter := range made.Takes {
		if made.Pages != nil && (parameter.Name == "after" || parameter.Name == "steps") {
			fail(line, "a list takes %s by itself, so no parameter can be called so", parameter.Name)
		}
	}
	made.SignedIn = s.callers["signedIn"]
	if s.waiting != nil && s.waiting.signedIn != nil {
		made.SignedIn = s.waiting.signedIn
	} else if s.waiting != nil && (made.NeedsUser || made.Uses[s.tables["User"]]) {
		fail(line, "%s has to know who is signed in, and nothing says so yet. caller signedIn { knownUser } does", title.Word)
	}
	s.uses = made.Uses
	s.used(made.SignedIn)
	s.uses = nil
	if unknown(made.Gives) {
		fail(title, "nothing says what would be in a list that %s gives", title.Word)
	}
	s.procedures[title.Word], s.fresh[title.Word] = made, true
}

func (s *scope) describes(line *tree.Node, made *program.Procedure) {
	if line.Word == "fails" {
		if made.Fails != "" || len(line.Parts) != 1 || line.Parts[0].Kind != tree.Text || line.Parts[0].Word == "" {
			fail(line, "fails: stands here once, with one text")
		}
		made.Fails = line.Parts[0].Word
		return
	}
	if line.Word == "who" {
		if made.Who != nil || made.Fails != "" || made.Only != nil || len(line.Parts) != 1 || line.Parts[0].Kind != tree.Name {
			fail(line, "who: stands once, above fails:, with one caller")
		}
		made.Who = s.asker(line.Parts[0].Word)
		if made.Who == nil {
			fail(line.Parts[0], "no caller is called %s", line.Parts[0].Word)
		}
		s.used(made.Who)
		return
	}
	if line.Word == "atMost" {
		s.often(line, made)
		return
	}
	if line.Word != "only" {
		fail(line, "above its steps a procedure has only who:, fails:, atMost: and only:, and %s: is none of them", line.Word)
	}
	if made.Only != nil || made.Fails == "" {
		fail(line, "only: stands once, below fails:")
	}
	lines := append(line.Parts, line.Block...)
	if len(line.Parts) > 1 || len(line.Block) == 1 {
		fail(line, "one promise stands behind only:, and several below it, one on each line")
	}
	for _, promise := range lines {
		made.Only = append(made.Only, s.promise(promise))
	}
}

func (s *scope) promise(node *tree.Node) program.Promise {
	verbs := map[string]program.Verb{"add": program.Add, "edit": program.Edit, "remove": program.Remove}
	made := program.Promise{Most: 1}
	at := node
	if at.Kind == tree.Phrase && at.Word == "limit" {
		_, kind := s.value(at.Parts[0])
		most, ours := kind.(program.Number)
		if !ours || most.Low != most.High || most.Low < 2 {
			fail(at, "the limit is a fixed number from 2 on")
		}
		made.Most, at = most.Low, at.Of
	}
	var where *tree.Node
	if at.Kind == tree.Phrase && at.Word == "where" {
		where, at = at.Parts[0], at.Of
	}
	if at.Kind != tree.Phrase || verbs[at.Word] == "" {
		fail(at, "a promise begins with add, edit or remove")
	}
	made.Verb, made.Table = verbs[at.Word], s.table(at.Parts[0])
	s.own(at.Parts[0], made.Table)
	if where != nil {
		made.Where = s.pairs(where, made.Table, true)
	}
	if made.Verb != program.Add {
		s.one(at, made.Table, made.Where)
	}
	return made
}

// often reads atMost: 20 each hour.
func (s *scope) often(line *tree.Node, made *program.Procedure) {
	if made.AtMost > 0 || made.Fails == "" || made.Only != nil {
		fail(line, "atMost: stands once, between fails: and only:")
	}
	spans := map[string]int64{"minute": 60_000, "hour": 3_600_000, "day": 86_400_000}
	if len(line.Parts) == 1 && line.Parts[0].Kind == tree.Symbol && line.Parts[0].Word == "each" && line.Parts[0].Parts[1].Kind == tree.Name {
		count, span := line.Parts[0].Parts[0], line.Parts[0].Parts[1]
		_, kind := s.value(count)
		if number, ours := kind.(program.Number); ours && number.Low == number.High && number.Low >= 1 && number.Low <= 1000 && spans[span.Word] > 0 {
			made.AtMost, made.Each = number.Low, spans[span.Word]
			return
		}
	}
	fail(line, "behind atMost: stands a number from 1 to 1000, each, and minute, hour or day, such as 20 each hour")
}

func (s *scope) condition(line *tree.Node) program.Step {
	if s.inside == nil && s.building == nil && s.trial == nil {
		fail(line, "an if stands only in a procedure, a function or a test about every case")
	}
	head := line.Parts[0]
	if len(head.Parts) != 1 {
		fail(head, "one condition stands behind if")
	}
	if s.trial != nil {
		return s.forks(line, head.Parts[0])
	}
	holds, name, nothing := s.holds(head.Parts[0])
	inner := s.block()
	if name != "" && !nothing {
		inner.ruleOut(name)
	}
	inner.narrow(head.Parts[0], true)
	steps := inner.steps(line.Block, false)
	if inner.dead {
		steps = nil
	} else if _, ends := steps[len(steps)-1].(program.Return); !ends {
		fail(line.Block[len(line.Block)-1], "an if ends in a return")
	}
	if name != "" && nothing {
		s.ruleOut(name)
	}
	s.narrow(head.Parts[0], false)
	return program.If{Holds: holds, Steps: steps, Line: line.Place.Line}
}

// ruleOut says that this name or field is not Nothing from here on.
func (s *scope) ruleOut(word string) {
	one := s.names[word]
	if optional, ours := one.kind.(program.Optional); ours {
		one.kind = optional.Of
		s.names[word] = one
	}
}

// holds checks a condition. For one such as found == Nothing it gives the name, or the path of a field, and whether it is Nothing where the condition holds.
func (s *scope) holds(node *tree.Node) (holds program.Value, about string, nothing bool) {
	node = bare(node)
	if node.Kind == tree.Symbol && (node.Word == "==" || node.Word == "!=") {
		for i, side := range node.Parts {
			if side = bare(side); side.Kind != tree.Name || side.Word != "Nothing" {
				continue
			}
			with := bare(node.Parts[1-i])
			other, kind := s.value(with)
			// A test with rows gives a name its value right there, so one can see whether that is Nothing.
			if _, ours := kind.(program.Optional); !ours && (s.trial == nil || s.trial.every || with.Kind != tree.Name) {
				fail(node, "this is never Nothing")
			}
			if about = s.path(with); about != "" {
				one := s.names[about]
				one.kind = kind
				s.names[about] = one
			}
			tests, _ := s.against(node.Parts[0], node.Parts[1])
			return program.Compare{Sign: node.Word, Left: other, Right: program.FixedNothing{}, Tests: tests}, about, node.Word == "=="
		}
	}
	holds, kind := s.value(node)
	if _, ours := kind.(program.Boolean); !ours {
		fail(node, "a condition has to stand here, and this is %s", called(kind))
	}
	return holds, "", false
}

func (s *scope) back(line *tree.Node) program.Step {
	if s.building != nil {
		return s.give(line)
	}
	if s.inside == nil {
		fail(line, "a return stands only in a procedure or a function")
	}
	value, kind := s.value(line.Parts[0])
	switch kind := kind.(type) {
	case program.Row:
		fail(line, "a whole row never goes out. pick { } behind it says which fields do")
	case program.Optional, program.Missing:
		fail(line, "this could be Nothing. if ( … == Nothing) rules that out")
	case program.Outcome:
		is, written := value.(program.FixedOutcome)
		if !written {
			fail(line.Parts[0], "the answer itself has to stand here: Done, NotFound or Refused")
		}
		if is.Is == "Worked" || is.Is == "SignedOut" {
			fail(line, "only Done, NotFound and Refused can be returned")
		}
		if is.Is == "Done" {
			s.inside.Done = true
		}
	case program.Set:
		if find, ours := value.(program.Find); ours {
			if s.inside.Gives != nil && s.inside.Pages == nil {
				fail(line, "each return of a procedure gives a list, or none does")
			}
			s.inside.Pages = find.Table
			rows := kind.Kinds[0].(program.Rows)
			kind.Kinds = []program.Type{program.List{Of: s.fields(line, rows.Of), Low: rows.Low, High: rows.High}, kind.Kinds[1]}
		} else if whole(kind) {
			fail(line.Parts[0], "whole rows never go out. A list goes out as it is, as in return list Note limit 100 pick { id }, and its rows with a pick, as in return { notes: found.rows pick { id } }")
		} else if s.inside.Pages != nil {
			fail(line, "each return of a procedure gives a list, or none does")
		}
		if carries(kind) {
			fail(line.Parts[0], "a secret never goes out")
		}
		s.discreet(line.Parts[0])
		s.gives(line, kind)
	default:
		fail(line, "fields go out, such as return { count: 3 }, or Done")
	}
	if s.inside.Done && s.inside.Gives != nil {
		fail(line, "when all goes well, a procedure gives either Done or fields, and not sometimes the one and sometimes the other")
	}
	return program.Return{Is: value, At: program.Spot(line.Place)}
}

func (s *scope) gives(line *tree.Node, kind program.Type) {
	if s.inside.Gives != nil {
		both, ours := joined(s.inside.Gives, kind)
		if !ours {
			fail(line, "each return of a procedure gives the same fields, and one above gives others")
		}
		kind = both
	}
	s.inside.Gives = kind
}

func (s *scope) write(line *tree.Node) program.Step {
	value, kind := s.value(line.Parts[0])
	row, ours := kind.(program.Row)
	if !ours {
		fail(line.Parts[0], "behind %s stands a row, and this is %s", line.Word, called(kind))
	}
	if line.Word == "saveOnce" {
		s.stored(line, row)
	}
	if row.Listed {
		fail(line.Parts[0], "this row comes from a list, which may be old. read it again by its id")
	}
	verb := program.Remove
	if line.Word != "remove" {
		if !row.New && !row.Set {
			fail(line.Parts[0], "nothing is different in this row. with { } says what changes")
		}
		verb = program.Edit
		if row.New {
			verb = program.Add
		}
	} else if row.New || row.Set {
		fail(line.Parts[0], "only a row that was read can be removed")
	}
	if s.trial != nil && s.trial.every {
		fail(line, "in a test about every case its rows are made up, so it saves and removes none itself")
	}
	if s.over {
		fail(line, "somebody has asked already, so the test saves and removes nothing any more")
	}
	s.tooled(line, line.Word)
	s.own(line, row.Of)
	if s.inside != nil {
		*s.touches = true
		if s.written && !s.planned {
			fail(line, "a procedure writes once on each way through it. Several writes stand one right behind the other")
		}
		s.written = true
		s.promised(line, verb, row.Of)
	}
	if verb == program.Add && line.Parts[0].Kind == tree.Name {
		// From here on it is a stored row, so a with changes it.
		row.New = false
		one := s.names[line.Parts[0].Word]
		one.kind = row
		s.names[line.Parts[0].Word] = one
	}
	if verb == program.Remove {
		return program.Delete{Row: value, Table: row.Of, Free: s.inside == nil, At: program.Spot(line.Place)}
	}
	return program.Save{Row: value, Table: row.Of, Free: s.inside == nil, Once: line.Word == "saveOnce", Verb: verb, At: program.Spot(line.Place)}
}

// stored refuses a saveOnce that could leave somebody with a row that isn't stored.
func (s *scope) stored(line *tree.Node, row program.Row) {
	if s.inside == nil {
		fail(line, "saveOnce stands only in a procedure. A test knows what is there")
	}
	if made := line.Parts[0]; made.Kind != tree.Phrase || made.Word != "new" || made.Of != nil {
		fail(line.Parts[0], "behind saveOnce stands new with its fields, and no name, since the row may not be the one that is stored")
	}
	if len(row.Of.Uniques) != 1 {
		fail(line, "saveOnce needs a table with exactly one unique, and %s has %d", row.Of.Name, len(row.Of.Uniques))
	}
}

// writing says whether a line writes, or is a for with a write in it.
func writing(line *tree.Node) bool {
	if line.Kind != tree.Phrase {
		return false
	}
	return slices.Contains([]string{"save", "saveOnce", "remove"}, line.Word) || line.Word == "for" && slices.ContainsFunc(line.Block, writing)
}

// writes says how many of these lines are writes of a procedure that belong together. A single one is none.
func (s *scope) writes(lines []*tree.Node) int {
	if s.inside == nil || s.planned || s.written {
		return 0
	}
	many := 0
	for many < len(lines) && writing(lines[many]) {
		many++
	}
	if many == 1 && lines[0].Word != "for" {
		return 0
	}
	return many
}

// together reads several writes, of which all happen or none.
func (s *scope) together(lines []*tree.Node) program.Step {
	inner := s.block()
	inner.planned = true
	steps := inner.steps(lines, false)
	s.written = true
	return program.Together{Steps: steps}
}

func (s *scope) promised(line *tree.Node, verb program.Verb, table *program.Table) {
	s.needs(table, verb, nil)
	for _, promise := range s.inside.Only {
		if promise.Verb == verb && promise.Table == table {
			return
		}
	}
	fail(line, "only: has no %s %s", verb, table.Name)
}

// open says whether a visitor could have this right. With secrets, one who sends a secret counts as well.
func (s *scope) open(table *program.Table, verb program.Verb, fields []string, secrets bool) bool {
	allowed := func(field string) bool {
		for _, right := range table.Rights {
			if right.Verb != verb || right.Fields != nil && field != "" && !contains(right.Fields, field) {
				continue
			}
			for _, who := range right.Who {
				if !slices.ContainsFunc(who, func(one program.Who) bool { return !s.visitors(one, table, secrets) }) {
					return true
				}
			}
		}
		return false
	}
	if len(fields) == 0 {
		return allowed("")
	}
	for _, field := range fields {
		if field != "id" && field != "madeAt" && !allowed(field) {
			return false
		}
	}
	return allowed("")
}

func contains(fields []string, field string) bool {
	for _, one := range fields {
		if one == field {
			return true
		}
	}
	return false
}

func (s *scope) expect(line *tree.Node) program.Step {
	if s.inside != nil {
		fail(line, "expect stands only in a test")
	}
	what := line.Parts[0]
	if what.Kind == tree.Symbol && what.Word == "asks" && what.Parts[0].Kind == tree.Name && what.Parts[0].Word == "someone" {
		return s.someone(line, what)
	}
	if len(line.Block) > 0 {
		fail(line.Block[0], "lines below an expect belong to someone asks alone")
	}
	s.settled(what)
	if s.trial != nil {
		s.trial.expecting = true
	}
	holds, name, nothing := s.holds(what)
	if s.trial != nil {
		s.trial.expecting = false
	}
	if name != "" && !nothing {
		s.ruleOut(name)
	}
	s.narrow(what, true)
	return program.Expect{Holds: holds, Line: line.Place.Line, At: lines(line)}
}

func (s *scope) someone(line, what *tree.Node) program.Step {
	if len(line.Block) == 0 {
		fail(line, "below this stands who asks and what they get, such as ana: Done")
	}
	procedure, given, after := s.asked(what.Parts[1])
	if s.trial != nil {
		if s.trial.every {
			fail(what, "someone asks is for a test with rows of its own")
		}
		// Who gets what stands below it, so nothing else has to be about the answer.
		s.trial.asks++
	}
	s.tabled = true
	made := program.Someone{Procedure: procedure, Given: given, After: after}
	for _, one := range line.Block {
		if one.Kind != tree.Label || len(one.Parts) != 1 {
			fail(one, "somebody and an answer have to stand here, such as ana: Done")
		}
		outcome, _ := s.value(one.Parts[0])
		is, ours := outcome.(program.FixedOutcome)
		if !ours {
			fail(one.Parts[0], "an answer such as Worked, Refused or NotFound has to stand here")
		}
		person := &tree.Node{Kind: tree.Name, Word: one.Word, Place: one.Place}
		made.Each = append(made.Each, program.Expected{Name: one.Word, Who: s.person(person), Is: is, Line: one.Place.Line})
	}
	return made
}
