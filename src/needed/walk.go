package needed

import (
	"reflect"
	"slices"
	"strconv"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// walk goes through a procedure once, and notes what each place in it asks for.
type walk struct {
	*uses
	procedure *program.Procedure
	rows      map[string]*row
	slots     map[program.Slot]string
	// gives says what is known once the row behind a name is there.
	gives map[program.Slot][]either
	// seen are the places it has been at, with the name of the row they give.
	seen  map[program.Spot]string
	made  int
	cases []Case
	idle  []Idle
}

func (w *walk) takes() {
	for _, one := range w.procedure.Takes {
		w.slots[one.Slot] = "$" + one.Name
	}
}

// fresh gives a name that nothing else has.
func (w *walk) fresh() string {
	w.made++
	return "#" + strconv.Itoa(w.made)
}

// steps goes through them in order. known is true wherever the first of them is reached.
func (w *walk) steps(steps []program.Step, known []either) []either {
	known = slices.Clone(known)
	for _, step := range steps {
		switch step := step.(type) {
		case program.Const:
			w.slots[step.Slot] = w.value(step.Is, known)
			w.gives[step.Slot] = w.behind(step.Is)
		case program.If:
			w.value(step.Holds, known)
			w.steps(step.Steps, append(slices.Clone(known), w.learns(step.Holds, true)...))
			// An if ends in a return, so what comes after it knows that it wasn't so.
			known = append(known, w.learns(step.Holds, false)...)
		case program.For:
			w.value(step.In, known)
			w.slots[step.Slot] = w.fresh()
			w.steps(step.Steps, known)
		case program.Return:
			if is, ours := step.Is.(program.FixedOutcome); ours && is.Is == "Refused" {
				w.refuses(step, is)
			}
			w.value(step.Is, known)
		case program.Save:
			w.saves(step, known)
			known = nil
		case program.Delete:
			w.asks(Question{At: step.At, Verb: program.Remove, Table: step.Table}, []string{""}, w.value(step.Row, known), known)
			known = nil
		case program.Together:
			for _, one := range step.Steps {
				w.steps([]program.Step{one}, known)
			}
			known = nil
		}
	}
	return known
}

func (w *walk) refuses(step program.Return, is program.FixedOutcome) {
	ending := Ending{w.procedure, step.At}
	says := w.procedure.Name + " gives Refused"
	if is.Says != "" {
		says += " " + strconv.Quote(is.Says)
	}
	w.cases = append(w.cases, Case{Says: says, Line: step.At.Line, Was: func(s *Seen) bool { return s.Ended[ending] }})
}

// value names what this comes to, and looks at each place in it.
func (w *walk) value(value program.Value, known []either) string {
	switch value := value.(type) {
	case nil:
		return ""
	case program.Named:
		if name, there := w.slots[value.Slot]; there {
			return name
		}
	case program.FieldOf:
		return w.of(w.value(value.Of, known), value.Name)
	case program.Pick:
		return w.value(value.Of, known)
	case program.New:
		made := &row{fields: w.fields(value.Fields, known)}
		for _, field := range value.Table.Fields {
			if _, there := made.fields[field.Name]; !there {
				made.fields[field.Name] = "Nothing"
			}
		}
		return w.keeps(made)
	case program.With:
		return w.keeps(&row{base: w.value(value.Of, known), fields: w.fields(value.Fields, known)})
	case program.Find:
		return w.finds(value, known)
	}
	if is := fixed(value); is != "" {
		return is
	}
	for _, one := range parts(reflect.ValueOf(value)) {
		w.value(one, known)
	}
	return w.fresh()
}

func (w *walk) keeps(made *row) string {
	name := w.fresh()
	w.rows[name] = made
	return name
}

func (w *walk) fields(pairs []program.Pair, known []either) map[string]string {
	made := map[string]string{}
	for _, pair := range pairs {
		is := w.value(pair.Is, known)
		if pair.In {
			is = w.fresh()
		}
		made[pair.Name] = is
	}
	return made
}

// parts gives the values that stand in this one.
func parts(of reflect.Value) []program.Value {
	var made []program.Value
	if of.Kind() == reflect.Interface {
		of = of.Elem()
	}
	if of.Kind() != reflect.Struct {
		return nil
	}
	for i := range of.NumField() {
		field := of.Field(i)
		if field.Kind() != reflect.Slice {
			if one, ours := field.Interface().(program.Value); ours {
				made = append(made, one)
			}
			continue
		}
		for at := range field.Len() {
			switch one := field.Index(at).Interface().(type) {
			case program.Value:
				made = append(made, one)
			case program.Pair:
				made = append(made, one.Is)
			}
		}
	}
	return made
}

// finds looks at a read, a list or a count. Of a read it gives the name of its row.
func (w *walk) finds(find program.Find, known []either) string {
	if name, there := w.seen[find.At]; there {
		return name
	}
	where := w.fields(find.Where, known)
	name := where["id"]
	if find.How != "read" || name == "" {
		name = w.keeps(&row{fields: where, held: find.How == "read" && where[find.Table.Secret()] != ""})
	}
	w.seen[find.At] = name
	var fields []string
	for _, pair := range find.Where {
		if pair.Name != find.Table.Secret() {
			fields = append(fields, pair.Name)
		}
	}
	for _, one := range find.Pick {
		fields = append(fields, one.Name)
	}
	known = append(slices.Clone(known), w.asks(Question{At: find.At, Verb: program.Read, Table: find.Table}, fields, name, known)...)
	w.opens(Question{At: find.At, Verb: program.Read, Table: find.Table}, find.Pick, name, known)
	return name
}

// opens looks at the rows that a pick opens.
func (w *walk) opens(from Question, picked []program.Picked, name string, known []either) {
	for _, one := range picked {
		if one.Open == nil {
			continue
		}
		into := from
		into.Table, into.Along = pointsTo(from.Table.Field(one.Name).Kind), Along(from.Along, one.Name)
		var fields []string
		for _, inside := range one.Open {
			fields = append(fields, inside.Name)
		}
		to := w.of(name, one.Name)
		w.opens(into, one.Open, to, append(slices.Clone(known), w.asks(into, fields, to, known)...))
	}
}

// Along gives the way to a row that is opened inside of another one.
func Along(from, field string) string {
	if from == "" {
		return field
	}
	return from + "." + field
}

func pointsTo(kind program.Type) *program.Table {
	if optional, ours := kind.(program.Optional); ours {
		kind = optional.Of
	}
	if points, ours := kind.(program.Points); ours {
		return points.To
	}
	return nil
}

// saves looks at a save: the row as a whole when it is new, and else each field that changes, and after that the rows it points to.
func (w *walk) saves(step program.Save, known []either) {
	name := w.value(step.Row, known)
	question := Question{At: step.At, Verb: step.Verb, Table: step.Table}
	var changed []string
	if step.Verb == program.Add {
		w.asks(question, []string{""}, name, known)
		w.settings(program.Add, step.Table, step.Table.Names(), name)
		changed = step.Table.Names()
	} else {
		before := w.of(name, "id")
		changed = w.changed(name)
		w.asks(question, changed, before, known)
		question.After = true
		for _, group := range w.groups(step.Table, program.Edit, changed) {
			if len(group.lines) > 0 && !w.stays(step.Table, known, group.lines, before, name) {
				w.no(question, group.fields)
			}
		}
		question.After = false
		w.settings(program.Edit, step.Table, changed, name)
	}
	for _, field := range changed {
		to := pointsTo(step.Table.Field(field).Kind)
		if to == nil || to.Name == "User" || w.of(name, field) == "Nothing" {
			continue
		}
		w.asks(Question{At: step.At, Along: field, Verb: program.Attach, Table: to}, []string{""}, w.of(name, field), known)
	}
}

// changed gives the fields that an edit names.
func (w *walk) changed(name string) []string {
	set := map[string]bool{}
	for one := w.rows[name]; one != nil && one.base != ""; one = w.rows[one.base] {
		for field := range one.fields {
			set[field] = true
		}
	}
	return sorted(set)
}

// settings notes which values behind to this row could have.
func (w *walk) settings(verb program.Verb, table *program.Table, fields []string, name string) {
	for at := range table.Rights {
		right := &table.Rights[at]
		if right.Verb != verb {
			continue
		}
		for i, to := range right.To {
			if !slices.Contains(fields, to.Name) {
				continue
			}
			is := w.of(name, to.Name)
			w.sets[Setting{right, i, false}] = true
			if is != fixed(to.Is) {
				w.sets[Setting{right, i, true}] = true
			}
		}
	}
}

// group is several fields to which the same lines are about.
type group struct {
	fields []string
	lines  []*program.Right
}

func (w *walk) groups(table *program.Table, verb program.Verb, fields []string) []group {
	var made []group
	for _, field := range fields {
		field = Plain(field)
		if field == "" && slices.ContainsFunc(fields, func(one string) bool { return Plain(one) != "" }) {
			// Who may read one of the others may read this as well.
			continue
		}
		var lines []*program.Right
		for at := range table.Rights {
			if Covers(&table.Rights[at], verb, field) {
				lines = append(lines, &table.Rights[at])
			}
		}
		at := slices.IndexFunc(made, func(one group) bool { return slices.Equal(one.lines, lines) })
		if at < 0 {
			made = append(made, group{lines: lines})
			at = len(made) - 1
		}
		if !slices.Contains(made[at].fields, field) {
			made[at].fields = append(made[at].fields, field)
		}
	}
	if made == nil {
		return w.groups(table, verb, []string{""})
	}
	return made
}

// asks notes what is asked about this row. It gives what is known once all of it has been allowed.
func (w *walk) asks(question Question, fields []string, name string, known []either) []either {
	var gives []either
	for _, group := range w.groups(question.Table, question.Verb, fields) {
		for _, line := range group.lines {
			w.rights[line] = true
		}
		ways := w.allows(question.Table, group.lines, name)
		gives = append(gives, ways)
		if len(ways) == 0 {
			w.idle = append(w.idle, Idle{Says: "nobody may ever " + asksFor(question, group.fields), Line: question.At.Line, Wrong: true})
			continue
		}
		if !follows(known, ways) {
			w.no(question, group.fields)
		}
	}
	return gives
}

// no wants a test in which somebody doesn't have this right.
func (w *walk) no(question Question, fields []string) {
	question.Procedure, question.Field = w.procedure, fields[0]
	w.cases = append(w.cases, Case{
		Says: w.procedure.Name + ": somebody may not " + asksFor(question, fields),
		Line: question.At.Line,
		Was:  func(s *Seen) bool { return s.No[question] },
		No:   &question,
	})
}

// asksFor writes a question, such as edit title of Note as it was.
func asksFor(question Question, fields []string) string {
	says := string(question.Verb) + " "
	if fields[0] != "" {
		says += strings.Join(fields, ", ") + " of "
	}
	says += question.Table.Name
	if question.Along != "" {
		says += " behind " + question.Along
	}
	if question.Verb == program.Edit && question.After {
		return says + " as it will be"
	}
	if question.Verb == program.Edit {
		return says + " as it was"
	}
	return says
}

// behind says what is known once this isn't Nothing.
func (w *walk) behind(value program.Value) []either {
	switch value := value.(type) {
	case program.Named:
		return w.gives[value.Slot]
	case program.Find:
		if value.How != "read" {
			return nil
		}
		var fields []string
		for _, pair := range value.Where {
			if pair.Name != value.Table.Secret() {
				fields = append(fields, pair.Name)
			}
		}
		for _, one := range value.Pick {
			fields = append(fields, one.Name)
		}
		var gives []either
		for _, group := range w.groups(value.Table, program.Read, fields) {
			gives = append(gives, w.allows(value.Table, group.lines, w.seen[value.At]))
		}
		return gives
	}
	return nil
}

// learns says what is known where a condition holds, or where it doesn't.
func (w *walk) learns(holds program.Value, yes bool) []either {
	switch holds := holds.(type) {
	case program.Not:
		return w.learns(holds.Of, !yes)
	case program.Both:
		if yes {
			return append(w.learns(holds.Left, true), w.learns(holds.Right, true)...)
		}
	case program.Either:
		if !yes {
			return append(w.learns(holds.Left, false), w.learns(holds.Right, false)...)
		}
	case program.Compare:
		if holds.Sign != "==" && holds.Sign != "!=" {
			return nil
		}
		same := (holds.Sign == "==") == yes
		if _, nothing := holds.Right.(program.FixedNothing); nothing {
			if same {
				return nil
			}
			return w.behind(holds.Left)
		}
		left, right := w.value(holds.Left, nil), w.value(holds.Right, nil)
		if right == "me" {
			left, right = right, left
		}
		if same && left == "me" {
			return []either{{{"me is " + right}}}
		}
	}
	return nil
}
