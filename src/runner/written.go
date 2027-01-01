package runner

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// writer writes a case down as a test with rows of its own.
type writer struct {
	run *Runner
	*program.Test
	example
	lines []line
	// called has the name of each row that stands there already. under are those that wait for a row they point to.
	called map[key]string
	under  map[key]bool
	now    moment
	// late are rows with the fields of theirs that point to one further down.
	late []late
}

type late struct {
	at    key
	names []string
}

// Show writes the case. source are the lines of the file, or of the entry, that the test stands in.
func (c *Case) Show(source []string) []string {
	var made []string
	for _, one := range c.lines {
		if one.from.From == 0 {
			if one.below > 0 {
				above := source[one.below-1]
				one.text = above[:len(above)-len(strings.TrimLeft(above, " "))] + one.text
			}
			made = append(made, one.text)
			continue
		}
		for at := one.from.From; at <= one.from.To && at <= len(source); at++ {
			text := strings.TrimRight(source[at-1], " \r")
			if one.last && at == one.from.From {
				text = strings.Replace(text, "if", "expect", 1)
			}
			made = append(made, text)
		}
	}
	return made
}

// written puts a case and the lines that the test came to into a test of its own.
func (r *Runner) written(test program.Test, one example) *Case {
	w := &writer{run: r, Test: &test, example: one, now: r.now, called: map[key]string{}, under: map[key]bool{}}
	w.add(`test "%s"`, test.Title)
	trail := r.hunt.trail
	// The time comes first, since the rows are made at it.
	for len(trail) > 0 && timed(trail[0]) {
		w.lines, trail = append(w.lines, line{from: trail[0].(program.Several).At}), trail[1:]
	}
	for _, at := range sorted(one.store) {
		w.row(at)
	}
	for _, one := range w.late {
		fields := make([]string, len(one.names))
		for i, name := range one.names {
			fields[i] = name + ": " + w.says(w.find(one.at).fields[name])
		}
		// The name has to stand for the row as it is in the end.
		before := w.called[one.at]
		w.called[one.at] = ""
		name := w.name(one.at, false)
		w.called[one.at] = name
		w.add("  const %s = %s with { %s }", name, before, strings.Join(fields, ", "))
		w.add("  save %s", name)
	}
	for i, given := range test.Given {
		name := w.typed(one.given[i], given.Kind)
		if name != given.Name {
			w.add("  const %s = %s", given.Name, name)
		}
	}
	w.add("")
	about := tested(trail)
	for i, step := range trail {
		_, ours := step.(program.If)
		w.lines = append(w.lines, line{from: stands(step), last: ours && i == len(trail)-1})
		if step, ours := step.(program.Const); ours {
			if number := asked(step.Is); number > 0 && !slices.Contains(about, number) {
				w.add("expect %s == %s", step.Name, answered(r.values[step.Slot]))
				w.lines[len(w.lines)-1].below = step.At.From
			}
		}
	}
	return &Case{w.lines}
}

func (w *writer) add(text string, with ...any) {
	w.lines = append(w.lines, line{text: fmt.Sprintf(text, with...)})
}

// timed says whether a line sets only the time.
func timed(step program.Step) bool {
	several, ours := step.(program.Several)
	return ours && !slices.ContainsFunc(several.Steps, func(one program.Step) bool { _, clock := one.(program.Clock); return !clock })
}

// typed writes a value of this type. Of an empty list nothing else would say what could be in it, so it is made from a longer one.
func (w *writer) typed(is any, kind program.Type) string {
	if optional, ours := kind.(program.Optional); ours && is != any(nothing{}) {
		kind = optional.Of
	}
	switch kind := kind.(type) {
	case program.List:
		items := is.(list).items
		if len(items) == 0 {
			return "[" + w.typed(w.sample(kind.Of), kind.Of) + "] limit 0"
		}
		w.run.takes(int64(len(items)), 50)
		parts := make([]string, len(items))
		for i, one := range items {
			parts[i] = w.typed(one, kind.Of)
		}
		return "[" + strings.Join(parts, ", ") + "]"
	case program.Set:
		of := is.(record)
		parts := make([]string, len(kind.Names))
		for i, name := range kind.Names {
			parts[i] = name + ": " + w.typed(of.fields[name], kind.Kinds[i])
		}
		return "{ " + strings.Join(parts, ", ") + " }"
	}
	return w.says(is)
}

// sample gives some value of this type.
func (w *writer) sample(kind program.Type) any {
	switch kind := kind.(type) {
	case program.Number:
		return kind.Low
	case program.Text:
		return strings.Repeat("a", int(kind.Low))
	case program.Boolean:
		return false
	case program.Time:
		return w.now
	case program.Choice:
		return choice{kind.Of, kind.Of.Values[0]}
	case program.Points:
		for _, at := range sorted(w.store) {
			if at.of == kind.To {
				return at
			}
		}
	case program.List:
		// Each item takes room as in a case, and where that isn't there, the case couldn't be tried either.
		w.run.takes(kind.Low, 100)
		items := make([]any, kind.Low)
		for i := range items {
			items[i] = w.sample(kind.Of)
		}
		return w.run.listed(items)
	case program.Set:
		made := record{names: kind.Names, fields: map[string]any{}}
		for i, name := range kind.Names {
			made.fields[name] = w.sample(kind.Kinds[i])
		}
		return made
	}
	return nothing{}
}

// stands says where a line of a test stands.
func stands(step program.Step) program.Lines {
	switch step := step.(type) {
	case program.Const:
		return step.At
	case program.Expect:
		return step.At
	case program.Several:
		return step.At
	case program.If:
		return step.At
	}
	return program.Lines{}
}

// asked gives the number of a request, or 0 when this is none.
func asked(value program.Value) int {
	switch value := value.(type) {
	case program.Ask:
		return value.Number
	case program.Again:
		return value.Number
	}
	return 0
}

// answered writes what somebody got. An answer with fields can have ids in it that no test can name.
func answered(value any) string {
	switch value := value.(type) {
	case outcome:
		if value.is != "Failed" {
			return shown(value)
		}
	case already:
		return "AlreadyDone"
	}
	return "Worked"
}

func (w *writer) find(at key) row {
	if one, there := w.store.rows[at]; there {
		return one
	}
	return w.gone[at]
}

// row writes one down, below those that it points to.
func (w *writer) row(at key) {
	if w.called[at] != "" || w.under[at] {
		return
	}
	w.under[at] = true
	one := w.find(at)
	var fields []string
	waits := late{at: at}
	for _, field := range at.of.Fields {
		is := one.fields[field.Name]
		if to, points := is.(key); points {
			w.row(to)
			if w.called[to] == "" {
				waits.names = append(waits.names, field.Name)
				continue
			}
		}
		if _, drawn := is.(secret); drawn || (is == nothing{}) {
			continue
		}
		fields = append(fields, field.Name+": "+w.says(is))
	}
	name := w.name(at, len(waits.names) > 0)
	w.add("  const %s = new %s { %s }", name, w.names(at.of, at.of.Name), strings.Join(fields, ", "))
	w.called[at] = name
	if len(waits.names) > 0 {
		w.late = append(w.late, waits)
	}
	if _, stored := w.store.rows[at]; stored {
		w.add("  save %s", name)
	}
}

// name gives a row the name of the first given that stands for it, or one that nothing else in the test has. One that isn't done yet never gets the first.
func (w *writer) name(at key, waits bool) string {
	for i, given := range w.Given {
		if waits {
			break
		}
		if is, ours := w.given[i].(row); ours && is.key == at {
			return given.Name
		}
	}
	for n := 1; ; n++ {
		name := fmt.Sprintf("%s%s%d", strings.ToLower(at.of.Name[:1]), at.of.Name[1:], n)
		if !w.Names[name] && !slices.Contains(slices.Collect(maps.Values(w.called)), name) {
			return name
		}
	}
}

// names gives what this file calls a table or an enum.
func (w *writer) names(one any, otherwise string) string {
	if word := w.Called[one]; word != "" {
		return word
	}
	return otherwise
}

// says writes a value as it stands in a program.
func (w *writer) says(is any) string {
	switch is := is.(type) {
	case row:
		return w.called[is.key]
	case key:
		w.row(is)
		return w.called[is] + ".id"
	case secret:
		for _, rows := range []map[key]row{w.store.rows, w.gone} {
			for at, one := range rows {
				if name := at.of.Secret(); name != "" && one.fields[name] == is {
					w.row(at)
					return w.called[at] + "." + name
				}
			}
		}
	case choice:
		return w.names(is.of, is.of.Name) + "." + is.is
	case list:
		parts := make([]string, len(is.items))
		for i, one := range is.items {
			parts[i] = w.says(one)
		}
		return "[" + strings.Join(parts, ", ") + "]"
	case record:
		parts := make([]string, len(is.names))
		for i, name := range is.names {
			parts[i] = name + ": " + w.says(is.fields[name])
		}
		return "{ " + strings.Join(parts, ", ") + " }"
	case moment:
		if is == w.now {
			return "now"
		}
	}
	return inside(is)
}
