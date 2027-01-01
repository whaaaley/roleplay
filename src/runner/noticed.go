package runner

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// watch is a request of a test with the lines below it, up to the next one.
type watch struct {
	// what names the request in a message.
	what          string
	before, after *store
	// answers are what the requests in the first of these lines gave. The last one is about this request.
	answers []any
	lines   []program.Step
	// takes is how many bytes all of this holds on to.
	takes int
}

// replay hands out answers that were given before, while lines are looked at once more.
type replay struct {
	answers []any
	next    int
	// renamed are the names that got another value. The one before stays until the lines are over.
	renamed map[program.Slot]bool
}

// watched runs a request of a test and keeps what the rows were before and after it.
func (r *Runner) watched(ask func() any) any {
	if r.replay != nil {
		if r.replay.next == len(r.replay.answers) {
			stop("there is no answer for this")
		}
		r.replay.next++
		return r.replay.answers[r.replay.next-1]
	}
	if !r.watching || r.hunt != nil {
		return ask()
	}
	r.unwatch()
	r.asks++
	before := r.store
	gave := ask()
	r.heard = append(r.heard, gave)
	takes := before.beside(r.store)
	for _, answer := range r.heard {
		takes += size(answer)
	}
	r.keeps(takes)
	r.watch = &watch{takes: takes, what: fmt.Sprintf("request %d", r.asks), before: before, after: r.store, answers: slices.Clone(r.heard)}
	return gave
}

// unwatch looks whether all that the last request changed was noticed.
func (r *Runner) unwatch() {
	if r.watch != nil {
		r.noticed(*r.watch)
		r.kept -= r.watch.takes
	}
	r.watch = nil
}

// watches does the lines of a test, and hands each to the request above it.
func (r *Runner) watches(steps []program.Step) {
	for _, step := range steps {
		r.heard = nil
		r.steps([]program.Step{step})
		if r.watch != nil {
			r.watch.lines = append(r.watch.lines, step)
		}
	}
	r.unwatch()
}

// noticed stops the test when a request changed something and no expect would fail without that. Each change is taken back or made another one, and then the lines run once more.
func (r *Runner) noticed(w watch) {
	outside := r.pending
	defer func() { r.pending = outside }()
	// The lists of ids below.
	r.copies((len(w.before.rows) + len(w.after.rows)) * 24)
	before := r.pending
	for _, at := range sorted(w.before) {
		if _, there := w.after.rows[at]; !there {
			r.pending = before
			back := r.clone(w.after)
			back.put(w.before.rows[at])
			if r.passes(w, back, nil) {
				stop("%s removes %s, and no expect notices that", w.what, shown(at))
			}
		}
	}
	for _, at := range sorted(w.after) {
		r.pending = before
		now := w.after.rows[at]
		old, there := w.before.rows[at]
		if !there {
			r.added(w, now)
			continue
		}
		for _, field := range at.of.Fields {
			if now.fields[field.Name] == old.fields[field.Name] {
				continue
			}
			if r.unnoticed(w, now, old, field) {
				stop("%s changes %s of %s, and no expect notices that", w.what, field.Name, shown(at))
			}
		}
	}
}

// unnoticed says whether all lines still hold when this field kept its old value, or got a wrong one.
func (r *Runner) unnoticed(w watch, now, old row, field program.Field) bool {
	before := r.pending
	defer func() { r.pending = before }()
	return r.mistaken(w, now, field.Name, old.fields[field.Name]) || r.mistaken(w, now, field.Name, r.other(w, now, old, field))
}

// mistaken says whether all lines still hold with this value in the field, also when the answer has the same mistake in it.
func (r *Runner) mistaken(w watch, now row, name string, wrong any) bool {
	start := r.pending
	defer func() { r.pending = start }()
	is, changed := now.fields[name], r.altered(w, now, name, wrong)
	if r.passes(w, changed, nil) {
		return true
	}
	if len(w.answers) == 0 {
		return false
	}
	before := r.pending
	defer func() { r.pending = before }()
	// Nobody knows which values of the answer come from this field, so each equal one could.
	answer := w.answers[len(w.answers)-1]
	takes := size(answer)
	swap := func(at func(int) bool) (any, int) {
		r.pending = before
		r.copies(takes + 100)
		return swapped(answer, is, wrong, at)
	}
	all, count := swap(func(int) bool { return true })
	if count == 0 {
		return false
	}
	if r.passes(w, changed, &all) {
		return true
	}
	// A line that fails for one of them, with the row and without it, compares it with something known. The others can be as wrong as the row.
	known := map[int]bool{}
	for at := range count {
		one, _ := swap(func(n int) bool { return n == at })
		with := r.failing(w, changed, &one)
		for line := range r.failing(w, w.after, &one) {
			known[at] = known[at] || with[line]
		}
	}
	rest, _ := swap(func(n int) bool { return !known[n] })
	return r.passes(w, changed, &rest)
}

// added looks at a new row. Its fields can stay unnoticed, but then they are named.
func (r *Runner) added(w watch, now row) {
	without := r.clone(w.after)
	without.drop(now)
	if r.passes(w, without, nil) {
		stop("%s adds %s, and no expect notices that", w.what, shown(now.key))
	}
	var unseen []string
	before := r.pending
	for _, field := range now.of.Fields {
		r.pending = before
		if _, drawn := now.fields[field.Name].(secret); drawn {
			// A test can't know it.
			continue
		}
		other := r.other(w, now, row{}, field)
		if other != now.fields[field.Name] && r.passes(w, r.altered(w, now, field.Name, other), nil) {
			unseen = append(unseen, field.Name)
		}
	}
	if unseen != nil {
		r.unseen = append(r.unseen, fmt.Sprintf("  %s adds %s, and no expect looks at %s", w.what, shown(now.key), strings.Join(unseen, ", ")))
	}
}

// passes says whether all lines still hold with these rows, and with this answer in place of the one that was given.
func (r *Runner) passes(w watch, rows *store, answer *any) bool {
	return len(r.failing(w, rows, answer)) == 0
}

// nameSpot is about how many bytes a name or a field takes in one more copy of a map.
const nameSpot = 60

// failing gives the lines that don't hold then, by their place.
func (r *Runner) failing(w watch, rows *store, answer *any) map[int]bool {
	r.spend(rows.size/50 + 100)
	// What the request left behind stays as well, whatever these rows leave out.
	before, bytes := r.pending, w.after.apart(rows)+(len(r.values)+len(r.sizes)+len(r.tested)+len(w.answers))*nameSpot
	r.room(bytes)
	r.pending += bytes
	values, sizes, held, tested, store := maps.Clone(r.values), maps.Clone(r.sizes), r.held, maps.Clone(r.tested), r.store
	defer func() {
		r.values, r.sizes, r.held, r.tested, r.store, r.replay = values, sizes, held, tested, store, nil
		r.pending = before
	}()
	answers := slices.Clone(w.answers)
	if answer != nil {
		answers[len(answers)-1] = *answer
	}
	r.store, r.replay = rows, &replay{answers: answers, renamed: map[program.Slot]bool{}}
	failing := map[int]bool{}
	for i, line := range w.lines {
		if !r.holds(line, len(failing) > 0) {
			failing[i] = true
		}
	}
	return failing
}

// holds runs one line once more. Below one that failed, a line can trip over what that one had ruled out, such as a field of Nothing, and then it doesn't hold either.
func (r *Runner) holds(line program.Step, below bool) (is bool) {
	defer func() {
		caught := recover()
		if caught == nil {
			return
		}
		// A line that ran out of work or memory says nothing about the change.
		if failed, ours := caught.(Failed); failed.limit || !ours && !below || r.ctx.Err() != nil {
			panic(caught)
		}
		is = false
	}()
	r.steps([]program.Step{line})
	return true
}

// altered gives the rows as they are after the request, but for one field.
func (r *Runner) altered(w watch, one row, name string, is any) *store {
	changed := r.clone(w.after)
	r.copies(len(one.fields)*nameSpot + size(is))
	one.fields = maps.Clone(one.fields)
	one.fields[name] = is
	changed.put(one)
	return changed
}

// other gives a value that fits this field and is neither the one it has nor the one it had. When there is none, it is the one it had.
func (r *Runner) other(w watch, now, old row, field program.Field) any {
	is, was := now.fields[field.Name], old.fields[field.Name]
	kind := field.Kind
	if optional, ours := kind.(program.Optional); ours {
		kind = optional.Of
	}
	fits := func(one any) bool { return one != is && one != was }
	if text, ours := is.(string); ours {
		if one := r.turned(text, kind.(program.Text), fits); one != nil {
			return one
		}
	}
	for _, one := range w.others(is, kind, fits) {
		if fits(one) {
			return one
		}
	}
	if was != nil {
		return was
	}
	return r.filled(w, kind)
}

// turned gives a text as long as this one with other letters, so that only a look at the letters notices it. There is only one at a time, and none before it has room.
func (r *Runner) turned(is string, kind program.Text, fits func(any) bool) any {
	before := r.pending
	r.copies(len(is) + 2)
	for by := range rune(3) {
		one := strings.Map(func(letter rune) rune { return 'a' + (letter+by+1)%26 }, is)
		if is == "" && int64(by) < kind.High {
			one = strings.Repeat("a", int(by)+1)
		}
		if fits(one) {
			return one
		}
	}
	r.pending = before
	return nil
}

// others gives a few values that could stand in the place of this one.
func (w watch) others(is any, kind program.Type, fits func(any) bool) []any {
	switch is := is.(type) {
	case bool:
		return []any{!is}
	case int64:
		limits := kind.(program.Number)
		var all []any
		for _, one := range []int64{is + 1, is + 2, is - 1, is - 2} {
			if one >= limits.Low && one <= limits.High {
				all = append(all, one)
			}
		}
		return all
	case moment:
		return []any{is + 1, is + 2}
	case secret:
		return []any{is + 1_000_000}
	case choice:
		all := make([]any, len(is.of.Values))
		for i, name := range is.of.Values {
			all[i] = choice{is.of, name}
		}
		return all
	case key:
		return []any{w.oldest(is.of, fits), nothing{}}
	}
	return nil
}

// oldest gives the first row of a table that fits, or Nothing.
func (w watch) oldest(table *program.Table, fits func(any) bool) any {
	var found any = nothing{}
	for at := range w.after.rows {
		if first, ours := found.(key); at.of == table && fits(at) && (!ours || at.n < first.n) {
			found = at
		}
	}
	return found
}

// filled gives a value for an optional field that is Nothing.
func (r *Runner) filled(w watch, kind program.Type) any {
	switch kind := kind.(type) {
	case program.Number:
		return kind.Low
	case program.Text:
		long := int(max(kind.Low, 1))
		r.copies(long)
		return strings.Repeat("a", long)
	case program.Boolean:
		return true
	case program.Time:
		return clock
	case program.Choice:
		return choice{kind.Of, kind.Of.Values[0]}
	case program.Points:
		return w.oldest(kind.To, func(any) bool { return true })
	}
	return nothing{}
}

// swapped puts one value in the place of another in an answer, at each place that at says yes to, and counts these places.
func swapped(in, old, other any, at func(int) bool) (any, int) {
	count := 0
	var swap func(in any) any
	swap = func(in any) any {
		switch in := in.(type) {
		case record:
			made := record{names: in.names, fields: maps.Clone(in.fields)}
			for _, name := range in.names {
				made.fields[name] = swap(in.fields[name])
			}
			return made
		case rows:
			made := slices.Clone(in)
			for i, one := range in {
				made[i].fields = maps.Clone(one.fields)
				for _, picked := range one.pick {
					if is, there := one.fields[picked.Name]; there {
						made[i].fields[picked.Name] = swap(is)
					}
				}
				made[i].opened = maps.Clone(one.opened)
				for _, name := range slices.Sorted(maps.Keys(one.opened)) {
					made[i].opened[name] = swap(one.opened[name])
				}
			}
			return made
		case list:
			made := in
			made.items = slices.Clone(in.items)
			for i, is := range in.items {
				made.items[i] = swap(is)
			}
			return made
		case already, outcome, row:
			return in
		}
		if in != old {
			return in
		}
		count++
		if at(count - 1) {
			return other
		}
		return in
	}
	return swap(in), count
}

// sorted gives the ids of all rows, each table by its name.
func sorted(s *store) []key {
	return slices.SortedFunc(maps.Keys(s.rows), func(a, b key) int {
		return cmp.Or(cmp.Compare(a.of.Name, b.of.Name), cmp.Compare(a.n, b.n))
	})
}
