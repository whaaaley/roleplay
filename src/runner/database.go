package runner

import (
	"cmp"
	"fmt"
	"maps"
	"slices"

	"github.com/whaaaley/roleplay/src/program"
)

// refused and broken end a procedure from inside of a step.
var (
	refused = outcome{is: "Refused", says: "You may not do this."}
	broken  = outcome{is: "Failed"}
)

func (r *Runner) pairs(pairs []program.Pair) map[string]any {
	made := map[string]any{}
	for _, pair := range pairs {
		made[pair.Name] = plain(r.value(pair.Is))
	}
	return made
}

// plain turns a row into its id, which is how it stands in a field.
func plain(value any) any {
	if one, ours := value.(row); ours {
		return one.key
	}
	return value
}

func (r *Runner) fresh(value program.New) row {
	made := row{key: r.store.next(value.Table), madeAt: r.now, fields: r.pairs(value.Fields)}
	for _, field := range value.Table.Fields {
		if _, there := made.fields[field.Name]; !there {
			made.fields[field.Name] = nothing{}
		}
	}
	return made
}

func (r *Runner) with(value program.With) any {
	of := r.value(value.Of)
	if set, ours := of.(record); ours {
		made := record{names: set.names, fields: maps.Clone(set.fields)}
		maps.Copy(made.fields, r.pairs(value.Fields))
		return made
	}
	old := of.(row)
	made := row{key: old.key, fields: maps.Clone(old.fields), before: old.before, named: slices.Clone(old.named), pick: old.pick, madeAt: old.madeAt, bound: old.bound, opened: maps.Clone(old.opened)}
	set := r.pairs(value.Fields)
	maps.Copy(made.fields, set)
	// What was opened there belongs to the row it pointed to before.
	maps.DeleteFunc(made.opened, func(name string, _ any) bool { _, changed := set[name]; return changed })
	if _, saved := r.store.rows[old.key]; saved || old.before != nil {
		if made.before == nil {
			made.before = &old
		}
		for name := range set {
			if !slices.Contains(made.named, name) {
				made.named = append(made.named, name)
			}
		}
	}
	return made
}

const mostRows = 100_000

func (r *Runner) save(step program.Save) {
	one := r.value(step.Row).(row)
	verb := program.Add
	if one.before != nil {
		verb = program.Edit
	}
	if !step.Free {
		r.plans(write{verb, one, step.Once, step.At})
		return
	}
	now, there := r.store.rows[one.key]
	if one.before == nil && there {
		stop("%s is saved already", shown(one.key))
	}
	if one.before != nil && !there {
		stop("%s isn't there any more", shown(one.key))
	}
	if one.before != nil && !maps.Equal(now.fields, one.before.fields) {
		stop("%s has changed since it was read, so it has to be read again before it is saved", shown(one.key))
	}
	r.spend(100)
	stored := one.bare()
	if why := cmp.Or(r.store.points(stored), r.store.doubled(stored, r.spend)); why != "" {
		stop("%s", why)
	}
	if why := breaks(stored); why != "" {
		stop("%s isn't true for %s, and its table says always", why, shown(one.key))
	}
	r.fits(r.store, stored)
	r.store.put(stored)
}

func (r *Runner) delete(step program.Delete) {
	one := r.value(step.Row).(row)
	if !step.Free {
		r.plans(write{verb: program.Remove, row: one, at: step.At})
		return
	}
	if _, there := r.store.rows[one.key]; !there {
		stop("%s isn't there any more", shown(one.key))
	}
	// A field takes 100 bytes at least, so this counts each of them.
	r.spend(r.store.size/50 + 100)
	after := r.clone(r.store)
	if why := after.remove(one.key); why != "" {
		stop("%s", why)
	}
	r.store = after
}

// ask runs a procedure for somebody.
func (r *Runner) ask(who any, procedure *program.Procedure, given []any, after any) any {
	r.number++
	r.last = request{r.number, who, procedure, given, after, sent(given, after)}
	defer func() {
		// Only a test can send it again.
		if !r.watching {
			r.last = request{}
		}
	}()
	return r.run(r.last)
}

// sent says how much a request takes, as long as these have no name yet.
func sent(given []any, after any) int {
	takes := size(after) + 100
	for _, one := range given {
		takes += size(one) + 50
	}
	return takes
}

// run starts a request, and starts it again when what it read has changed before its write.
func (r *Runner) run(one request) any {
	for range tries {
		gave := r.attempt(one)
		if _, again := gave.(anew); !again {
			return gave
		}
	}
	return outcome{broken.is, one.procedure.Fails}
}

// attempt runs it once. Its writes stay only when it comes to its end.
func (r *Runner) attempt(one request) (gave any) {
	by, procedure := r.asker(one), one.procedure
	if by.me == nil && procedure.NeedsUser {
		return outcome{is: "SignedOut"}
	}
	if procedure.Who != nil && !by.passes(procedure.Who) {
		if by.me == nil {
			return outcome{is: "SignedOut"}
		}
		return refused
	}
	if one.who != nil {
		if _, there := r.store.rows[one.who.(key)]; !there {
			stop("%s isn't saved, so nobody can ask as them", shown(one.who))
		}
	}
	r.spend(len(r.store.rows) + 100)
	kept := r.kept
	r.keeps(r.store.copies())
	r.began = r.store.copy()
	defer func() {
		caught := recover()
		// Rows that went would stay in memory as long as this knows them.
		began := r.began
		r.kept, r.began = kept, nil
		r.by, r.asked, r.back, r.after, r.reads, r.plan, r.planning = asker{}, nil, nil, nil, nil, nil, false
		if caught == nil {
			return
		}
		r.store = began
		if _, again := caught.(anew); again {
			gave = caught
			return
		}
		ended, ours := caught.(outcome)
		if !ours {
			panic(caught)
		}
		if ended == broken {
			ended.says = procedure.Fails
		}
		gave = ended
	}()
	r.by, r.asked, r.after = by, procedure, one.after
	if r.often() {
		return tooOften
	}
	unnamed := sent(one.given, one.after)
	for i, parameter := range procedure.Takes {
		// From here on it counts with this name.
		unnamed -= size(one.given[i]) + 50
		r.last.takes = unnamed
		r.name(parameter.Slot, one.given[i])
	}
	r.steps(procedure.Steps)
	return r.back
}

func (r *Runner) test(test program.Test) {
	outside, fails, now, kept := r.store, r.fails, r.now, r.kept
	r.keeps(outside.copies() + outside.records())
	r.kept += outside.size
	defer func() { r.store, r.fails, r.now, r.last, r.kept = outside, fails, now, request{}, kept }()
	r.store, r.fails, r.now, r.tested = empty(), map[failing]bool{}, clock, map[int]bool{}
	r.watching, r.watch, r.asks, r.unseen = true, nil, 0, nil
	defer func() { r.watching, r.watch, r.replay = false, nil, nil }()
	if test.Given != nil {
		r.everyCase(test)
		return
	}
	if err := r.trying(func() { r.watches(test.Steps) }); err != nil {
		if failed, ours := err.(Failed); ours {
			panic(Failed{Says: fmt.Sprintf("failed: %s\n  %s", test.Title, failed.Says), limit: failed.limit})
		}
		panic(err)
	}
	for _, at := range test.Needs {
		if !r.tested[at] {
			about := "what a function gives"
			if at > 0 {
				about = fmt.Sprintf("the answer to request %d", at)
			}
			stop("failed: %s\n  no expect was decided by comparing %s with something else", test.Title, about)
		}
	}
	r.print("passed: " + test.Title)
	for _, line := range r.unseen {
		r.print(line)
	}
}

func (r *Runner) someone(step program.Someone) {
	before := r.pending
	given := r.each(step.Given)
	var after any
	if step.After != nil {
		after = r.value(step.After)
	}
	start, kept, shared := r.store, r.kept, r.pending
	defer func() { r.store, r.kept, r.pending = start, kept, before }()
	for _, one := range step.Each {
		r.kept, r.pending = kept, shared
		r.store = r.clone(start)
		// The request counts them while it runs, and between two of them this step does.
		r.pending = before
		gave := r.ask(r.person(one.Who), step.Procedure, given, after)
		r.pending = shared
		r.keeps(start.beside(r.store))
		if !same(gave, outcome{one.Is.Is, one.Is.Says}) {
			stop("line %d: %s got %s", one.Line, one.Name, r.shown(gave))
		}
		if !same(gave, outcome{is: "Worked"}) {
			if !r.store.same(start) {
				stop("line %d: %s got %s, and still something was changed", one.Line, one.Name, shown(gave))
			}
			continue
		}
		if err := r.try(step.Then); err != nil {
			if failed, ours := err.(Failed); ours {
				panic(Failed{Says: fmt.Sprintf("after %s asked, %s", one.Name, failed.Says), limit: failed.limit})
			}
			panic(err)
		}
		r.noticed(watch{what: one.Name, before: start, after: r.store, lines: step.Then})
	}
}

func (r *Runner) person(who program.Value) any {
	if who == nil {
		return nil
	}
	return plain(r.value(who))
}

func (r *Runner) each(values []program.Value) []any {
	var made []any
	for _, value := range values {
		made = append(made, plain(r.value(value)))
	}
	return made
}

func (r *Runner) expect(step program.Expect) {
	compared, ours := step.Holds.(program.Compare)
	if !ours {
		is, tests := r.weigh(step.Holds)
		r.tests(tests)
		if !is {
			stop("line %d isn't true", step.Line)
		}
		return
	}
	// Each side is worked out once, since it can be a request that changes something.
	left, right, tests := r.both(compared)
	r.tests(tests)
	if r.compare(compared.Sign, left, right) {
		return
	}
	if compared.Sign == "==" {
		stop("line %d isn't true: it is %s, and not %s", step.Line, r.shown(left), r.shown(right))
	}
	stop("line %d isn't true: it is %s", step.Line, r.shown(left))
}

// same compares two values. A row and its id are the same when an id stands on the other side.
func same(a, b any) bool {
	if worked(a) || worked(b) {
		return works(a) && works(b)
	}
	switch a := a.(type) {
	case row:
		if other, ours := b.(row); ours {
			return a.key == other.key && maps.Equal(a.fields, other.fields)
		}
		return b == a.key
	case record:
		other, ours := b.(record)
		return ours && maps.EqualFunc(a.fields, other.fields, same)
	case list:
		if other, ours := b.(rows); ours {
			return len(a.items) == 0 && len(other) == 0
		}
		other, ours := b.(list)
		return ours && slices.EqualFunc(a.items, other.items, same)
	case rows:
		if other, ours := b.(list); ours {
			return len(a) == 0 && len(other.items) == 0
		}
		other, ours := b.(rows)
		return ours && slices.EqualFunc(a, other, func(a, b row) bool { return same(a, b) })
	case already:
		other, ours := b.(already)
		return ours && (a.any || other.any || slices.Equal(a.added, other.added))
	case outcome:
		other, ours := b.(outcome)
		return ours && a.is == other.is && (a.says == "" || other.says == "" || a.says == other.says)
	case key:
		if other, ours := b.(row); ours {
			return a == other.key
		}
	}
	return a == b
}

// works says whether this is an answer of a request that went well.
func works(value any) bool {
	if _, before := value.(already); before {
		return false
	}
	is, ours := value.(outcome)
	return !ours || is.is == "Done" || is.is == "Worked"
}

func worked(value any) bool {
	is, ours := value.(outcome)
	return ours && is.is == "Worked"
}

// pick gives these fields of a row or a set, and of what was opened in it.
func pick(one any, picked []program.Picked) record {
	made := record{names: make([]string, len(picked)), fields: map[string]any{}}
	for at, each := range picked {
		is := field(one, each.Name)
		if inside, ours := is.(record); ours && each.Open != nil {
			is = pick(inside, each.Open)
		}
		made.names[at], made.fields[each.Name] = each.Name, is
	}
	return made
}

// tests notes which requests, or function, have been held against something.
func (r *Runner) tests(all []int) {
	for _, at := range all {
		r.tested[at] = true
	}
}

// ordered gives a value that < and its kind can compare.
func ordered(value any) int64 {
	if at, ours := value.(moment); ours {
		return int64(at)
	}
	return value.(int64)
}
