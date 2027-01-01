package runner

import (
	"maps"
	"slices"

	"github.com/whaaaley/roleplay/src/program"
)

type (
	// write is one thing that a request wants to change.
	write struct {
		verb program.Verb
		row  row
		once bool
		at   program.Spot
	}
	// seen is a read with what it gave, which still has to be so when the write goes through.
	seen struct {
		find  program.Find
		where []condition
		gave  any
	}
	// request is what somebody asked for. The number stays the same when it comes again.
	request struct {
		number    int
		who       any
		procedure *program.Procedure
		given     []any
		after     any
		// takes is how many bytes it holds on to, as long as again can send it once more.
		takes int
	}
	// done is a request whose write went through, with the rows it added.
	done struct {
		number int
		added  []key
	}
	// counted is one that atMost counts.
	counted struct {
		who       any
		procedure *program.Procedure
		at        moment
	}
	// anew ends a run whose write can't go through, since something changed after it was read.
	anew struct{}
)

var tooOften = outcome{is: "Refused", says: "Too often. Try again later."}

// countedSize is about how many bytes one of them takes.
const countedSize = 100

// tries is how often a request starts, before it fails.
const tries = 3

// plans puts a write into the plan. Outside of a together it is all of it.
func (r *Runner) plans(one write) {
	r.spend(100)
	r.keeps(size(one.row) + 100)
	r.plan = append(r.plan, one)
	if !r.planning {
		r.commit()
	}
}

// keeps counts what stays until the request is over.
func (r *Runner) keeps(bytes int) {
	r.room(bytes)
	r.kept += bytes
}

// takes counts so many parts of this size before they are made, and that can be more than any memory holds.
func (r *Runner) takes(many, each int64) {
	r.keeps(int(min(many, int64(r.Room)/each+1) * each))
}

func (r *Runner) together(steps []program.Step) {
	r.planning = true
	r.steps(steps)
	r.planning = false
	r.commit()
}

// commit writes all of the plan or nothing, and only when all that was read is still so.
func (r *Runner) commit() {
	if r.between != nil {
		r.between()
		r.began = r.store.copy()
	}
	for _, one := range r.reads {
		if !r.alike(one, r.look(one.find, one.where)) {
			panic(anew{})
		}
	}
	if r.often() {
		panic(anew{})
	}
	named := map[key]bool{}
	for i, one := range r.plan {
		r.plan[i].row = r.store.onto(one)
		if named[one.row.key] {
			panic(broken)
		}
		named[one.row.key] = true
	}
	r.promises()
	r.rights()
	r.store = r.carry()
	// The rows as they were stay until the request is over, also those that are gone.
	r.keeps(r.began.beside(r.store))
}

// rights asks all that the plan needs. A dot finds the rows that the plan makes, and else what is stored.
func (r *Runner) rights() {
	asked := r.clone(r.store)
	asked.roles = r.store
	for _, one := range r.plan {
		if one.verb == program.Add {
			asked.put(one.row.bare())
		}
	}
	for _, one := range r.plan {
		r.writing(asked, one)
	}
	for _, one := range r.plan {
		if one.verb == program.Remove && !asked.allowed(program.Remove, one.row, "", r.by) || one.verb != program.Remove && !asked.mayWrite(one.row, r.by) {
			panic(refused)
		}
	}
}

// carry gives the store as it is after the plan.
func (r *Runner) carry() *store {
	r.spend(r.store.size/50 + 100)
	after, added := r.clone(r.store), []key{}
	var saved []row
	var gone []key
	for _, one := range r.plan {
		if one.verb == program.Remove {
			gone = append(gone, one.row.key)
			continue
		}
		stored := one.row.bare()
		if after.doubled(stored, r.spend) != "" {
			if one.once {
				continue
			}
			panic(broken)
		}
		r.fits(after, stored)
		after.put(stored)
		saved = append(saved, stored)
		if one.verb == program.Add {
			added = append(added, one.row.key)
		}
	}
	for _, one := range saved {
		if after.points(one) != "" {
			panic(broken)
		}
		if why := breaks(one); why != "" {
			stop("%s saves %s, and there %s isn't true", r.asked.Name, shown(one.key), why)
		}
	}
	if after.remove(gone...) != "" {
		panic(broken)
	}
	for _, one := range saved {
		// What a removal takes along was promised to be there.
		if now, there := after.rows[one.key]; !there || !maps.Equal(now.fields, one.fields) {
			panic(broken)
		}
	}
	after.done = &done{r.last.number, added}
	if r.asked.AtMost > 0 {
		// One that no limit looks back to any more is let go.
		r.room(after.size - r.store.size + len(after.counted)*countedSize + countedSize)
		after.counted = append(young(after.counted, r.now), counted{r.by.counts(), r.asked, r.now})
	}
	return after
}

// young gives those that a limit still looks back to, in a list of their own with room for one more.
func young(all []counted, now moment) []counted {
	old := func(one counted) bool { return one.at <= now-moment(one.procedure.Each) }
	left := 0
	for _, one := range all {
		if !old(one) {
			left++
		}
	}
	made := make([]counted, 0, left+1)
	for _, one := range all {
		if !old(one) {
			made = append(made, one)
		}
	}
	return made
}

// fits stops the program when this row is too much for the memory.
func (r *Runner) fits(into *store, one row) {
	if _, there := into.rows[one.key]; !there && len(into.rows) == mostRows {
		full("there are %d rows, and more don't fit in here", mostRows)
	}
	r.room(into.size - r.store.size + into.more(one))
}

// often says whether this person has reached the limit of the procedure.
func (r *Runner) often() bool {
	if r.asked.AtMost == 0 {
		return false
	}
	r.spend(len(r.store.counted))
	var count int64
	for _, one := range r.store.counted {
		if one.who == r.by.counts() && one.procedure == r.asked && one.at > r.now-moment(r.asked.Each) {
			count++
		}
	}
	return count >= r.asked.AtMost
}

// promises holds the plan against only:. Each promise is good for one row, or as many as its limit says. The checker is to prove this. Until it can, it is looked at here.
func (r *Runner) promises() {
	only := r.asked.Only
	where := make([][]condition, len(only))
	for i, promise := range only {
		where[i] = r.conditions(promise.Where)
	}
	keeps := func(at int, one write) bool {
		is := one.row
		if one.verb == program.Edit {
			is = *one.row.before
		}
		return only[at].Verb == one.verb && only[at].Table == one.row.of && r.meets(is, where[at])
	}
	taken := make([][]write, len(only))
	// find gives a write a promise with room, and moves others to another one for that.
	var find func(one write, asked []bool) bool
	find = func(one write, asked []bool) bool {
		for at := range only {
			r.spend(1)
			if asked[at] || !keeps(at, one) {
				continue
			}
			asked[at] = true
			if int64(len(taken[at])) < only[at].Most {
				taken[at] = append(taken[at], one)
				return true
			}
			for i, other := range taken[at] {
				if find(other, asked) {
					taken[at][i] = one
					return true
				}
			}
		}
		return false
	}
	for _, one := range r.plan {
		if find(one, make([]bool, len(only))) {
			continue
		}
		for at := range only {
			if keeps(at, one) {
				stop("%s %ss more of %s than its only: promises", r.asked.Name, one.verb, one.row.of.Name)
			}
		}
		stop("%s writes to %s, and its only: doesn't promise that", r.asked.Name, shown(one.row.key))
	}
}

// again sends the last request once more. When its write went through, nothing happens but the answer.
func (r *Runner) again() any {
	did := r.store.done
	if did == nil || did.number != r.last.number {
		return r.run(r.last)
	}
	by, gave := r.asker(r.last), already{}
	for _, at := range did.added {
		if one, there := r.store.rows[at]; there && r.store.allowed(program.Read, one, "", by) {
			gave.added = append(gave.added, at)
		}
	}
	return gave
}

// counts says by what a limit knows who asks: their account once they are signed in, or else the row whose secret they sent.
func (a asker) counts() any {
	if a.me != nil {
		return a.me
	}
	var first any
	for at := range a.holds {
		if other, ours := first.(key); !ours || at.of.Name < other.of.Name || at.of == other.of && at.n < other.n {
			first = at
		}
	}
	return first
}

// asker says who asks.
func (r *Runner) asker(one request) asker {
	by := asker{who: one.who, fails: r.fails, now: r.now, spend: r.spend}
	if by.passes(one.procedure.SignedIn) {
		by.me = one.who
	}
	for i, takes := range one.procedure.Takes {
		kind, ours := takes.Kind.(program.Secret)
		if !ours {
			continue
		}
		r.spend(len(r.store.rows))
		for at, found := range r.store.rows {
			if at.of == kind.Of && found.fields[kind.Of.Secret()] == one.given[i] {
				if by.holds == nil {
					by.holds = map[key]bool{}
				}
				by.holds[at] = true
			}
		}
	}
	return by
}

// alike says whether a read gives the same as before, in the fields that it asks for.
func (r *Runner) alike(before seen, now any) bool {
	old, found := before.gave.(row)
	one, there := now.(row)
	if !found || !there {
		return found == there
	}
	for _, picked := range before.find.Pick {
		if !r.compare("==", old.field(picked.Name), one.field(picked.Name)) {
			return false
		}
	}
	return one.key == old.key && maps.EqualFunc(old.opened, one.opened, same)
}

// onto puts what a write changes onto the row as it is now. A field that nobody asked for may have changed since.
func (s *store) onto(one write) row {
	now, there := s.rows[one.row.key]
	if !there || one.verb == program.Add {
		return one.row
	}
	if one.verb == program.Remove {
		return now
	}
	made := now
	made.before, made.named, made.fields = &now, one.row.named, maps.Clone(now.fields)
	for _, name := range one.row.named {
		made.fields[name] = one.row.fields[name]
	}
	return made
}

// bare is the row as it is stored, without what a request knows about it.
func (r row) bare() row { return row{key: r.key, madeAt: r.madeAt, fields: r.fields} }

// breaks names the line of always that isn't true for this row, or nothing.
func breaks(one row) string {
	if rule := untrue(one); rule != nil {
		return rule.Says
	}
	return ""
}

// untrue gives the first line of always that isn't true for this row, or nil.
func untrue(one row) *program.Rule {
	for i, rule := range one.of.Always {
		if slices.ContainsFunc(rule.Unless, func(name string) bool { return one.fields[name] == nothing{} }) {
			continue
		}
		var right any = nothing{}
		if rule.Right != "" {
			right = one.fields[rule.Right]
		} else {
			right = asker{}.set(rule.Is)
		}
		if !compare(rule.Sign, one.fields[rule.Left], right) {
			return &one.of.Always[i]
		}
	}
	return nil
}
