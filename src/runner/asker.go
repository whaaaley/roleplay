package runner

import (
	"slices"
	"time"

	"github.com/whaaaley/roleplay/src/needed"
	"github.com/whaaaley/roleplay/src/program"
)

type (
	// choice is one value of an enum.
	choice struct {
		of *program.Enum
		is string
	}
	// moment is a time in milliseconds.
	moment int64
	// secret is the text that a row was given, in the order they were drawn.
	secret int64
	// place is where a list goes on: behind this row.
	place struct{ behind key }

	// failing says that a check doesn't pass for somebody.
	failing struct {
		check string
		who   any
	}
	// asker is who asks: who is nil for a visitor, and me for whoever isn't signed in.
	asker struct {
		who, me any
		fails   map[failing]bool
		now     moment
		// holds are the rows whose secret came with the request.
		holds map[key]bool
		// spend counts the work of looking somebody up.
		spend func(int)
	}
)

// clock stands still at January 1, 2030, midnight.
const clock moment = 1893456000000

func (m moment) String() string {
	return time.UnixMilli(int64(m)).UTC().Format("2006-01-02T15:04:05.000Z")
}

// passes says whether all checks of a caller pass for this person.
func (a asker) passes(caller *program.Caller) bool {
	return !slices.ContainsFunc(caller.Checks, func(check string) bool {
		if a.who == nil {
			return !program.Visitor(check)
		}
		return a.fails[failing{check, a.who}]
	})
}

// plays says whether somebody has a role, as far as the rows say.
func (r *Runner) plays(value program.Plays) bool {
	who := asker{me: plain(r.value(value.Who)), spend: r.spend}
	return r.store.has(value.Role, plain(r.value(value.Of)), who)
}

// set gives the value behind to in a right.
func (a asker) set(value program.Value) any {
	switch value := value.(type) {
	case program.FixedChoice:
		return choice{value.Of, value.Is}
	case program.FixedBoolean:
		return value.Is
	case program.FixedNumber:
		return value.Is
	case program.FixedText:
		return value.Is
	case program.Me:
		return a.me
	case program.Now:
		return a.now
	}
	return nothing{}
}

// find asks the memory. Of a list with a limit it gives a page, which goes on behind after.
func (r *Runner) find(find program.Find, after any) any {
	where := r.conditions(find.Where)
	if find.How == "read" {
		gave := r.look(find, where)
		if !find.Free {
			takes := size(gave) + 100
			for _, one := range where {
				takes += size(one.is) + 50
			}
			r.keeps(takes)
			r.reads = append(r.reads, seen{find, where, gave})
		}
		return gave
	}
	found := r.found(find, where)
	if find.How == "count" {
		return int64(len(found))
	}
	if find.Newest {
		slices.Reverse(found)
	}
	if behind, ours := after.(place); ours {
		found = slices.DeleteFunc(found, func(one row) bool {
			return find.Newest && one.n >= behind.behind.n || !find.Newest && one.n <= behind.behind.n
		})
	}
	var next any = nothing{}
	if find.Limit != nil {
		if most := r.value(find.Limit).(int64); int64(len(found)) > most {
			found = found[:most]
			next = place{found[most-1].key}
		}
	}
	for at := range found {
		found[at] = r.open(found[at], find)
	}
	if !find.Paged {
		return found
	}
	return record{names: []string{"rows", "next"}, fields: map[string]any{"rows": found, "next": next}}
}

// look gives the one row that a read finds, or Nothing.
func (r *Runner) look(find program.Find, where []condition) any {
	found := r.found(find, where)
	if len(found) == 0 {
		return nothing{}
	}
	return r.open(found[0], find)
}

// found gives the rows that fit and that this person may read.
func (r *Runner) found(find program.Find, where []condition) rows {
	var asked []string
	for _, one := range find.Pick {
		asked = append(asked, one.Name)
	}
	for _, one := range where {
		// Who sends a secret has it already.
		if _, secret := one.is.(secret); !secret {
			asked = append(asked, one.name)
		}
	}
	r.spend(5 * len(r.store.rows))
	var found rows
	for _, one := range r.store.all(find.Table) {
		if !find.Free {
			r.reading(find.At, "", one, asked, where)
		}
		// The rights come first. How long it takes to compare a field, and whether it does at all, would say something about one that nobody may read.
		if (find.Free || r.store.readable(one, asked, r.by)) && r.meets(one, where) {
			one.pick, one.bound = find.Pick, !find.Free
			found = append(found, one)
		}
	}
	return found
}

// open reads the rows that the pick of this one opens.
func (r *Runner) open(one row, find program.Find) row {
	one.opened = r.behind(one, find.Pick, find, "")
	return one
}

// behind gives what was asked of each row that this one points to, or Nothing where it may not be read.
func (r *Runner) behind(one row, picked []program.Picked, find program.Find, along string) map[string]any {
	var opened map[string]any
	for _, field := range picked {
		if field.Open == nil {
			continue
		}
		if opened == nil {
			opened = map[string]any{}
		}
		opened[field.Name] = nothing{}
		to, points := one.field(field.Name).(key)
		if !points {
			continue
		}
		r.spend(5)
		asked := make([]string, len(field.Open))
		for i, inside := range field.Open {
			asked[i] = inside.Name
		}
		target, there := r.store.rows[to]
		way := needed.Along(along, field.Name)
		if there && !find.Free {
			r.reading(find.At, way, target, asked, nil)
		}
		if there && (find.Free || r.store.readable(target, asked, r.by)) {
			target.opened = r.behind(target, field.Open, find, way)
			opened[field.Name] = pick(target, field.Open)
		}
	}
	return opened
}

// listing gives a list as it goes out: its rows with only the fields that were picked, and where it goes on.
func (r *Runner) listing(find program.Find) record {
	page := r.find(find, r.after).(record)
	page.fields["rows"] = r.picks(page.fields["rows"], find.Pick)
	return page
}
