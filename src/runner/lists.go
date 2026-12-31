package runner

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
)

// list keeps beside its items how many bytes they take, since one item can stand in it many times. Nothing in it changes
// once it is made.
type list struct {
	items []any
	takes int
}

// spot is what one place in a list takes, beside the item, and rowSpot what one takes in a list of rows.
const (
	spot    = 16
	rowSpot = 80
)

// places makes sure there is room for so many items before they get their places.
func (r *Runner) places(long int) []any {
	r.copies(spot * long)
	return make([]any, 0, long)
}

// listed makes a list of items that have their places already.
func (r *Runner) listed(items []any) list {
	r.spend(len(items))
	made := list{items: items, takes: size(nil)}
	for _, one := range items {
		made.takes += size(one)
	}
	return made
}

// goes hands on one item after the other, until again says no. A list of numbers such as 1 to 10 is never written out.
func (r *Runner) goes(over any, again func(any) bool) {
	switch over := over.(type) {
	case rows:
		for _, one := range over {
			if !again(one) {
				return
			}
		}
	case list:
		for _, one := range over.items {
			if !again(one) {
				return
			}
		}
	case span:
		for n := over.from; n <= over.to && again(n); n++ {
		}
	default:
		stop("the answer is %s, so it is no list", r.shown(over))
	}
}

// long says how many items there are.
func (r *Runner) long(over any) int {
	switch over := over.(type) {
	case rows:
		return len(over)
	case list:
		return len(over.items)
	}
	stop("the answer is %s, so it is no list", r.shown(over))
	return 0
}

// some gives the items from one place up to another. It is a copy, so that the others can be let go of.
func (r *Runner) some(over any, from, to int) any {
	r.long(over)
	if all, ours := over.(rows); ours {
		r.copies(rowSpot * (to - from))
		return slices.Clone(all[from:to])
	}
	return r.listed(append(r.places(to-from), over.(list).items[from:to]...))
}

// items works out a value that is a list, or an answer that should have been one.
func (r *Runner) items(value program.Value) list {
	is := r.value(value)
	all, ours := is.(list)
	if !ours {
		stop("the answer is %s, so it is no list", r.shown(is))
	}
	return all
}

// chain puts one list behind the other.
func (r *Runner) chain(a, b list) list {
	return r.listed(append(append(r.places(len(a.items)+len(b.items)), a.items...), b.items...))
}

// first gives the first item. The checker has made sure that there is one.
func (r *Runner) first(over any) any {
	if r.long(over) == 0 {
		panic("the first of an empty list got through")
	}
	if all, ours := over.(rows); ours {
		return all[0]
	}
	return over.(list).items[0]
}

// worksOut does sum, each and every. is works out what stands behind the comma.
func (r *Runner) worksOut(over program.Over, is func(program.Value) any) any {
	in := r.value(over.In)
	before, takes := r.pending, 0
	sum, all := int64(0), true
	var items []any
	if over.How == "each" {
		if numbers, ours := in.(span); ours {
			// Written out in full it takes at least this, so one that is too long is stopped right away.
			items = r.places(int(max(0, min(numbers.to-numbers.from+1, int64(r.Room)))))
		} else {
			items = r.places(r.long(in))
		}
		before = r.pending
	}
	r.goes(in, func(one any) bool {
		r.spend(1)
		r.name(over.Slot, one)
		value := is(over.Is)
		switch over.How {
		case "sum":
			sum += value.(int64)
		case "every":
			all = value.(bool)
		case "each":
			value = plain(value)
			items = append(items, value)
			takes += size(value)
			r.spend(size(value) / 100)
		}
		r.pending = before + takes
		r.room(0)
		return all
	})
	r.held -= r.sizes[over.Slot]
	delete(r.values, over.Slot)
	delete(r.sizes, over.Slot)
	switch over.How {
	case "sum":
		return sum
	case "every":
		return all
	}
	return r.listed(items)
}

// condition is one field of a where.
type condition struct {
	name  string
	is    any
	among bool
}

func (r *Runner) conditions(pairs []program.Pair) []condition {
	made := make([]condition, len(pairs))
	for i, pair := range pairs {
		made[i] = condition{pair.Name, plain(r.value(pair.Is)), pair.In}
	}
	return made
}

// meets says whether all conditions hold for this row or set of fields.
func (r *Runner) meets(one any, all []condition) bool {
	for _, condition := range all {
		is := field(one, condition.name)
		if condition.among && !r.in(is, condition.is) || !condition.among && !r.compare("==", is, condition.is) {
			return false
		}
	}
	return true
}

func (r *Runner) in(one, list any) bool {
	found := false
	r.goes(list, func(other any) bool {
		found = r.compare("==", one, other)
		return !found
	})
	return found
}

func (r *Runner) where(where program.Where) any {
	over, all := r.value(where.Of), r.conditions(where.Pairs)
	if from, ours := over.(rows); ours {
		r.copies(rowSpot * len(from))
		left := make(rows, 0, len(from))
		for _, one := range from {
			r.spend(1)
			if r.meets(one, all) {
				left = append(left, one)
			}
		}
		// A copy, so that the places of the others don't stay.
		r.copies(rowSpot * len(left))
		return slices.Clone(left)
	}
	items := r.places(r.long(over))
	r.goes(over, func(one any) bool {
		r.spend(1)
		if r.meets(one, all) {
			items = append(items, one)
		}
		return true
	})
	// A copy, so that the places of the others don't stay.
	return r.listed(append(r.places(len(items)), items...))
}

// picks makes a set of fields of each item.
func (r *Runner) picks(over any, fields []program.Picked) list {
	made := r.places(r.long(over))
	r.goes(over, func(one any) bool {
		set := pick(one, fields)
		r.copies(size(set))
		made = append(made, set)
		return true
	})
	return r.listed(made)
}
