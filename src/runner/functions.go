package runner

import (
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// deepest is how many calls can stand inside each other.
const deepest = 10_000

// kept is a name of a call that waits for one further in.
type kept struct {
	value any
	size  int
}

// call works a function out. A call further in has names of its own, so those of this one wait until it is done.
func (r *Runner) call(call program.Call) any {
	function := call.Function
	// Each name of it is looked at twice below.
	r.spend(10 + int(function.Last-function.First))
	before := r.pending
	given := r.each(call.Given)
	// From here on they count with their names.
	r.pending = before
	if r.depth == deepest {
		stop("%s calls itself more than %d times, each inside the one before, so it was stopped", function.Name, deepest)
	}
	r.depth++
	waiting := map[program.Slot]kept{}
	for slot := function.First; slot <= function.Last; slot++ {
		if value, there := r.values[slot]; there {
			waiting[slot] = kept{value, r.sizes[slot]}
			// What it takes stays counted in held.
			delete(r.values, slot)
			delete(r.sizes, slot)
		}
	}
	for i, parameter := range function.Takes {
		r.name(parameter.Slot, given[i])
	}
	r.steps(function.Steps)
	gave := r.back
	r.back = nil
	for slot := function.First; slot <= function.Last; slot++ {
		r.held -= r.sizes[slot]
		delete(r.values, slot)
		delete(r.sizes, slot)
	}
	for slot, one := range waiting {
		r.values[slot], r.sizes[slot] = one.value, one.size
	}
	r.depth--
	// It was made in a step that is over, and still lives on here.
	r.pending += size(gave)
	return plain(gave)
}

func (r *Runner) start(text string, count int64) string {
	r.spend(len(text) / 100)
	for at := range text {
		if count == 0 {
			// A copy, so that the few letters don't keep the whole text.
			r.copies(at)
			return strings.Clone(text[:at])
		}
		count--
	}
	return text
}
