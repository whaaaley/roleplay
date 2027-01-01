package runner

import (
	"errors"
	"fmt"
	"maps"
	"slices"

	"github.com/whaaaley/roleplay/src/program"
)

// Cases is how many made-up cases each test about every case is tried with.
const Cases = 500

type (
	// hunt is what is known of a test about every case while it runs.
	hunt struct {
		// reached are the lines of the expects that the case came to, and at is the line of the test that runs.
		reached map[int]bool
		at      int
		// shows says that the test runs to be written down. Then nothing ends it, and trail are the lines it came to.
		shows bool
		// failed says that an expect wasn't true. Which way an if goes from there on may be part of the mistake.
		failed bool
		// ended says that working out a condition failed, so that nothing below it is known.
		ended bool
		// outside is how many bytes are taken by what was there before the test.
		outside int
		trail   []program.Step
	}
	// Case is a made-up case, as a test with rows of its own.
	Case struct{ lines []line }
	// line is one of its lines: a text, or with from some of the lines that the test itself has.
	line struct {
		text string
		from program.Lines
		// below is the line that a text stands as far in as, and last says that an if ends the test, so that it becomes an expect.
		below int
		last  bool
	}
)

// hunts does a step of such a test.
func (r *Runner) hunts(step program.Step) {
	h := r.hunt
	switch step := step.(type) {
	case program.Const:
		h.at = step.At.From
	case program.Expect:
		h.at, h.reached[step.Line] = step.Line, true
	case program.Several:
		h.at = step.At.From
	case program.If:
		h.at = step.Line
		if !h.shows {
			r.step(step)
		} else if !h.failed && !h.ended {
			r.branch(step)
		}
		return
	default:
		// What stands on a line with others belongs to that one.
		r.step(step)
		return
	}
	if !h.shows {
		r.step(step)
		return
	}
	if h.ended {
		return
	}
	h.trail = append(h.trail, step)
	if r.survives(func() { r.step(step) }) {
		return
	}
	if step, ours := step.(program.Const); ours {
		// What stands below may still be worked out without it.
		r.name(step.Slot, outcome{is: "Failed"})
		return
	}
	h.failed = true
}

// branch writes down an if that holds, together with what stands below it.
func (r *Runner) branch(step program.If) {
	h, holds := r.hunt, false
	above := len(h.trail)
	h.trail = append(h.trail, program.If{Holds: step.Holds, Line: step.Line, At: step.At})
	if !r.survives(func() { holds = r.value(step.Holds).(bool) }) {
		// Without anything below it, it is written as an expect.
		h.ended = true
		return
	}
	if holds {
		r.steps(step.Steps)
	}
	if len(h.trail) == above+1 {
		h.trail = h.trail[:above]
	}
}

// survives says whether this comes to its end.
func (r *Runner) survives(work func()) (is bool) {
	depth := r.depth
	defer func() {
		if caught := recover(); caught != nil {
			if err := r.ctx.Err(); err != nil {
				panic(err)
			}
			r.depth, is = depth, false
		}
	}()
	work()
	return true
}

// everyCase tries a test with cases that are made up, the same ones each time.
func (r *Runner) everyCase(test program.Test) {
	values, sizes, held, seen := r.values, r.sizes, r.held, r.seen
	h, m := &hunt{reached: map[int]bool{}, outside: r.held + r.pending + r.kept}, &maker{run: r, Hints: r.hints}
	if m.Hints == nil {
		m.Hints = Hint(test)
	}
	r.hunt, r.seen = h, nil
	defer func() { r.values, r.sizes, r.held, r.seen, r.hunt = values, sizes, held, seen, nil }()
	some, all := 0, map[int]bool{}
	for at := range Cases {
		one, lacks := m.made(at)
		if lacks != "" {
			stop("failed: %s\n  no row of %s could be made up that fits what its table says", test.Title, lacks)
		}
		err := r.trial(test, one)
		maps.Copy(all, h.reached)
		if len(h.reached) > 0 {
			some++
		}
		if err != nil {
			r.shrinks(test, m, one, at, err)
		}
	}
	for _, line := range expects(test.Steps) {
		if !all[line] {
			stop("failed: %s\n  these %d cases missed the expect in line %d, so nothing is known about it", test.Title, Cases, line)
		}
	}
	if len(r.tested) == 0 {
		stop("failed: %s\n  no expect was decided by comparing what came of it with something known", test.Title)
	}
	r.print("passed: " + test.Title)
	r.print(fmt.Sprintf("  tried with %d cases, %d of them reached an expect", Cases, some))
}

// expects gives the lines of all expects, also those below an if.
func expects(steps []program.Step) []int {
	var made []int
	for _, step := range steps {
		switch step := step.(type) {
		case program.Expect:
			made = append(made, step.Line)
		case program.If:
			made = append(made, expects(step.Steps)...)
		}
	}
	return made
}

// forgets frees what the case before took. What was there before the test stays, so it still counts.
func (r *Runner) forgets() {
	r.values, r.sizes, r.store, r.last, r.back = map[program.Slot]any{}, map[program.Slot]int{}, empty(), request{}, nil
	r.held, r.pending, r.kept = 0, 0, r.hunt.outside
}

// takes says how many bytes a case takes beside a copy of its store.
func (e example) takes() int {
	bytes := e.store.size + e.store.copies() + e.store.records()
	for _, one := range e.gone {
		bytes += size(one)
	}
	return bytes
}

// gives says how many bytes its givens take. While it runs, they count with their names.
func (e example) gives() int {
	bytes := 0
	for _, given := range e.given {
		bytes += size(given)
	}
	return bytes
}

// trial runs the test with one case.
func (r *Runner) trial(test program.Test, one example) error {
	r.forgets()
	clear(r.hunt.reached)
	r.hunt.trail = nil
	r.now, r.fails = clock, map[failing]bool{}
	r.depth = 0
	return r.trying(func() {
		// The case stays for the next try and to be written down, whatever becomes of its rows here.
		r.keeps(one.takes() + one.store.copies())
		r.room(one.store.size)
		r.store = one.store.copy()
		for i, given := range test.Given {
			r.name(given.Slot, one.given[i])
		}
		r.steps(test.Steps)
	})
}

// shrinks ends the test with a case that still fails in the same place, as small as it could be made.
func (r *Runner) shrinks(test program.Test, m *maker, one example, at int, err error) {
	var failed Failed
	if !errors.As(err, &failed) || failed.limit {
		panic(err)
	}
	place := r.hunt.at
	if r.brief {
		panic(err)
	}
	// Making it smaller is work of its own. When it runs out, the smallest case so far is taken.
	r.left = r.Most
	smallest := one
	// That one stays while others are tried, and so does the smallest so far.
	outside := r.hunt.outside
	first := outside + one.takes() + one.gives()
	r.hunt.outside = first
	ends := r.trying(func() {
		m.smaller(one, func(one example) bool {
			var other Failed
			if !errors.As(r.trial(test, one), &other) || other.limit || r.hunt.at != place {
				return false
			}
			smallest, failed = one, other
			r.hunt.outside = first + one.takes() + one.gives()
			return true
		})
	})
	var ended Failed
	if ends != nil && (!errors.As(ends, &ended) || !ended.limit) {
		panic(ends)
	}
	one, r.hunt.outside = smallest, outside
	// So is writing it down, and this case is known to need no more than that.
	r.left = r.Most
	r.hunt.shows = true
	if err := r.trial(test, one); err != nil {
		// Only an if can end it here. What stands above is written down all the same.
		if !errors.As(err, &ended) {
			panic(err)
		}
	}
	says := fmt.Sprintf("failed: %s\n  %s\n  case %d of %d shows it, ", test.Title, failed.Says, at+1, Cases)
	r.left = r.Most
	var made *Case
	if err := r.trying(func() { made = r.written(test, one) }); err != nil {
		if !errors.As(err, &ended) || !ended.limit {
			panic(err)
		}
		panic(Failed{Says: says + "and is too large to be written down"})
	}
	panic(Failed{Says: says + "here as small as it got:", Case: made})
}

// tested gives the requests that the expects among these steps hold against something known.
func tested(steps []program.Step) []int {
	var made []int
	program.Walk(steps, func(at any) bool {
		switch at := at.(type) {
		case program.Compare:
			made = append(made, at.Tests...)
		case program.In:
			made = append(made, at.Tests...)
		case *program.Procedure, *program.Function, *program.Table, *program.Enum, *program.Role:
			return false
		}
		return true
	})
	slices.Sort(made)
	return slices.Compact(made)
}
