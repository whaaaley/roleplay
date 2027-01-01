package files

import (
	"context"
	"errors"
	"fmt"
	"slices"

	"github.com/whaaaley/roleplay/src/breaks"
	"github.com/whaaaley/roleplay/src/checker"
	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/runner"
)

// patience is how much work goes into all breaks of a program together.
const patience = 20_000_000

// breaks breaks the program in small ways, and names each that no test notices. None of them is a failure: whether it matters, a person has to say.
func (r *result) breaks(ctx context.Context, paths []string, made []checker.Made) error {
	var tests []program.Step
	// near has the tests that come to a table, a procedure or a function.
	near := map[any][]*try{}
	for _, one := range made {
		tests = append(tests, one.Tests...)
	}
	// Those with rows of their own take the least work.
	slices.SortStableFunc(tests, func(a, b program.Step) int { return every(a) - every(b) })
	for _, test := range tests {
		// The cases are made from the program as it is, so a break doesn't change them.
		one := &try{test: test}
		if every(test) > 0 {
			one.hints = runner.Hint(test.(program.Test))
		}
		program.Walk(test.(program.Test).Steps, func(at any) bool {
			switch at.(type) {
			case *program.Table, *program.Procedure, *program.Function:
				near[at] = append(near[at], one)
			}
			return true
		})
	}
	left := r.patience
	if left == 0 {
		left = patience
	}
	for i, all := range breaks.Of(parts(made)) {
		var lines []string
		for at, one := range all {
			if left <= 0 {
				lines = append(lines, fmt.Sprintf("  %d more ways to break it weren't tried, since that takes too long", len(all)-at))
				break
			}
			mend := one.Put()
			came := unnoticed
			for _, test := range near[one.In] {
				if came = max(came, test.runs(ctx, &left)); came == noticed {
					break
				}
			}
			mend()
			if err := ctx.Err(); err != nil {
				return err
			}
			switch came {
			case unnoticed:
				lines = append(lines, fmt.Sprintf("  line %d: no test notices when %s", one.Line, one.Says))
			case unclear:
				lines = append(lines, fmt.Sprintf("  line %d: nobody knows whether a test notices when %s, since that takes too long to try", one.Line, one.Says))
			}
		}
		if err := r.writes(paths[i], lines, nil); err != nil {
			return err
		}
	}
	return nil
}

// what came of a break.
const (
	unnoticed = iota
	unclear
	noticed
)

// try is a test that is run again for each break.
type try struct {
	test  program.Step
	hints *runner.Hints
}

// runs says whether a test notices that the program is broken, and takes the work from what is left.
func (t *try) runs(ctx context.Context, left *int) (came int) {
	if *left <= 0 {
		return unclear
	}
	one := runner.New(silent{}).Aimed(t.hints).Briefly(*left)
	defer func() {
		*left -= one.Worked()
		// A broken program can come to what the checker rules out, such as a field of Nothing. Then it is noticed as well.
		if recover() != nil {
			came = noticed
		}
	}()
	err := one.Run(ctx, []program.Step{t.test})
	var failed runner.Failed
	switch {
	case err == nil:
		return unnoticed
	case errors.As(err, &failed) && failed.Cut():
		return unclear
	}
	return noticed
}

func every(test program.Step) int {
	if test.(program.Test).Given != nil {
		return 1
	}
	return 0
}

// silent shows nothing.
type silent struct{}

func (silent) Print(string) error { return nil }
