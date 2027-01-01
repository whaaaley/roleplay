package files

import (
	"context"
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
	// near has what each test comes to.
	near := map[any][]program.Step{}
	for _, one := range made {
		tests = append(tests, one.Tests...)
	}
	// Those with rows of their own take the least work.
	slices.SortStableFunc(tests, func(a, b program.Step) int { return every(a) - every(b) })
	for _, test := range tests {
		program.Walk(test.(program.Test).Steps, func(at any) bool {
			switch at.(type) {
			case *program.Table, *program.Procedure, *program.Function:
				near[at] = append(near[at], test)
			}
			return true
		})
	}
	left := patience
	for i, all := range breaks.Of(parts(made)) {
		var lines []string
		for at, one := range all {
			if left <= 0 {
				lines = append(lines, fmt.Sprintf("  %d more ways to break it weren't tried, since that takes too long", len(all)-at))
				break
			}
			mend := one.Put()
			noticed := slices.ContainsFunc(near[one.In], func(test program.Step) bool { return fails(ctx, test, &left) })
			mend()
			if err := ctx.Err(); err != nil {
				return err
			}
			if !noticed {
				lines = append(lines, fmt.Sprintf("  line %d: no test notices when %s", one.Line, one.Says))
			}
		}
		if err := r.writes(paths[i], lines, nil); err != nil {
			return err
		}
	}
	return nil
}

func every(test program.Step) int {
	if test.(program.Test).Given != nil {
		return 1
	}
	return 0
}

// fails says whether a test fails now, and takes the work from what is left.
func fails(ctx context.Context, test program.Step, left *int) (is bool) {
	one := runner.New(silent{}).Briefly()
	defer func() {
		*left -= one.Worked()
		// A broken program can come to what the checker rules out, such as a field of Nothing. Then it is noticed as well.
		is = recover() != nil || is
	}()
	return one.Run(ctx, []program.Step{test}) != nil
}

// silent shows nothing.
type silent struct{}

func (silent) Print(string) error { return nil }
