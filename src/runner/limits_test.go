package runner

import (
	"context"
	"fmt"
	"math/rand/v2"
	"testing"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/reader"
)

// invented makes up expressions and conditions about n and m.
type invented struct{ *rand.Rand }

func (i invented) number(deep int) string {
	if deep == 0 || i.IntN(3) == 0 {
		return []string{"n", "m", "n", "m", "0", "1", "2", "7"}[i.IntN(8)]
	}
	return "(" + i.number(deep-1) + " " + []string{"+", "-", "*", "/", "%"}[i.IntN(5)] + " " + i.number(deep-1) + ")"
}

func (i invented) condition(deep int) string {
	if deep == 0 || i.IntN(2) == 0 {
		return i.number(1) + " " + []string{"==", "!=", "<", "<=", ">", ">="}[i.IntN(6)] + " " + i.number(1)
	}
	if i.IntN(3) == 0 {
		return "!(" + i.condition(deep-1) + ")"
	}
	return "(" + i.condition(deep-1) + ") " + []string{"&&", "||"}[i.IntN(2)] + " (" + i.condition(deep-1) + ")"
}

func (i invented) function(low, high [2]int64) string {
	text := fmt.Sprintf("function f(n: number(%d to %d), m: number(%d to %d))\n", low[0], high[0], low[1], high[1])
	for range i.IntN(4) {
		text += "  if (" + i.condition(2) + ") return " + i.number(2) + "\n"
	}
	return text + "  return " + i.number(2)
}

// What the checker says about a function has to be true for each input: no division by zero, and no result outside of
// its limits.
func TestNoResultLiesOutsideOfItsLimits(t *testing.T) {
	let := 0
	for seed := range uint64(20_000) {
		i := invented{rand.New(rand.NewPCG(seed, 1))}
		var low, high [2]int64
		for at := range low {
			low[at] = i.Int64N(9) - 5
			high[at] = low[at] + i.Int64N(7)
		}
		text := i.function(low, high)
		s := start(t)
		file, mistake := reader.Read(text+fmt.Sprintf("\nf(%d, %d)", low[0], low[1]), s.table)
		if mistake != nil {
			t.Fatal(text, mistake.Says)
		}
		steps, _, mistake := s.checker.Check(file.Lines)
		if mistake != nil {
			continue
		}
		let++
		call := steps[0].(program.Print).Of.(program.Call)
		gives := call.Function.Gives.(program.Number)
		s.runner.ctx, s.runner.left = context.Background(), enough
		for n := low[0]; n <= high[0]; n++ {
			for m := low[1]; m <= high[1]; m++ {
				gave := s.runner.call(program.Call{Function: call.Function, Given: []program.Value{program.FixedNumber{Is: n}, program.FixedNumber{Is: m}}}).(int64)
				if gave < gives.Low || gave > gives.High || gives.NotZero && gave == 0 {
					t.Fatalf("%s\nf(%d, %d) is %d, and not %+v", text, n, m, gave, gives)
				}
			}
		}
	}
	if let < 2000 {
		t.Errorf("only %d of them were let through, which shows too little", let)
	}
}
