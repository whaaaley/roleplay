package checker

import (
	"fmt"
	"strings"
	"testing"

	"github.com/whaaaley/roleplay/src/reader"
	"github.com/whaaaley/roleplay/src/words"
)

// checks gives what is said about a program in one file, or nothing when it is right.
func checks(t *testing.T, program string) string {
	t.Helper()
	file, mistake := reader.Read(program, words.Table())
	if mistake != nil {
		t.Fatal(mistake.Says)
	}
	if _, mistake := New(words.Table(), false).Files([]Source{{Name: "one", Lines: file.Lines}}); mistake != nil {
		return mistake.Says
	}
	return ""
}

const product = `function product(n: number(0 to 4)) gives number(1 to 24)
  if (n == 0) return 1
  return n * product(n - 1)

test "The product is right for every n"
`

// expects writes an expect for each of these, from 0 on.
func expects(all ...int) string {
	var lines strings.Builder
	for n, is := range all {
		fmt.Fprintf(&lines, "  expect product(%d) == %d\n", n, is)
	}
	return lines.String()
}

func TestAFunctionWhoseLimitsAreBeyondTheCheckerNeedsATestAboutEveryCase(t *testing.T) {
	for _, one := range []struct{ name, program, want string }{
		{"every case", product + expects(1, 1, 2, 6, 24), ""},
		{"one is missing", product + expects(1, 1, 2, 6), "product gives a number(1 to 24), and this is a number(1 to 96)"},
		{"one is wrong", product + expects(1, 1, 2, 7, 24), "product gives the number 7, and this is the number 6"},
		{"the last is wrong", product + expects(1, 1, 2, 6, 23), "product gives the number 23, and this is the number 24"},
		{"one stands there twice", product + expects(1, 1, 2, 6, 24) + "  expect product(2) == 2\n", "product gives a number(1 to 24), and this is a number(1 to 96)"},
		{"something else is in the test", product + expects(1, 1, 2, 6, 24) + "  expect 1 == 1\n", "product gives a number(1 to 24), and this is a number(1 to 96)"},
		{"it doesn't get smaller", strings.Replace(product, "n * product(n - 1)", "product(n)", 1) + expects(1, 1, 2, 6, 24), "product calls itself, so each time a number has to get smaller, such as n - 1, or a list shorter, such as rest(items), or it might never end"},
		{"what it says doesn't fit behind gives", strings.Replace(product, "1 to 24", "1 to 20", 1) + expects(1, 1, 2, 6, 24), "product gives a number(1 to 20), and this is the number 24"},
	} {
		t.Run(one.name, func(t *testing.T) {
			if got := checks(t, one.program); got != one.want {
				t.Errorf("it says %q, want %q", got, one.want)
			}
		})
	}
}
