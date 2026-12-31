package checker

import (
	"testing"

	"github.com/whaaaley/roleplay/src/reader"
	"github.com/whaaaley/roleplay/src/words"
)

// visits says how many values are looked at when so many calls stand inside each other.
func visits(t *testing.T, calls int) int {
	inside := "1"
	for range calls {
		inside = "f(n - " + inside + ")"
	}
	file, mistake := reader.Read("function f(n: number(1 to 9)) gives number(1 to 1)\n  if (n == 1) return 1\n  return "+inside, words.Table())
	if mistake != nil {
		t.Fatal(mistake.Says)
	}
	c := New(words.Table(), true)
	if _, _, mistake := c.Check(file.Lines); mistake != nil {
		t.Fatal(mistake.Says)
	}
	return c.visits
}

func TestEachCallInsideOfAnotherIsCheckedOnce(t *testing.T) {
	few, some, more := visits(t, 4), visits(t, 8), visits(t, 12)
	if more-some != some-few {
		t.Errorf("4, 8 and 12 calls take %d, %d and %d looks, which grows ever faster", few, some, more)
	}
}
