package runner

import (
	"context"
	"fmt"
	"math/rand/v2"
	"runtime"
	"strings"
	"testing"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/reader"
)

// listing makes up expressions about a list xs and a number n.
type listing struct {
	*rand.Rand
	// named counts the items that have a name, and inside is that of the one further in, or n.
	named  int
	inside string
}

func (l *listing) one(of []string) string { return of[l.IntN(len(of))] }

// over gives a value about each item of a list.
func (l *listing) over(how string, deep int, is func() string) string {
	list, before := l.list(deep-1), l.inside
	l.named++
	name := fmt.Sprintf("x%d", l.named)
	l.inside = name
	made := how + " (" + name + " of " + list + ", " + is() + ")"
	l.inside = before
	return made
}

func (l *listing) number(deep int) string {
	if deep <= 0 {
		return l.one([]string{l.inside, l.inside, "n", "0", "1", "3"})
	}
	next := func() string { return l.number(deep - 1) }
	return []func() string{
		func() string { return "first(" + l.list(deep-1) + ")" },
		func() string { return "length(" + l.list(deep-1) + ")" },
		func() string { return l.over("sum", deep, next) },
		func() string {
			return "(" + next() + " " + l.one([]string{"+", "-", "*", "/", "%"}) + " " + next() + ")"
		},
	}[l.IntN(4)]()
}

func (l *listing) list(deep int) string {
	if deep <= 0 {
		return l.one([]string{"xs", "xs", "xs", "[n]", "[1, n, 5]", "[]"})
	}
	next := func() string { return l.list(deep - 1) }
	return []func() string{
		func() string { return "rest(" + next() + ")" },
		func() string {
			return "(" + next() + " limit " + l.one([]string{"0", "1", "2", "5", "(n % 3 + 3)"}) + ")"
		},
		func() string { return "(" + next() + " + " + next() + ")" },
		func() string { return "[" + l.number(deep-1) + ", " + l.number(deep-1) + "]" },
		func() string { return l.over("each", deep, func() string { return l.number(deep - 1) }) },
		func() string {
			l.named++
			sets := l.over("each", deep, func() string { return "{ v: " + l.number(deep-1) + ", w: " + l.inside + " }" })
			where := l.one([]string{"v: n", "v: in xs", "w: 1", "v: 0, w: in xs"})
			return fmt.Sprintf("each (y%d of (%s) where { %s }, y%d.%s)", l.named, sets, where, l.named, l.one([]string{"v", "w"}))
		},
	}[l.IntN(6)]()
}

func (l *listing) condition() string {
	return l.one([]string{"xs == []", "xs != []", "n > 1", "n in xs", "xs == [] || n < 0", "xs != [] && n != 0", "every (z of xs, z > n)", "length(xs) > 1", "!(xs == [])"})
}

func (l *listing) function(low, high, least, most int64) string {
	is := l.list
	if l.IntN(2) == 0 {
		is = l.number
	}
	deep := 1 + l.IntN(3)
	return fmt.Sprintf("function f(xs: number(%d to %d)[%d to %d], n: number(-2 to 3))\n  if (%s) return %s\n  return %s\n", low, high, least, most, l.condition(), is(deep), is(deep))
}

// holds says whether a value is one of this type.
func holds(kind program.Type, value any) bool {
	switch kind := kind.(type) {
	case program.Number:
		n := value.(int64)
		return n >= kind.Low && n <= kind.High && !(kind.NotZero && n == 0)
	case program.List:
		all := value.(list)
		long := int64(len(all.items))
		if long < kind.Low || long > kind.High {
			return false
		}
		for _, one := range all.items {
			if !holds(kind.Of, one) {
				return false
			}
		}
		return true
	}
	return false
}

// What the checker says about a list has to be true for each input: how long it is, what its items are, and that first
// and rest never meet an empty one.
func TestNoListLiesOutsideOfItsLimits(t *testing.T) {
	let := 0
	for seed := range uint64(20_000) {
		l := &listing{Rand: rand.New(rand.NewPCG(seed, 2)), inside: "n"}
		low, least := l.Int64N(6)-3, l.Int64N(3)
		high, most := low+l.Int64N(6), least+l.Int64N(3)
		text := l.function(low, high, least, most)
		s := start(t)
		file, mistake := reader.Read(text, s.table)
		if mistake != nil {
			t.Fatal(text, mistake.Says)
		}
		_, keep, mistake := s.checker.Check(file.Lines)
		if mistake != nil {
			continue
		}
		keep()
		let++
		function := s.checker.Function("f")
		s.runner.ctx = context.Background()
		for range 40 {
			xs := program.Items{}
			for range least + l.Int64N(most-least+1) {
				xs.Is = append(xs.Is, program.FixedNumber{Is: low + l.Int64N(high-low+1)})
			}
			n := program.FixedNumber{Is: l.Int64N(6) - 2}
			s.runner.left = enough
			gave := s.runner.call(program.Call{Function: function, Given: []program.Value{xs, n}})
			if !holds(function.Gives, gave) {
				t.Fatalf("%sf(%v, %d) is %s, and not %+v", text, xs.Is, n.Is, shown(gave), function.Gives)
			}
		}
		if s.runner.held != 0 {
			t.Fatalf("%s left %d bytes", text, s.runner.held)
		}
	}
	if let < 2000 {
		t.Errorf("only %d of them were let through, which shows too little", let)
	}
	t.Log(let, "functions")
}

func TestListsShareTheirRoom(t *testing.T) {
	s := start(t)
	long := `"` + strings.Repeat("a", 50_000) + `"`
	for _, entry := range []string{"const a = " + long, "const all = [a, a, a]"} {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	// Each list holds the list before many times over, so it is long only on paper. Still it can't be written out.
	for range 10 {
		if err := s.run("const all = all + all + all + all + all + all + all + all"); err != nil {
			if !strings.Contains(err.Error(), "fit in") {
				t.Error(err)
			}
			break
		}
	}
	if s.runner.held > s.runner.Room {
		t.Error("more is held than there is room for:", s.runner.held)
	}
	for _, entry := range []string{"each (n of 1 to 9000000000000, n)", "each (n of 1 to 9000, a + \"b\")"} {
		if err := s.run(entry); err == nil || !strings.Contains(err.Error(), "fit in") && !strings.Contains(err.Error(), "too long") {
			t.Error(entry, err)
		}
	}
}

func TestNoListGetsPlacesWithoutRoom(t *testing.T) {
	const many = 1_000_000
	s := start(t)
	r := s.runner
	numbers := list{items: make([]any, many), takes: 100}
	things := list{items: make([]any, many), takes: 100}
	found := make(rows, many)
	thing := record{names: []string{"v"}, fields: map[string]any{"v": int64(1)}}
	for at := range many {
		numbers.items[at], things.items[at], found[at] = int64(1), thing, row{fields: thing.fields}
	}
	all := program.Named{Slot: 1}
	what := []program.Pair{{Name: "v", Is: program.FixedNumber{Is: 1}}}
	for name, one := range map[string]struct {
		over any
		does program.Value
	}{
		"rest":          {numbers, program.Rest{Of: all}},
		"limit":         {numbers, program.Cut{Of: all, Count: program.FixedNumber{Is: many - 1}}},
		"+":             {numbers, program.Chain{Left: all, Right: all}},
		"each":          {numbers, program.Over{How: "each", Slot: 2, In: all, Is: program.FixedNumber{Is: 1}}},
		"each of 1 to":  {span{1, 9_000_000_000_000}, program.Over{How: "each", Slot: 2, In: all, Is: program.FixedNumber{Is: 1}}},
		"where":         {things, program.Where{Of: all, Pairs: what}},
		"pick":          {things, program.Pick{Of: all, Fields: []program.Picked{{Name: "v"}}}},
		"rest of rows":  {found, program.Rest{Of: all}},
		"where of rows": {found, program.Where{Of: all, Pairs: what}},
	} {
		r.values[1] = one.over
		r.ctx, r.left, r.pending, r.Room = context.Background(), enough, 0, r.held+1_000_000
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		func() {
			defer func() {
				if failed, ours := recover().(Failed); !ours || !strings.Contains(failed.Says, "fit in") {
					t.Error(name, "wasn't stopped for its room:", failed.Says)
				}
			}()
			r.value(one.does)
		}()
		runtime.ReadMemStats(&after)
		if made := after.TotalAlloc - before.TotalAlloc; made > 1_000_000 {
			t.Errorf("%s made %d bytes before it was stopped", name, made)
		}
	}
}
