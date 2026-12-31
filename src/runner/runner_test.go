package runner

import (
	"context"
	"runtime"
	"strconv"
	"strings"
	"testing"

	"github.com/whaaaley/roleplay/src/checker"
	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/reader"
	"github.com/whaaaley/roleplay/src/tree"
	"github.com/whaaaley/roleplay/src/words"
)

type silent struct{}

func (silent) Print(string) error { return nil }

// session runs entries one after the other, as a REPL does.
type session struct {
	*testing.T
	table   []tree.Row
	checker *checker.Checker
	runner  *Runner
}

func start(t *testing.T) *session {
	table := append(words.Table(), words.Print())
	return &session{t, table, checker.New(table, true), New(silent{})}
}

func (s *session) run(text string) error {
	s.Helper()
	file, mistake := reader.Read(text, s.table)
	if mistake != nil {
		s.Fatal(mistake.Says)
	}
	steps, keep, mistake := s.checker.Check(file.Lines)
	if mistake != nil {
		s.Fatal(mistake.Says)
	}
	err := s.runner.Run(context.Background(), steps)
	if err == nil {
		keep()
	}
	s.runner.Keep(s.checker.Live())
	return err
}

// steps checks an entry without running it.
func (s *session) steps(text string) []program.Step {
	s.Helper()
	file, mistake := reader.Read(text, s.table)
	if mistake != nil {
		s.Fatal(mistake.Says)
	}
	steps, _, mistake := s.checker.Check(file.Lines)
	if mistake != nil {
		s.Fatal(mistake.Says)
	}
	return steps
}

func TestWhatNobodyCanReachIsLetGo(t *testing.T) {
	s := start(t)
	entries := []string{
		"table Note\n  title: text(1 to 9)",
		`const note = new Note { title: "Milk" }`,
		"save note",
		"procedure look()\n  fails: \"No.\"\n  return { users: count User }",
		"test \"A test\"\n  const mia = new User { name: \"Mia\" }\n  save mia\n  expect mia asks look() == { users: 1 }",
		"for (n of 1 to 3)\n  const m = n",
	}
	for range 5 {
		for _, entry := range entries {
			if err := s.run(entry); err != nil {
				t.Fatal(err)
			}
		}
		if len(s.runner.values) != 1 || len(s.runner.store.rows) != 1 || len(s.runner.store.last) != 1 {
			t.Fatal("something is still there:", s.runner.values, s.runner.store)
		}
	}
}

func TestNestedLoopsShareOneLimit(t *testing.T) {
	s := start(t)
	s.runner.Most = 200
	if err := s.run("for (a of 1 to 5)\n  for (b of 1 to 5)\n    const c = a"); err != nil {
		t.Error("25 rounds are too many already:", err)
	}
	err := s.run("for (a of 1 to 50)\n  for (b of 1 to 50)\n    const c = a")
	if err == nil || !strings.Contains(err.Error(), "line 2 goes on for too long") {
		t.Error("nothing stopped it:", err)
	}
	if err := s.run("const x = 1"); err != nil {
		t.Error("the next entry can't run:", err)
	}
}

// Each entry puts the value of the last one into itself twice, so what it stands for doubles.
func TestAValueThatDoublesIsStopped(t *testing.T) {
	s := start(t)
	if err := s.run("const x = { a: 1 }"); err != nil {
		t.Fatal(err)
	}
	for range 40 {
		file, mistake := reader.Read("const x = { a: x, b: x }\nexpect x == x\nprint x", s.table)
		if mistake != nil {
			t.Fatal(mistake.Says)
		}
		steps, keep, mistake := s.checker.Check(file.Lines)
		if mistake != nil {
			if !strings.Contains(mistake.Says, "more than 1000 fields") {
				t.Error(mistake.Says)
			}
			return
		}
		if err := s.runner.Run(context.Background(), steps); err != nil {
			t.Fatal(err)
		}
		keep()
	}
	t.Error("nothing stopped it")
}

func TestNamesAndRowsShareOneLimit(t *testing.T) {
	s := start(t)
	long := `const a = "` + strings.Repeat("a", 60_000) + `"`
	for _, entry := range []string{long, "const b = a + a + a + a + a + a + a + a + a + a", "table Note\n  body: text(0 to 1000000)"} {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	for n := range 400 {
		entry := "save new Note { body: b }"
		if n%2 == 0 {
			entry = "const c" + strings.Repeat("c", n) + " = b"
		}
		if err := s.run(entry); err != nil {
			if !strings.Contains(err.Error(), "100 MB") || n < 100 {
				t.Error(n, err)
			}
			return
		}
	}
	t.Error("nothing stopped it")
}

func TestARowFitsInUpToTheLastByte(t *testing.T) {
	s := start(t)
	entries := []string{"table Note\n  body: text(0 to 9)", `save new Note { body: "a" }`}
	for _, entry := range entries {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	one := s.runner.store.size
	s.runner.Room = s.runner.held + 2*one
	if err := s.runner.Run(context.Background(), s.steps(entries[1])); err != nil {
		t.Error("it would have fit in:", err)
	}
	if err := s.runner.Run(context.Background(), s.steps(entries[1])); err == nil {
		t.Error("it got in without room")
	}
}

func TestTooManyDeclarationsLeaveTheOlderOnes(t *testing.T) {
	s := start(t)
	long := strings.Repeat("a", 60_000)
	for n := range 400 {
		name := "a" + strings.Repeat("b", n)
		file, mistake := reader.Read("procedure "+name+"()\n  who: anyone\n  fails: \""+long+"\"\n  return Done", s.table)
		if mistake != nil {
			t.Fatal(mistake.Says)
		}
		_, keep, mistake := s.checker.Check(file.Lines)
		if mistake == nil {
			keep()
			continue
		}
		if !strings.Contains(mistake.Says, "take 10 MB") || n < 100 {
			t.Error(n, mistake.Says)
		}
		if err := s.run("expect visitor asks a() == Done"); err != nil {
			t.Error("an older one is gone:", err)
		}
		return
	}
	t.Error("nothing stopped it")
}

func TestASaveStoppedWhileItLooksAtAUniqueStoresNothing(t *testing.T) {
	s := start(t)
	for _, entry := range []string{"table Note\n  body: text(0 to 9)\n  size: number(1 to 9)\n  unique(body, size)", `save new Note { body: "a", size: 1 }`, `save new Note { body: "b", size: 1 }`} {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	// Two rows with a unique of two fields take 6 more than the 100 of each save.
	s.runner.Most = 105
	if err := s.run(`save new Note { body: "c", size: 1 }`); err == nil || len(s.runner.store.rows) != 2 {
		t.Error(err, len(s.runner.store.rows))
	}
}

func TestLongTextsInAUniqueTakeMoreWork(t *testing.T) {
	s := start(t)
	for _, entry := range []string{"table Note\n  body: text(0 to 60000)\n  unique(body)", `const a = "` + strings.Repeat("a", 50_000) + `"`, `save new Note { body: a + "1" }`} {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	// Putting the text together takes 5000, and comparing it 500 more.
	s.runner.Most = 5400
	if err := s.run(`save new Note { body: a + "2" }`); err == nil || len(s.runner.store.rows) != 1 {
		t.Error(err, len(s.runner.store.rows))
	}
	s.runner.Most = 5800
	if err := s.run(`save new Note { body: a + "2" }`); err != nil {
		t.Error(err)
	}
}

func TestAShortTextKeepsNoLongOne(t *testing.T) {
	s := start(t)
	if err := s.run("function long(a: text(0 to 60000), n: number(0 to 999))\n  return start(a + asText(n), 1)"); err != nil {
		t.Fatal(err)
	}
	long := `"` + strings.Repeat("a", 59_000) + `"`
	grown := grows(func() {
		for n := range 300 {
			if err := s.run("const a" + strconv.Itoa(n) + " = long(" + long + ", " + strconv.Itoa(n) + ")"); err != nil {
				t.Fatal(err)
			}
		}
	})
	if grown > 5_000_000 {
		t.Errorf("300 texts of one letter keep %d bytes", grown)
	}
	runtime.KeepAlive(s)
}

func TestWhatACallIsGivenCountsAtOnce(t *testing.T) {
	s := start(t)
	s.runner.Room = 180_000
	entries := []string{
		"function none(a: text(0 to 60000), b: text(0 to 60000), c: text(0 to 60000), d: text(0 to 60000))\n  return 1",
		"function deep(n: number(0 to 20000)) gives number(0 to 1)\n  if (n == 0) return 1\n  return deep(n - 1)",
		`const a = "` + strings.Repeat("a", 50_000) + `"`,
	}
	for _, entry := range entries {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	// The third text doesn't fit in, so nobody gets as far as the fourth, which would complain about something else.
	steps := s.steps("expect none(start(a, 49000), start(a, 49001), start(a, 49002), asText(deep(20000))) == 1")
	small := s.steps(`expect none(start(a, 40000), "", "", "") == 1`)
	for range 3 {
		if err := s.runner.Run(context.Background(), steps); err == nil || !strings.Contains(err.Error(), "fit in") {
			t.Error("four long texts got in:", err)
		}
		// Nothing is left of it, though nobody called Keep.
		if err := s.runner.Run(context.Background(), small); err != nil {
			t.Error(err)
		}
	}
}

func TestNoTextIsCopiedThatHasNoRoom(t *testing.T) {
	r := New(silent{})
	r.Room, r.left = 1_000_000, enough
	long := strings.Repeat("a", 5_000_000)
	for name, does := range map[string]func(){
		"start": func() { r.start(long, 4_999_999) },
		"join":  func() { r.value(program.Join{Left: program.FixedText{Is: long}, Right: program.FixedText{Is: long}}) },
	} {
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		func() {
			defer func() {
				if recover() == nil {
					t.Error(name, "got in")
				}
			}()
			does()
		}()
		runtime.ReadMemStats(&after)
		if made := after.TotalAlloc - before.TotalAlloc; made > 1_000_000 {
			t.Errorf("%s made %d bytes before it was stopped", name, made)
		}
	}
}

func TestWhatALoopMadeIsLetGoEachTime(t *testing.T) {
	s := start(t)
	s.runner.Room = 300_000
	if err := s.run(`const a = "` + strings.Repeat("a", 50_000) + `"`); err != nil {
		t.Fatal(err)
	}
	if err := s.run("for (n of 1 to 100)\n  const b = a + asText(n)"); err != nil {
		t.Error(err)
	}
}

func TestATextCountsOnceWhenItGetsAName(t *testing.T) {
	for name, entry := range map[string]string{
		"const":     "const b = start(a, 40000)",
		"parameter": "long(start(a, 40000))",
		"joined":    `const b = start(a, 10000) + "" + start(a, 10000)`,
		"twice":     "length(start(a, 40000)) + length(start(a, 40000)) + length(start(a, 40000))",
		"asked":     "ana asks look(start(a, 40000))",
	} {
		s := start(t)
		for _, before := range []string{
			`const a = "` + strings.Repeat("a", 50_000) + `"`,
			"function long(of: text(0 to 60000))\n  return length(of)",
			"procedure look(of: text(0 to 60000))\n  who: anyone\n  fails: \"No.\"\n  return { long: length(of) }",
			"const ana = new User { name: \"Ana\" }\nsave ana",
		} {
			if err := s.run(before); err != nil {
				t.Fatal(err)
			}
		}
		// Now 40,000 bytes fit in, but not twice.
		s.runner.Room = s.runner.held + s.runner.store.size + 41_000
		if err := s.run(entry); err != nil {
			t.Error(name, err)
		}
		if err := s.run("const c = start(a, 45000)"); err == nil {
			t.Error(name, "more got in than there is room for")
		}
	}
}

func TestOnlyWhatIsStillNeededCounts(t *testing.T) {
	// Each says how many bytes it needs at the most, beside the name a.
	for entry, needs := range map[string]int{
		"length(start(start(a, 40000), 1000) + start(a, 30000))": 62_000,
		"length(start(start(a, 40000), 50000) + start(a, 1000))": 82_000,
		`length(start(a, 40000) + "")`:                           40_000,
		`length("" + start(a, 40000))`:                           40_000,
		"length(asText(9007199254740991))":                       16,
		"length(asText(-9007199254740991))":                      17,
		"length(asText(-10) + asText(0))":                        8,
	} {
		s := start(t)
		if err := s.run(`const a = "` + strings.Repeat("a", 50_000) + `"`); err != nil {
			t.Fatal(err)
		}
		s.runner.Room = s.runner.held + needs
		if err := s.run(entry); err != nil {
			t.Error(entry, err)
		}
		s.runner.Room--
		if err := s.run(entry); err == nil {
			t.Error(entry, "went through with one byte less")
		}
	}
}

func TestAnAnswerCountsAsLongAsItIsHeld(t *testing.T) {
	s := start(t)
	half := `"` + strings.Repeat("a", 20_000) + `"`
	for _, entry := range []string{
		`const a = "` + strings.Repeat("a", 50_000) + `"`,
		"procedure look(of: text(0 to 60000))\n  who: anyone\n  fails: \"No.\"\n  return { long: start(of, 40000) }",
		"function made()\n  return { long: " + half + " + " + half + " }",
		"function long()\n  return " + half + " + " + half,
		"const ana = new User { name: \"Ana\" }\nsave ana",
	} {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	free := s.runner.held + s.runner.store.size
	// Two copies of 40,000 bytes are held at once, the first with 100 around each value. A request keeps what it was given, too.
	for entry, needs := range map[string]int{
		"expect (ana asks look(a)) == { long: start(a, 40000) }": 130_300,
		"expect made() == { long: start(a, 40000) }":             80_200,
		"expect long() == start(a, 40000)":                       80_100,
	} {
		s.runner.Room = free + needs
		if err := s.run(entry); err != nil {
			t.Error(entry, err)
		}
		s.runner.Room--
		if err := s.run(entry); err == nil {
			t.Error(entry, "went through with one byte less")
		}
	}
}

func TestWhatWasStoppedLeavesNothing(t *testing.T) {
	s := start(t)
	entries := []string{
		`const a = "` + strings.Repeat("a", 50_000) + `"`,
		"function deep(n: number(0 to 20000)) gives number(0 to 1)\n  if (n == 0) return 1\n  return deep(n - 1)",
		"function stops(of: text(0 to 60000))\n  const more = of + \"b\"\n  return deep(20000)",
		"procedure stopped(of: text(0 to 60000))\n  who: anyone\n  fails: \"No.\"\n  return { is: stops(of) }",
		"const ana = new User { name: \"Ana\" }\nsave ana",
	}
	for _, entry := range entries {
		if err := s.run(entry); err != nil {
			t.Fatal(err)
		}
	}
	held, names := s.runner.held, len(s.runner.values)
	for _, entry := range []string{"stops(a)", "ana asks stopped(a)", "for (n of 1 to 2)\n  const b = a + a\n  print stops(start(b, 60000))", "const b = a + a\nstops(a)"} {
		if err := s.runner.Run(context.Background(), s.steps(entry)); err == nil {
			t.Error(entry, "went through")
		}
		if s.runner.held != held || len(s.runner.values) != names {
			t.Errorf("%s left %d bytes and %d names", entry, s.runner.held-held, len(s.runner.values)-names)
		}
	}
}

func TestNamesThatAreNeverReachedCountAsWork(t *testing.T) {
	s := start(t)
	var unused strings.Builder
	for n := range 400 {
		unused.WriteString("  const a" + strconv.Itoa(n) + " = 1\n")
	}
	if err := s.run("function f(n: number(0 to 5000)) gives number(0 to 1)\n  if (n == 0) return 1\n  if (n > 0) return f(n - 1)\n" + unused.String() + "  return 1"); err != nil {
		t.Fatal(err)
	}
	s.runner.Most = 100_000
	if err := s.run("expect f(100) == 1"); err != nil {
		t.Error(err)
	}
	if err := s.run("expect f(300) == 1"); err == nil {
		t.Error("300 calls with 400 names each took less than 100000")
	}
}

// grows says how many bytes are still held after this.
func grows(does func()) int64 {
	var before, after runtime.MemStats
	runtime.GC()
	runtime.ReadMemStats(&before)
	does()
	runtime.GC()
	runtime.ReadMemStats(&after)
	return int64(after.HeapAlloc) - int64(before.HeapAlloc)
}

// What is behind // isn't counted, so it mustn't stay either.
func TestAKeptNameKeepsNothingElse(t *testing.T) {
	s := start(t)
	comment := " // " + strings.Repeat("a", 60_000)
	grown := grows(func() {
		for n := range 500 {
			if err := s.run("const a" + strconv.Itoa(n) + " = 1" + comment); err != nil {
				t.Fatal(err)
			}
		}
	})
	if grown > 5_000_000 {
		t.Errorf("500 short names keep %d bytes", grown)
	}
	runtime.KeepAlive(s)
}

// How much work a request takes can be seen from outside, since one that takes too much is stopped. So it can't depend on what the caller may not read.
func TestWhatNobodyMayReadTakesTheSameWork(t *testing.T) {
	for _, how := range []string{
		"  return { all: count Note where { body } }",
		"  return list Note where { body } limit 9 pick { title }",
		"  const page = list Note limit 9 pick { title }\n  const first3 = page.rows limit 3\n  return { all: first3 pick { title } }",
		"  const page = list Note where { title: \"One\" } limit 9 pick { id }\n  if (page.rows == []) return NotFound\n  const id = first(page.rows).id\n  const one = read Note where { id } pick { title }\n  if (one == Nothing) return NotFound\n  const same = one\n  return same pick { title }",
	} {
		var works []int
		for _, body := range []string{"b", strings.Repeat("a", 60_000), strings.Repeat("a", 59_999) + "b"} {
			s := start(t)
			for _, entry := range []string{
				"table Note\n  owner: User\n  title: text(1 to 9)\n  body: text(0 to 60000)\n  can\n    read(title): anyone\n    read(body): owner",
				"procedure look(body: Note.body)\n  fails: \"No.\"\n" + how,
				"const ana = new User { name: \"Ana\" }\nsave ana\nconst mia = new User { name: \"Mia\" }\nsave mia",
				"save new Note { owner: ana, title: \"One\", body: \"" + body + "\" }",
				"const asked = \"" + strings.Repeat("a", 60_000) + "\"",
				"mia asks look(asked)",
			} {
				if err := s.run(entry); err != nil {
					t.Fatal(err)
				}
			}
			works = append(works, s.runner.Most-s.runner.left)
		}
		if works[0] != works[1] || works[0] != works[2] {
			t.Errorf("%s takes %v, depending on a text that the one who asks may not read", how, works)
		}
	}
}

// Every page is a Worked, so only the work tells which one each of them got: a row whose owner is opened takes some.
func TestSomeoneAsksForThePageBehindAfter(t *testing.T) {
	work := func(after string) int {
		s := start(t)
		for _, entry := range []string{
			"table Note\n  owner: User\n  can\n    read: anyone",
			"procedure latest()\n  fails: \"No.\"\n  return list Note newest limit 2 pick { owner { name } }",
			"const mia = new User { name: \"Mia\" }\nsave mia",
			"save new Note { owner: mia }\nsave new Note { owner: mia }\nsave new Note { owner: mia }",
			"const page = mia asks latest()",
			"expect someone asks latest(after: " + after + ")\n  mia: Worked",
		} {
			if err := s.run(entry); err != nil {
				t.Fatal(err)
			}
		}
		return s.runner.Most - s.runner.left
	}
	if first, second := work("Nothing"), work("page.next"); second >= first {
		t.Errorf("the second page has one row and takes %d, and the first has two and takes %d", second, first)
	}
}
