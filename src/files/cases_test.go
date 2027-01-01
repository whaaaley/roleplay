package files

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/whaaaley/roleplay/src/breaks"
	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/runner"
)

// boards is a program with a role, an always, a limit and two tests about every case.
const boards = `use memory for read, save
use login for knownUser

caller signedIn { knownUser }

enum Rank { guest, writer }

role writer(b: Board.id) from Member where { board: b, rank: Rank.writer } take user

table Board
  owner: User
  title: text(1 to 40)
  seats: number(1 to 20)
  taken: number(0 to 20)

  always
    taken <= seats

  can
    read: signedIn
    edit(title): owner, writer(id)
    edit(taken): owner

table Member
  board: partOf Board
  user: User
  rank: Rank
  unique(board, user)

procedure rename(id: Board.id, newTitle: Board.title)
  fails: "Failed to rename the board."
  only: edits Board where { id }

  const found = read Board where { id } pick { title }
  if (found == Nothing) return NotFound

  save found with { title: newTitle }
  return Done

procedure take(id: Board.id, seats: Board.taken)
  fails: "Failed to take the seats."
  only: edits Board where { id }

  const found = read Board where { id } pick { seats }
  if (found == Nothing) return NotFound
  if (seats > found.seats) return Refused "There aren't that many seats."

  save found with { taken: seats }
  return Done

test "Who may rename a board does, and nobody else"
  given board: Board, asker: User, newTitle: Board.title

  const answer = asker asks rename(board.id, newTitle)

  if (asker.id == board.owner || asker.id in writer(board.id))
    expect answer == Done
    expect read Board where { id: board.id } == board with { title: newTitle }
  if (asker.id != board.owner && !(asker.id in writer(board.id)))
    expect answer == Refused
    expect read Board where { id: board.id } == board

test "An owner takes as many seats as there are"
  given board: Board, asker: User, seats: Board.taken

  const answer = asker asks take(board.id, seats)

  if (asker.id == board.owner)
    if (seats <= board.seats)
      expect answer == Done
      expect read Board where { id: board.id } == board with { taken: seats }
    if (seats > board.seats)
      expect answer == Refused "There aren't that many seats."
  if (asker.id != board.owner)
    expect answer != Done

test "A board that isn't there can't be found"
  given id: Board.id, asker: User

  const board = read Board where { id }
  const renamed = asker asks rename(id, "New")
  const taken = asker asks take(id, 1)

  if (board == Nothing)
    expect renamed == NotFound
    expect taken == NotFound
`

// changed puts one text in the place of another, which has to be there.
func changed(t *testing.T, in, old, with string) string {
	t.Helper()
	if strings.Count(in, old) != 1 {
		t.Fatalf("%q stands there %d times", old, strings.Count(in, old))
	}
	return strings.Replace(in, old, with, 1)
}

func TestEveryCase(t *testing.T) {
	first, err := run(t, map[string]string{"x.roleplay": boards}, "x.roleplay")
	if err != nil {
		t.Fatalf("it gives %v and\n%s", err, first)
	}
	if found := regexp.MustCompile(`tried with 500 cases, \d+ of them reached an expect\n`).FindAllString(first, -1); len(found) != 3 || strings.Contains(first, "proven") {
		t.Errorf("each says with how many cases it was tried, and none that it is proven, and not\n%s", first)
	}
	second, _ := run(t, map[string]string{"x.roleplay": boards}, "x.roleplay")
	if first != second {
		t.Errorf("the cases are the same on every run, and not\n%s\nand\n%s", first, second)
	}
}

// TestFoundByCases puts a mistake into the program, and wants the test that it breaks to fail with a case that shows it. That case is a test with rows, which fails in the same place, and passes once the mistake is gone.
func TestFoundByCases(t *testing.T) {
	for name, one := range map[string]struct{ old, with, says string }{
		"a guest may write":     {"rank: Rank.writer } take", "rank: Rank.guest } take", ""},
		"everybody may write":   {"edit(title): owner, writer(id)", "edit(title): owner, signedIn", "it is Done, and not Refused"},
		"an owner may not":      {"edit(title): owner, writer(id)", "edit(title): writer(id)", "it is Refused \"You may not do this.\", and not Done"},
		"one seat is missing":   {"if (seats > found.seats)", "if (seats >= found.seats)", "and not Done"},
		"a forgotten limit":     {"  if (seats > found.seats) return Refused \"There aren't that many seats.\"\n", "", "taken <= seats isn't true"},
		"a title nobody wanted": {"with { title: newTitle }\n  return Done", "with { title: \"x\" }\n  return Done", "isn't true"},
	} {
		t.Run(name, func(t *testing.T) {
			wrong := changed(t, boards, one.old, one.with)
			if name == "a guest may write" {
				// The role itself is wrong, in the test as well, so a third one has to say what was meant.
				wrong += "\ntest \"A guest renames nothing\"\n  given member: Member, asker: User\n\n  const answer = asker asks rename(member.board, \"New\")\n\n  const board = read Board where { id: member.board }\n  expect board != Nothing\n  if (asker.id == member.user && member.rank == Rank.guest && asker.id != board.owner)\n    expect answer == Refused\n"
			}
			got, err := run(t, map[string]string{"x.roleplay": wrong}, "x.roleplay")
			if !errors.Is(err, ErrFailed) || !strings.Contains(got, one.says) {
				t.Fatalf("it gives %v and\n%s", err, got)
			}
			shown := shownCase(got)
			if shown == "" {
				t.Fatalf("it shows no case\n%s", got)
			}
			program := func(from string) string { return from[:strings.Index(from, "\ntest ")+1] + shown + others }
			again, err := run(t, map[string]string{"x.roleplay": program(wrong)}, "x.roleplay")
			if !errors.Is(err, ErrFailed) || !strings.Contains(again, "1 passed, 1 failed") || one.says != "" && !strings.Contains(again, one.says) {
				t.Errorf("the case\n%s\ngives %v and\n%s", shown, err, again)
			}
			// What the test about every case doesn't look at, one with rows wants to have looked at.
			if again, err := run(t, map[string]string{"x.roleplay": program(boards)}, "x.roleplay"); err != nil && !strings.Contains(again, "no expect notices that") {
				t.Errorf("without the mistake the case\n%s\ngives %v and\n%s", shown, err, again)
			}
		})
	}
}

// others keeps each procedure asked.
const others = `
test "Both are asked"
  const answer = visitor asks rename(new Board { owner: new User { name: "a" }, title: "a", seats: 1, taken: 0 }, "b")
  expect answer == SignedOut
  const other = visitor asks take(new Board { owner: new User { name: "a" }, title: "a", seats: 1, taken: 0 }, 1)
  expect other == SignedOut
`

// shownCase takes the test out of what was written, without the spaces in front.
func shownCase(out string) string {
	var lines []string
	for line := range strings.Lines(out) {
		text := strings.TrimPrefix(line, "      ")
		if strings.HasPrefix(line, "      test ") || lines != nil && (text != line || strings.TrimSpace(line) == "") {
			lines = append(lines, text)
			continue
		}
		if lines != nil {
			break
		}
	}
	return strings.Join(lines, "")
}

func TestMissedExpect(t *testing.T) {
	never := changed(t, boards, "    if (seats > board.seats)\n", "    if (seats > board.seats && seats < board.taken && board.taken < 1)\n")
	got, err := run(t, map[string]string{"x.roleplay": never}, "x.roleplay")
	if !errors.Is(err, ErrFailed) || !strings.Contains(got, "these 500 cases missed the expect in line 73") || strings.Contains(got, "can't be reached") {
		t.Errorf("it gives %v and\n%s", err, got)
	}
}

// TestEveryCaseRefused has what doesn't compile in such a test, or in one with its own rows.
func TestEveryCaseRefused(t *testing.T) {
	begins := "\ntest \"T\"\n"
	given := begins + "  given board: Board, asker: User\n"
	asks := "  const answer = asker asks rename(board.id, \"b\")\n"
	for name, one := range map[string]struct{ test, says string }{
		"a new row":           {given + "  const made = new User { name: \"a\" }\n", "its rows are made up"},
		"somebody of a table": {given + "  expect someone asks rename(board.id, \"b\")\n    asker: Done\n", "someone asks"},
		"no expect":           {given + asks, "needs an expect"},
		"nothing known":       {given + asks + "  expect answer == answer\n", "needs an expect"},
		"only what was there": {given + asks + "  expect board.title == board.title\n", "needs an expect"},
		"nobody asks":         {given + "  expect board.title == \"b\"\n", "nobody asks"},
		"given below a const": {begins + "  const one = 1\n  given board: Board\n", "stands on top"},
		"a word as a name":    {begins + "  given title: Board.title, read: User\n", "read"},
		"twice":               {begins + "  given board: Board, board: User\n", "has a value already"},
		"no such type":        {begins + "  given board: Bord\n", "no table or enum is called Bord"},
		"with the time":       {begins + "  given board: Board, now = \"2030-02-01\"\n", "a line of its own"},
		"a return":            {given + asks + "  if (asker.id == board.owner)\n    return Done\n", "return"},
		"no such role":        {given + asks + "  if (asker.id in reader(board.id))\n    expect answer == Done\n", "reader"},
		"a role of another":   {given + asks + "  if (asker.id in writer(asker.id))\n    expect answer == Done\n", "writer takes the id of a Board"},
		"no person":           {given + asks + "  if (board.id in writer(board.id))\n    expect answer == Done\n", "a user"},
		"a name from an if":   {given + asks + "  if (asker.id == board.owner)\n    const one = 1\n    expect answer == Done\n  expect one == 1\n", "nothing is called one"},
		"again below an if":   {given + "  if (asker.id == board.owner)\n    const one = asker asks rename(board.id, \"b\")\n    expect one == Done\n  const two = again\n  expect two == Done\n", "nobody knows here which request came last"},
	} {
		t.Run(name, func(t *testing.T) {
			got, err := run(t, map[string]string{"x.roleplay": boards + one.test}, "x.roleplay")
			if !errors.Is(err, ErrFailed) || !strings.Contains(got, one.says) || !strings.Contains(got, "0 passed, 1 failed") {
				t.Errorf("it gives %v and\n%s", err, got)
			}
		})
	}
	procedure := changed(t, boards, "  if (seats > found.seats)", "  if (me in writer(id)) return NotFound\n  if (seats > found.seats)")
	if got, err := run(t, map[string]string{"x.roleplay": procedure}, "x.roleplay"); err == nil || !strings.Contains(got, "only a test asks whether somebody has a role") {
		t.Errorf("a role in a procedure gives %v and\n%s", err, got)
	}
}

// TestEveryCaseShowsNoRight wants a test with rows for each right, whatever a test about every case has come to.
func TestEveryCaseShowsNoRight(t *testing.T) {
	got, err := runs(t, map[string]string{"x.roleplay": boards}, looks{needs: true}, "x.roleplay")
	if !errors.Is(err, ErrFailed) || !strings.Contains(got, "no test shows this: edit(title) of Board: owner") {
		t.Errorf("it gives %v and\n%s", err, got)
	}
}

func TestEveryNumber(t *testing.T) {
	program := "function double(n: number(0 to 1000))\n  if (n == 777) return 0\n  return n + n\n\ntest \"It is twice as much\"\n  given n: number(0 to 1000)\n\n  expect double(n) == n * 2\n"
	got, err := run(t, map[string]string{"x.roleplay": program}, "x.roleplay")
	if !errors.Is(err, ErrFailed) || !strings.Contains(got, "const n = 777") {
		t.Errorf("a number that the program names is among the cases, and it gives %v and\n%s", err, got)
	}
}

// TestBreaks leaves tests out, and wants each break named that nothing notices any more.
func TestBreaks(t *testing.T) {
	got, err := runs(t, map[string]string{"x.roleplay": boards}, looks{breaks: true}, "x.roleplay")
	if err != nil || strings.Contains(got, "no test notices") {
		t.Errorf("both tests notice everything, and it gives %v and\n%s", err, got)
	}
	weak := changed(t, boards, "    expect answer == Refused\n    expect read Board where { id: board.id } == board\n", "    expect answer != NotFound\n")
	weak = changed(t, weak, "    expect answer == Done\n    expect read Board where { id: board.id } == board with { title: newTitle }\n", "    expect answer == Done\n")
	got, err = runs(t, map[string]string{"x.roleplay": weak}, looks{breaks: true}, "x.roleplay")
	if err != nil {
		t.Errorf("a break that nothing notices is no failure, and it gives %v", err)
	}
	for _, says := range []string{"line 37: no test notices when this save is left out", "line 21: no test notices when everybody has the right to edit(title)"} {
		if !strings.Contains(got, says) {
			t.Errorf("%q is missing in\n%s", says, got)
		}
	}
}

// shownIn gives the file that a page shows. It may be cut by headings, and another file begins with a comment that names it.
func shownIn(t *testing.T, page string) string {
	t.Helper()
	docs, err := os.ReadFile(filepath.Join("..", "..", "docs", page))
	if err != nil {
		t.Fatal(err)
	}
	var parts []string
	for _, part := range regexp.MustCompile("(?ms)^```lang\n(.*?)^```").FindAllStringSubmatch(string(docs), -1) {
		if len(parts) > 0 && strings.HasPrefix(part[1], "// ") {
			break
		}
		parts = append(parts, part[1])
	}
	if len(parts) == 0 {
		t.Fatalf("docs/%s shows no file", page)
	}
	return strings.Join(parts, "\n")
}

// TestDomain runs the whole domain of docs/domain.md, which stands in testdata/domain as well.
func TestDomain(t *testing.T) {
	shown := shownIn(t, "domain.md")
	file, err := os.ReadFile("../../testdata/domain/teams.roleplay")
	if err != nil {
		t.Fatal(err)
	}
	if shown != string(file) {
		t.Error("docs/domain.md and testdata/domain/teams.roleplay aren't the same")
	}
	var out bytes.Buffer
	err = Test(t.Context(), &out, []string{"../../testdata/domain"})
	if err != nil || strings.Count(out.String(), "tried with 500 cases") != 5 || strings.Contains(out.String(), "no test shows") {
		t.Errorf("it gives %v and\n%s", err, out.String())
	}
	// Only the owner adds a member, and whoever can't do that is refused, whatever else they may do. So these four make no difference here.
	want := []string{
		"line 14: no test notices when editor(id) has no right to attach",
		"line 14: no test notices when everybody has the right to attach",
		"line 26: no test notices when user has no right to read",
		"line 26: no test notices when everybody has the right to read",
	}
	if got := regexp.MustCompile(`line \d+: (no test notices|nobody knows).*`).FindAllString(out.String(), -1); !slices.Equal(got, want) {
		t.Errorf("these breaks are named\n%s", strings.Join(got, "\n"))
	}
}

// TestShownCases breaks each program in every small way. When a test about every case notices, the case it shows has to compile, and to fail in the broken program as well.
func TestShownCases(t *testing.T) {
	read := func(path string) string {
		text, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return string(text)
	}
	for name, texts := range map[string][]string{
		"boards": {boards},
		"domain": {read("../../testdata/domain/teams.roleplay"), read("../../testdata/domain/people.roleplay")},
		"links":  {links},
		"labels": {labels},
	} {
		t.Run(name, func(t *testing.T) {
			paths := []string{"teams", "people"}[:len(texts)]
			made, _, mistake := check(paths, texts)
			if mistake != nil {
				t.Fatal(mistake)
			}
			if out, err := run(t, map[string]string{"x.roleplay": texts[0]}, "x.roleplay"); len(paths) == 1 && err != nil {
				t.Fatalf("unbroken, it gives %v and\n%s", err, out)
			}
			// noticed counts how many breaks each test about every case finds. The cases are those of the whole program.
			noticed, hints := map[string]int{}, map[string]*runner.Hints{}
			for _, test := range made[0].Tests {
				if every(test) > 0 {
					noticed[test.(program.Test).Title], hints[test.(program.Test).Title] = 0, runner.Hint(test.(program.Test))
				}
			}
			for at, one := range slices.Concat(breaks.Of(parts(made))...) {
				for _, test := range made[0].Tests {
					if every(test) == 0 {
						continue
					}
					mend := one.Put()
					var failed runner.Failed
					title := test.(program.Test).Title
					err := alone(t, test, hints[title])
					mend()
					if !errors.As(err, &failed) || failed.Case == nil {
						continue
					}
					shown := strings.Join(failed.Case.Show(strings.Split(texts[0], "\n")), "\n") + "\n"
					begins, _, _ := strings.Cut(texts[0], "\ntest ")
					other := slices.Clone(texts)
					other[0] = begins + "\n" + shown + asked(made[0].Procedures)
					again, _, mistake := check(paths, other)
					if mistake != nil {
						t.Errorf("when %s, this is shown, and it doesn't compile: %v\n%s", one.Says, mistake, shown)
						continue
					}
					slices.Concat(breaks.Of(parts(again))...)[at].Put()
					var replayed runner.Failed
					if err := alone(t, again[0].Tests[0], nil); !errors.As(err, &replayed) || replayed.Cut() {
						t.Errorf("when %s, this is shown, and it ends with %v\n%s", one.Says, err, shown)
						continue
					}
					if before, after := place(shownBy.ReplaceAllString(failed.Says, ""), texts[0]), place(replayed.Says, other[0]); before != after {
						t.Errorf("when %s, it fails with\n%s\nand what is shown with\n%s\n%s", one.Says, before, after, shown)
						continue
					}
					noticed[title]++
				}
			}
			for title, count := range noticed {
				// No small break lets somebody find a row that isn't there.
				if count == 0 && title != "A board that isn't there can't be found" {
					t.Errorf("no break is noticed by %q", title)
				}
			}
		})
	}
}

// TestBreakOfAChecked opens a right that asks for a check which can fail. Somebody who didn't pass it has to be tried.
func TestBreakOfAChecked(t *testing.T) {
	got, err := runs(t, map[string]string{"x.roleplay": paying}, looks{breaks: true}, "x.roleplay")
	if err != nil || !strings.Contains(got, "no test notices when everybody has the right to edit(words)") {
		t.Errorf("nobody without paying asks, and it gives %v and\n%s", err, got)
	}
	more := paying + "\ntest \"Nobody writes without paying\"\n  given note: Note, asker: User\n  given !paid(asker)\n\n  const answer = asker asks write(note.id, \"b\")\n\n  expect answer == Refused\n"
	got, err = runs(t, map[string]string{"x.roleplay": more}, looks{breaks: true}, "x.roleplay")
	if err != nil || strings.Contains(got, "everybody has the right to edit(words)") {
		t.Errorf("somebody without paying asks, and it gives %v and\n%s", err, got)
	}
}

const paying = `use memory for read, save
use login for knownUser, paid

caller signedIn { knownUser }
caller member { knownUser, paid }

table Note
  words: text(0 to 20)

  can
    read: anyone
    edit(words): member

procedure write(id: Note.id, newWords: Note.words)
  fails: "Failed to save the note."
  only: edits Note where { id }

  const found = read Note where { id } pick { words }
  if (found == Nothing) return NotFound
  save found with { words: newWords }
  return Done

test "A member writes"
  given note: Note, asker: User, newWords: Note.words

  const answer = asker asks write(note.id, newWords)

  expect answer == Done
  expect read Note where { id: note.id } == note with { words: newWords }
`

// TestBreaksWithLittleWork lets the work run out in the middle of a break. Then it isn't called noticed or unnoticed.
func TestBreaksWithLittleWork(t *testing.T) {
	got, err := runs(t, map[string]string{"x.roleplay": paying}, looks{breaks: true, patience: 3000}, "x.roleplay")
	if err != nil || !strings.Contains(got, "nobody knows whether a test notices when") || !strings.Contains(got, "more ways to break it weren't tried") || strings.Contains(got, "no test notices") {
		t.Errorf("it gives %v and\n%s", err, got)
	}
}

// TestBreaksKeepTheCases leaves out the only line that names a number. The cases stay those of the whole program, so that number is still among them, and the test notices. Each try takes its work from what is left, also one that notices.
func TestBreaksKeepTheCases(t *testing.T) {
	made, _, mistake := check([]string{"x"}, []string{"function odd(n: number(0 to 1000000))\n  if (n == 777123) return 5\n  return n\n\ntest \"Never that one\"\n  given n: number(0 to 1000000)\n\n  expect odd(n) * 2 != 1554246\n"})
	if mistake != nil {
		t.Fatal(mistake)
	}
	test := made[0].Tests[0]
	whole := &try{test: test, hints: runner.Hint(test.(program.Test))}
	all := slices.Concat(breaks.Of(parts(made))...)
	if len(all) != 1 {
		t.Fatalf("there are %d breaks", len(all))
	}
	defer all[0].Put()()
	// With hints of the broken program the number is never tried.
	broken := &try{test: test, hints: runner.Hint(test.(program.Test))}
	for _, one := range []struct {
		with *try
		want int
	}{{whole, noticed}, {broken, unnoticed}} {
		left := patience
		if came := one.with.runs(t.Context(), &left); came != one.want || left >= patience {
			t.Errorf("it comes to %d and not to %d, with %d left of %d", came, one.want, left, patience)
		}
	}
}

// TestCaseWithLittleWork finds a mistake with just enough work. The case is shown all the same, however little is left for making it smaller.
func TestCaseWithLittleWork(t *testing.T) {
	made, _, mistake := check([]string{"x"}, []string{"function down(n: number(0 to 1000)) gives number(0 to 1)\n  if (n == 0) return 0\n  return down(n - 1)\n\ntest \"It stays small\"\n  given n: number(0 to 1000)\n\n  expect down(1000) + n < 10\n"})
	if mistake != nil {
		t.Fatal(mistake)
	}
	test, found := made[0].Tests[0], 0
	for most := 1000; most < 2_000_000; most += most / 8 {
		left := most
		one := &try{test: test, hints: runner.Hint(test.(program.Test))}
		if one.runs(t.Context(), &left) != noticed {
			continue
		}
		found++
		full := runner.New(silent{})
		full.Most = most
		var failed runner.Failed
		if err := full.Run(t.Context(), []program.Step{test}); !errors.As(err, &failed) || failed.Case == nil {
			t.Errorf("with %d of work the mistake is found, and it says %v", most, err)
		}
	}
	if found == 0 {
		t.Error("the mistake is never found")
	}
}

// shownBy is the line that says which case is shown.
var shownBy = regexp.MustCompile(`\n  case \d+ of \d+ shows it.*`)

var rowNumber = regexp.MustCompile(`\b([A-Z]\w*) \d+`)

// place gives what a failure says, with the line of the program in place of its number.
func place(says, source string) string {
	lines := strings.Split(source, "\n")
	says = regexp.MustCompile(`line \d+`).ReplaceAllStringFunc(says, func(is string) string {
		at, _ := strconv.Atoi(strings.TrimPrefix(is, "line "))
		return "'" + strings.TrimSpace(lines[at-1]) + "'"
	})
	// The rows are numbered anew.
	return rowNumber.ReplaceAllString(says, "$1")
}

// labels has values that can be Nothing, conditions that rule that out, and one name in two of them.
const labels = `use memory for read, save
use login for knownUser

caller signedIn { knownUser }

table Note
  owner: User
  label: optional text(1 to 20)

  can
    read: owner
    edit(label): owner

function size(label: optional text(1 to 20))
  if (label == Nothing) return 0
  return length(label)

procedure tag(id: Note.id, newLabel: Note.label)
  fails: "Failed to save the note."
  only: edits Note where { id }

  const found = read Note where { id } pick { label }
  if (found == Nothing) return NotFound
  save found with { label: newLabel }
  return Done

test "A label is changed by its owner"
  given note: Note, asker: User, newLabel: optional text(1 to 20)

  const answer = asker asks tag(note.id, newLabel)

  if (asker.id == note.owner)
    const now2 = read Note where { id: note.id }
    expect answer == Done
    if (now2 != Nothing)
      const long = size(now2.label)
      if (newLabel != Nothing) // it has one now
        expect long == length(newLabel)
      if (newLabel == Nothing)
        expect long == 0
      expect now2.label == newLabel
  if (asker.id != note.owner)
    const now2 = read Note where { id: note.id }
    expect answer == NotFound
    expect now2 == note
`

// TestIfWithRows looks at an if in a test with rows of its own. It has to hold, so that nothing below it is left out without a word.
func TestIfWithRows(t *testing.T) {
	for condition, want := range map[string]string{
		"size(label) == 3": "passed: It is three long",
		"size(label) == 4": "line 7 isn't true: it is 3, and not 4",
		"label != Nothing": "passed: It is three long",
		"label == Nothing": "line 7 isn't true",
	} {
		program := "function size(label: optional text(1 to 20))\n  if (label == Nothing) return 0\n  return length(label)\n\ntest \"It is three long\"\n  const label = \"abc\"\n  if (" + condition + ")\n    expect size(label) < 9\n"
		if got, _ := runs(t, map[string]string{"x.roleplay": program}, looks{}, "x.roleplay"); !strings.Contains(got, want) {
			t.Errorf("if (%s) gives\n%s", condition, got)
		}
	}
}

// TestAgainBehindIf repeats a request behind an if that may have asked for something else.
func TestAgainBehindIf(t *testing.T) {
	rows := labels[:strings.Index(labels, "test \"")] + `procedure show(id: Note.id)
  fails: "Failed to load the note."

  const found = read Note where { id } pick { label }
  if (found == Nothing) return NotFound
  return found pick { label }

test "Each is asked"
  given note: Note

  expect (visitor asks show(note.id)) == SignedOut
  expect (visitor asks tag(note.id, Nothing)) == SignedOut

test "T"
`
	every := rows + "  given note: Note, ana: User\n\n"
	rows += `  const ana = new User { name: "Ana" }
  save ana
  const note = new Note { owner: ana.id }
  save note

`
	const unknown, fine = "nobody knows here which request came last", "2 passed, 0 failed"
	tags, changed2 := "expect (ana asks tag(note.id, \"b\")) == Done\n", "  expect (read Note where { id: note.id }) == note with { label: \"b\" }\n"
	shows := "expect (ana asks show(note.id)) == { label: \"b\" }\n"
	for name, one := range map[string]struct{ program, want string }{
		"first asked in an if that holds":   {rows + "  if (size(note.label) == 0)\n    " + tags + changed2 + "  expect again == AlreadyDone\n", fine},
		"another asked in an if that holds": {rows + "  " + tags + changed2 + "  if (size(note.label) == 0)\n    " + shows + "  expect again == { label: \"b\" }\n", fine},
		"first asked in an if":              {every + "  if (ana.id == note.owner)\n    " + tags + "  expect again != Worked\n", unknown},
		"another asked in an if":            {every + "  const one = ana asks tag(note.id, \"b\")\n  if (ana.id == note.owner)\n    expect one == Done\n    " + shows + "  expect again != Worked\n", unknown},
		"none asked in an if":               {every + "  const one = ana asks tag(note.id, \"b\")\n  if (ana.id == note.owner)\n    expect one == Done\n  const more = again\n  if (ana.id != note.owner)\n    expect more == NotFound\n", fine},
		"asked below it once more":          {every + "  if (ana.id == note.owner)\n    " + tags + "  const one = ana asks tag(note.id, \"c\")\n  const more = again\n  if (ana.id != note.owner)\n    expect one == NotFound\n    expect more == NotFound\n", fine},
		"asked behind ||":                   {rows + "  expect ana.name == \"Ana\" || (ana asks tag(note.id, \"b\")) == Done\n  expect again == AlreadyDone\n", unknown},
		"asked behind &&":                   {rows + "  const both = ana.name == \"Bo\" && (ana asks tag(note.id, \"b\")) == Done\n  expect both == false\n  expect again == AlreadyDone\n", unknown},
		"asked in front of ||":              {rows + "  expect (ana asks tag(note.id, \"b\")) == Done || ana.name == \"Bo\"\n" + changed2 + "  expect again == AlreadyDone\n", fine},
		"asked for each of a list":          {rows + "  expect every (n of [1] limit 0, n > 1 && (ana asks tag(note.id, \"b\")) == Done)\n  expect again == AlreadyDone\n", unknown},
	} {
		t.Run(name, func(t *testing.T) {
			if got, _ := runs(t, map[string]string{"x.roleplay": one.program}, looks{}, "x.roleplay"); !strings.Contains(got, one.want) {
				t.Errorf("it gives\n%s", got)
			}
		})
	}
}

// TestListsOfEveryCase has givens that are lists: long ones, lists of lists, and some that don't fit into memory.
func TestListsOfEveryCase(t *testing.T) {
	long := "function long(xs: number(0 to 9)[0 to 9000000000]) gives number(0 to 9000000000)\n  return length(xs)\n\ntest \"T\"\n  given xs: number(0 to 9)"
	for name, one := range map[string]struct{ program, want string }{
		"a length named in the test": {long + "[0 to 10]\n\n  if (length(xs) >= 4)\n    expect long(xs) == length(xs)\n", "1 passed, 0 failed"},
		"the longest there can be":   {long + "[0 to 40]\n\n  const all = long(xs)\n  expect all * 2 != 80\n", "line 8 isn't true: it is 80"},
		"more than fits in":          {long + "[5000000000 to 9000000000]\n\n  expect long(xs) == 3\n", "more doesn't fit in"},
		"nearly more than fits in":   {long + "[90000000 to 90000000]\n\n  expect long(xs) == 3\n", "more doesn't fit in"},
		"lists in lists":             {long + "[1000000 to 1000000][1000000 to 1000000]\n\n  expect long(first(xs)) == 3\n", "more doesn't fit in"},
		"a long list made smaller":   {long + "[3000 to 3000]\n\n  expect long(xs) == 3\n", "isn't true: it is 3000"},
		"many beside each other":     {long + "[1000 to 1000][1000 to 1000]\n  given ys: number(0 to 9)[1000 to 1000][1000 to 1000]\n  given zs: number(0 to 9)[1000 to 1000][1000 to 1000]\n\n  expect long(first(xs)) == 3\n", "more doesn't fit in"},
		"texts that don't fit in":    {"function size(words: text(0 to 1000000)[0 to 9000000000]) gives number(0 to 9000000000)\n  return length(words)\n\ntest \"T\"\n  given words: text(1000000 to 1000000)[200 to 200]\n\n  expect size(words) == 3\n", "more doesn't fit in"},
	} {
		t.Run(name, func(t *testing.T) {
			if got, _ := runs(t, map[string]string{"x.roleplay": one.program}, looks{}, "x.roleplay"); !strings.Contains(got, one.want) {
				t.Errorf("it gives\n%s", got)
			}
		})
	}
	for _, kind := range []string{"number(0 to 9)[1 to 1][0 to 3]", "number(0 to 9)[0 to 2][1 to 3]", "number(0 to 9)[0 to 2][0 to 3][0 to 3]", "optional text(1 to 3)[0 to 3]", "{ a: number(0 to 9)[0 to 2], b: boolean }[0 to 3]", "{ a: optional text(1 to 3), b: number(2 to 3)[2 to 2][0 to 1] }"} {
		t.Run(kind, func(t *testing.T) {
			begins := "function same(one: " + kind + ", n: number(0 to 9)) gives number(0 to 9)\n  return n\n\n"
			program := begins + "test \"T\"\n  given one: " + kind + ", n: number(0 to 9)\n\n  expect same(one, n) == 10 - 1\n"
			for range 2 {
				got, _ := runs(t, map[string]string{"x.roleplay": program}, looks{}, "x.roleplay")
				if !strings.Contains(got, "isn't true: it is 0, and not 9") {
					t.Fatalf("it gives\n%s\nfor\n%s", got, program)
				}
				_, shown, there := strings.Cut(got, "as small as it got:\n")
				if !there {
					break
				}
				shown, _, _ = strings.Cut(shown, "0 passed")
				program = begins + strings.ReplaceAll(shown, "\n      ", "\n")[6:]
			}
		})
	}
}

// TestCaseTooLargeToWrite finds a mistake with an empty list, whose items would be too long to write one down. What is wrong is said all the same.
func TestCaseTooLargeToWrite(t *testing.T) {
	found := 0
	for i := range 20 {
		program := "function many(xs: number(0 to 9)[2000000 to 2000000][0 to 3]) gives number(0 to 3)\n  return length(xs)\n\ntest \"T" + strconv.Itoa(i) + "\"\n  given xs: number(0 to 9)[2000000 to 2000000][0 to 3]\n\n  expect many(xs) == 3\n"
		got, _ := runs(t, map[string]string{"x.roleplay": program}, looks{}, "x.roleplay")
		if strings.Contains(got, "line 7 isn't true: it is 0, and not 3\n    case 1 of 500 shows it, and is too large to be written down") {
			found++
		} else if !strings.Contains(got, "more doesn't fit in") {
			t.Errorf("it gives\n%s", got)
		}
	}
	if found == 0 {
		t.Error("no first case has an empty list")
	}
}

// alone runs one test with cases made from these hints, or from the program as it is now.
func alone(t *testing.T, test program.Step, hints *runner.Hints) (err error) {
	defer func() {
		if caught := recover(); caught != nil {
			err = fmt.Errorf("%v", caught)
		}
	}()
	return runner.New(silent{}).Aimed(hints).Run(t.Context(), []program.Step{test})
}

// asked gives a test that asks each of these, since a procedure needs one.
func asked(procedures []*program.Procedure) string {
	text := "\ntest \"Each is asked\"\n"
	for i, one := range procedures {
		given := make([]string, len(one.Takes))
		for j, takes := range one.Takes {
			name := fmt.Sprintf("p%dx%d", i, j)
			given[j] = name
			kind := "optional time"
			switch is := takes.Kind.(type) {
			case program.Points:
				kind = is.To.Name + ".id"
			case program.Choice:
				kind = is.Of.Name
			case program.Text:
				kind = fmt.Sprintf("text(%d to %d)", is.Low, is.High)
			case program.Number:
				kind = fmt.Sprintf("number(%d to %d)", is.Low, is.High)
			case program.Boolean:
				kind = "boolean"
			case program.Optional:
				if text, ours := is.Of.(program.Text); ours {
					kind = fmt.Sprintf("optional text(%d to %d)", text.Low, text.High)
				}
			case program.Secret:
				kind = is.Of.Name + "." + is.Of.Secret()
			}
			text = strings.Replace(text, "\"\n", "\"\n  given "+name+": "+kind+"\n", 1)
		}
		text += fmt.Sprintf("  expect visitor asks %s(%s) == Done\n", one.Name, strings.Join(given, ", "))
	}
	return text
}

// links is a program with a secret, a list, a loop of two tables that point to each other, and a time.
const links = `use memory for read, list, save, remove
use login for knownUser

caller signedIn { knownUser }

table Page
  owner: User
  words: text(0 to 200)
  front: optional Link
  ends: optional time

  can
    read: owner, holder2(id)
    edit(words, front): owner

table Link
  page: partOf Page
  token: secret

  can
    read: holder, page.owner
    attach: signedIn
    remove: page.owner

role holder2(p: Page.id) from Link where { page: p } take holder

procedure openPage(token: Link.token)
  fails: "Failed to open the page."

  const found = read Link where { token } pick { page }
  if (found == Nothing) return NotFound
  const page = read Page where { id: found.page } pick { words, ends }
  if (page == Nothing) return NotFound
  if (page.ends == Nothing) return page pick { words }
  if (page.ends < now) return NotFound
  return page pick { words }

procedure putFirst(id: Page.id, link: Link.id, words: Page.words)
  fails: "Failed to save the page."
  only: edits Page where { id }

  const found = read Page where { id } pick { words }
  if (found == Nothing) return NotFound
  save found with { front: link, words: words }
  return Done

procedure dropLink(id: Link.id)
  fails: "Failed to remove the link."
  only: removes Link where { id }

  const found = read Link where { id } pick { page }
  if (found == Nothing) return NotFound
  remove found
  return Done

test "Whoever has the link reads the page until it ends"
  given page: Page, token: Link.token

  const link = read Link where { token }
  const answer = visitor asks openPage(token)

  if (link == Nothing)
    expect answer == NotFound
  if (link != Nothing)
    if (link.page == page.id)
      if (page.ends == Nothing)
        expect answer == { words: page.words }

test "The owner puts a link first"
  given page: Page, link: Link, asker: User, words: Page.words
  given all: Link.id[0 to 3], more: number(0 to 9)[0 to 2], set: { a: Page.words, b: boolean }, when: optional time

  const answer = asker asks putFirst(page.id, link.id, words)

  if (asker.id == page.owner)
    expect answer == Done
    expect read Page where { id: page.id } == page with { front: link.id, words: words }
  if (asker.id != page.owner)
    expect answer == NotFound
    expect read Page where { id: page.id } == page

test "A link goes, and no page points to it"
  given link: Link, asker: User, page: Page

  const before = read Page where { id: link.page }
  expect before != Nothing
  const answer = asker asks dropLink(link.id)

  if (asker.id == before.owner)
    expect answer == Done
    expect read Link where { id: link.id } == Nothing
    expect count Page where { front: link.id } == 0
  if (asker.id != before.owner)
    expect answer == NotFound
    expect read Page where { id: page.id } == page
`

// TestGivenCheck sets the time and a check in a test about every case. Both stand in the case that it shows, and the rows are made at that time.
func TestGivenCheck(t *testing.T) {
	program := `use memory for read, save
use login for knownUser, paid

caller signedIn { knownUser }
caller member { knownUser, paid }

table Note
  owner: User
  words: text(0 to 20)
  seen: optional time

  can
    read: owner
    edit(words, seen): owner && member

procedure look(id: Note.id)
  fails: "Failed to save the note."
  only: edits Note where { id }

  const found = read Note where { id } pick { words }
  if (found == Nothing) return NotFound
  save found with { seen: now }
  return Done

test "Nobody looks without paying"
  given note: Note, asker: User
  given now = "2030-02-01"
  given !paid(asker)

  const answer = asker asks look(note.id)

  if (asker.id == note.owner)
    expect answer == Refused
    expect note.madeAt == now
`
	got, err := run(t, map[string]string{"x.roleplay": program}, "x.roleplay")
	if err != nil {
		t.Errorf("it gives %v and\n%s", err, got)
	}
	got, _ = run(t, map[string]string{"x.roleplay": changed(t, program, "owner && member", "owner")}, "x.roleplay")
	want := `        given now = "2030-02-01"
        const asker = new User { name: "a" }
        save asker
        const note = new Note { owner: asker.id, words: "a" }
        save note

        given !paid(asker)
        const answer = asker asks look(note.id)
        if (asker.id == note.owner)
          expect answer == Refused
          expect note.madeAt == now
`
	if !strings.Contains(got, want) {
		t.Errorf("it shows\n%s", got)
	}
}

// TestRowsThatFit has a table that few rows fit by chance, and one that none fits.
func TestRowsThatFit(t *testing.T) {
	program := `use memory for read
use login for knownUser

caller signedIn { knownUser }

enum Kind { plain, rare }

table Span
  owner: User
  from: number(0 to 1000000)
  ends: number(0 to 1000000)
  middle: number(0 to 1000000)
  again: number(0 to 1000000)
  kind: Kind
  other: User
  unique(owner)

  always
    from < middle
    middle < ends
    again == from
    kind == Kind.rare
    other == owner
    ends != 7

  can
    read: owner

procedure look(id: Span.id)
  fails: "Failed to read it."

  const found = read Span where { id } pick { ends }
  if (found == Nothing) return NotFound
  return found pick { ends }

test "Its owner sees where it ends"
  given span: Span, asker: User

  const answer = asker asks look(span.id)

  if (asker.id == span.owner)
    expect answer == { ends: span.ends }
    expect span.from < span.ends
`
	if got, err := run(t, map[string]string{"x.roleplay": program}, "x.roleplay"); err != nil {
		t.Errorf("it gives %v and\n%s", err, got)
	}
	got, err := run(t, map[string]string{"x.roleplay": changed(t, program, "middle < ends", "middle < from")}, "x.roleplay")
	if !errors.Is(err, ErrFailed) || !strings.Contains(got, "no row of Span could be made up") {
		t.Errorf("when no row fits, it gives %v and\n%s", err, got)
	}
}
