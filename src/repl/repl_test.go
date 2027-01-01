package repl

import (
	"bufio"
	"context"
	"errors"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"testing/iotest"
	"unicode/utf8"

	"golang.org/x/term"
)

// typed is one thing that comes from the keyboard. Given says that it was pasted.
type typed struct {
	line  string
	given bool
	err   error
	// first and last are the pastes it has something of.
	first, last int
}

// script is a keyboard that plays what a test hands it, and keeps the prompts it was shown.
type script struct {
	lines   []typed
	prompts []string
	now     typed
	// stopped says that Ctrl+C is pressed as soon as something runs.
	stopped bool
}

func (s *script) Line(prompt string) (string, bool, error) {
	s.prompts = append(s.prompts, prompt)
	if len(s.lines) == 0 {
		return "", false, io.EOF
	}
	next := s.lines[0]
	s.lines = s.lines[1:]
	s.now = next
	return next.line, next.given, next.err
}

func (s *script) Pasted() (int, int) { return s.now.first, s.now.last }

func (s *script) Shows() bool { return true }

func (s *script) Running() (context.Context, func()) {
	ctx, stop := context.WithCancel(context.Background())
	if s.stopped {
		stop()
	}
	return ctx, stop
}

func play(t *testing.T, keyboard *script) string {
	t.Helper()
	var out strings.Builder
	if err := Run(keyboard, &out); err != nil {
		t.Fatal(err)
	}
	return out.String()
}

func byHand(lines ...string) *script {
	keyboard := &script{}
	for _, line := range lines {
		keyboard.lines = append(keyboard.lines, typed{line: line})
	}
	return keyboard
}

func same(t *testing.T, got, want string) {
	t.Helper()
	if got != want {
		t.Errorf("got:\n%s\nwant:\n%s", got, want)
	}
}

func TestTypedBlocksMoveInByThemselves(t *testing.T) {
	keyboard := byHand("for (n of 1 to 2)", "for (m of 1 to 2)", "print n * m", "", `print "-"`, "", "7")
	same(t, play(t, keyboard), "1\n2\n-\n2\n4\n-\n7\n")
	same(t, strings.Join(keyboard.prompts, "|"), "> |.   |.     |.     |.   |.   |> |> ")
}

func TestPastedBlocksRunAtTheNextLineFurtherOut(t *testing.T) {
	keyboard := &script{}
	for _, line := range []string{"for (n of 1 to 2)", "  print n", "", "  print n * 10", "7"} {
		keyboard.lines = append(keyboard.lines, typed{line: line, given: true})
	}
	same(t, play(t, keyboard), "1\n10\n2\n20\n7\n")
}

func TestACaseThatFailsIsShown(t *testing.T) {
	keyboard := &script{}
	for _, line := range []string{"function double(n: number(0 to 9))", "  if (n == 7) return 0", "  return n + n", "", `test "Twice as much"`, "  given n: number(0 to 9)", "  expect double(n) == (", "    n * 2", "  )", "7"} {
		keyboard.lines = append(keyboard.lines, typed{line: line, given: true})
	}
	got := play(t, keyboard)
	if _, shown, _ := strings.Cut(got, "as little as it needs:\n"); shown != "test \"Twice as much\"\n  const n = 7\n\n  expect double(n) == (\n    n * 2\n  )\n7\n" {
		t.Errorf("got:\n%s", got)
	}
}

func TestADroppedEntryLeavesNothingBehind(t *testing.T) {
	keyboard := byHand("for (n of 1 to 2)", "print n")
	keyboard.lines = append(keyboard.lines, typed{err: ErrDropped}, typed{line: "7"})
	same(t, play(t, keyboard), "7\n")
}

func TestAStoppedRunLeavesTheNamesOfBefore(t *testing.T) {
	keyboard := byHand("const x = 1", "x")
	keyboard.stopped = true
	same(t, play(t, keyboard), "stopped\n  ^ nothing is called x\n")
}

func TestAStoppedRunTakesTheRestOfItsPasteAlong(t *testing.T) {
	keyboard := &script{stopped: true}
	for _, line := range []string{"for (n of 1 to 2)", "  print n", "7", "8"} {
		keyboard.lines = append(keyboard.lines, typed{line: line, given: true, first: 1, last: 1})
	}
	// The entry of the first paste is stopped as the second begins, and that one still runs, up to its own stop.
	for _, line := range []string{"for (n of 1 to 2)", "  print n"} {
		keyboard.lines = append(keyboard.lines, typed{line: line, given: true, first: 2, last: 2})
	}
	keyboard.lines = append(keyboard.lines, typed{line: "const print = 1", given: true, first: 3, last: 3}, typed{line: "const print = 1", given: true, first: 3, last: 3})
	twice := "        ^ print is a word of the language, so it can't be a name\n"
	same(t, play(t, keyboard), "stopped\nstopped\n"+twice+twice)
}

func TestALineThatWasRefusedDoesntCountForItsPaste(t *testing.T) {
	keyboard := &script{stopped: true, lines: []typed{
		{line: "for (n of 1 to 2)", given: true, first: 1, last: 1},
		{line: "  print n", given: true, first: 1, last: 1},
		{line: "  print )", given: true, first: 2, last: 2},
		{line: "const print = 1", given: true, first: 2, last: 2},
	}}
	same(t, play(t, keyboard), "    print )\n          ^ \")\" can't stand here\nstopped\n        ^ print is a word of the language, so it can't be a name\n")
}

func TestAFileSaysWhereItIsNoText(t *testing.T) {
	var out strings.Builder
	text := "for (n of 1 to 2)\n  print \"ä\uFFFD\xff\"\n  print n\n"
	if err := Run(&file{lines: bufio.NewReader(strings.NewReader(text))}, &out); err != nil {
		t.Fatal(err)
	}
	same(t, out.String(), "    print \"ä\uFFFD\xff\"\n             ^ this isn't text in UTF-8\n1\n2\n")
}

func TestAMistakeInABlockKeepsTheLinesBefore(t *testing.T) {
	same(t, play(t, byHand("for (n of 1 to 2)", "print )", "print n", "")), "    print )\n          ^ \")\" can't stand here\n1\n2\n")
}

func TestAFileSeesTheLineOfItsMistake(t *testing.T) {
	var out strings.Builder
	if err := Run(&file{lines: bufio.NewReader(strings.NewReader("1 + 1\nconst print = 1\n2"))}, &out); err != nil {
		t.Fatal(err)
	}
	same(t, out.String(), "2\n  const print = 1\n        ^ print is a word of the language, so it can't be a name\n2\n")
}

func TestAnEntryThatIsTooLongIsDroppedWithAllBehindIt(t *testing.T) {
	for name, text := range map[string]string{
		"lines":                "for (n of 1 to 2)\n" + strings.Repeat("  print n\n", 2000) + "7\n",
		"in brackets":          "print (\n" + strings.Repeat("1 +\n", 600) + "7\n7\n)\n",
		"spaces":               "for (n of 1 to 2)\n  print n\n" + strings.Repeat(" ", 100_000) + "x\n  print n\n7\n",
		"letters of two bytes": "\"" + strings.Repeat("ä", 40_000) + "\"\n7\n",
		"brackets of one line": "print (1 +" + strings.Repeat(" ", 100_000) + "\n7)\n7\n",
		"bytes":                "\"" + strings.Repeat("a", 10_000_000) + "\"\n7\n",
	} {
		t.Run(name, func(t *testing.T) {
			var out strings.Builder
			if err := Run(&file{lines: bufio.NewReader(strings.NewReader(text))}, &out); err != nil {
				t.Fatal(err)
			}
			same(t, out.String(), tooLong+"\n")
		})
	}
}

func TestWhatIsTypedAfterAnEntryThatWasTooLongRuns(t *testing.T) {
	keyboard := &script{lines: []typed{
		{err: ErrTooLong, first: 1, last: 1},
		{err: ErrTooLong, first: 1, last: 1},
		{line: "4", given: true, first: 1, last: 1},
		{line: "5", first: 1, last: 2},
		{line: "6", given: true, first: 2, last: 2},
		{line: "7", given: true, first: 3, last: 3},
		{line: "8"},
	}}
	same(t, play(t, keyboard), tooLong+"\n"+"7\n8\n")
}

// Each file of testdata has entries, and below each the lines it shows, with "= " in front.
func TestEntries(t *testing.T) {
	files, err := filepath.Glob("testdata/*.txt")
	if err != nil || len(files) == 0 {
		t.Fatal("no entries to test", err)
	}
	for _, file := range files {
		t.Run(filepath.Base(file), func(t *testing.T) { entries(t, file) })
	}
}

func entries(t *testing.T, file string) {
	text, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	keyboard := &script{}
	var want []string
	for _, line := range strings.Split(strings.TrimSpace(string(text)), "\n") {
		if shows, ours := strings.CutPrefix(line, "= "); ours {
			want = append(want, shows)
			continue
		}
		// An empty line is typed, so it ends a block.
		keyboard.lines = append(keyboard.lines, typed{line: line, given: line != ""})
	}
	got := strings.Split(strings.TrimSuffix(play(t, keyboard), "\n"), "\n")
	for i := range max(len(got), len(want)) {
		if i >= len(got) || i >= len(want) || got[i] != want[i] {
			t.Fatalf("line %d of what is shown differs\ngot:\n%s\nwant:\n%s", i+1, strings.Join(got[min(i, len(got)):], "\n"), strings.Join(want[min(i, len(want)):], "\n"))
		}
	}
}

// entered is one line as the terminal gives it.
type entered struct {
	line        string
	given       bool
	long        bool
	first, last int
}

// board is a terminal without a screen.
type board struct{ *terminal }

func newBoard(in io.Reader) board {
	k := &keys{in: in}
	screen := term.NewTerminal(struct {
		io.Reader
		io.Writer
	}{k, io.Discard}, "")
	screen.History = &past{leaveOut: k.refused}
	screen.AutoCompleteCallback = k.watch
	return board{&terminal{keys: k, screen: screen}}
}

// Line hands an error on as the real terminal does.
func (b board) Line(string) (string, bool, error) {
	line, given, err := b.read()
	return line, given, errors.Join(err, nil)
}

func enter(in io.Reader) (read []entered) {
	b := newBoard(in)
	for {
		line, given, err := b.read()
		if err != nil && !errors.Is(err, ErrTooLong) {
			return read
		}
		first, last := b.Pasted()
		read = append(read, entered{line, given, err != nil, first, last})
	}
}

// waits says so when somebody reads on though an Enter came already, instead of ending.
type waits struct {
	io.Reader
	t *testing.T
}

func (w waits) Read(into []byte) (int, error) {
	n, err := w.Reader.Read(into)
	if err != nil {
		w.t.Error("it waits for one more key")
	}
	return n, err
}

func TestAnEnterIsEnough(t *testing.T) {
	for _, line := range []string{"\uFFFD", "a\xff", "\xc3", "\x1b[1", pasteBegin + "\uFFFD" + pasteEnd, "ä"} {
		if _, _, err := newBoard(waits{strings.NewReader(line + "\r"), t}).read(); err != nil {
			t.Error(line, err)
		}
	}
}

func TestAKeyIsNeverCutInHalf(t *testing.T) {
	for more := range 5 {
		text := pasteBegin + strings.Repeat("a", mostBytes-more) + pasteEnd + "\x1b[D\x1b[1;3C\r"
		if _, _, err := newBoard(waits{strings.NewReader(text), t}).read(); err != nil {
			t.Error(more, err)
		}
	}
}

func TestAFileRunsWhatIsWholeBeforeALineThatIsTooLong(t *testing.T) {
	var out strings.Builder
	text := "for (n of 1 to 2)\n  print n\n1" + strings.Repeat(" ", 100_000) + "\n"
	if err := Run(&file{lines: bufio.NewReader(strings.NewReader(text))}, &out); err != nil {
		t.Fatal(err)
	}
	same(t, out.String(), "1\n2\n"+tooLong+"\n")
}

func TestATerminalKeepsAPasteApartFromWhatIsTyped(t *testing.T) {
	const loop = "for (n of 1 to 2)\r  print n\r"
	long := "1" + strings.Repeat(" ", 100_000) + "\r"
	for name, test := range map[string]struct{ in, want string }{
		"the last line has no Enter":               {pasteBegin + loop + "print 7" + pasteEnd + "\r", "1\n2\n7\n"},
		"it ends inside":                           {pasteBegin + loop + "  print 7" + pasteEnd + "\r\r", "1\n7\n2\n7\n"},
		"a part of a line":                         {"for (n of 1 to 2)\rprint " + pasteBegin + "n * 2" + pasteEnd + "\r\r", "2\n4\n"},
		"a line at its place":                      {"for (n of 1 to 2)\r" + pasteBegin + "print n * 2" + pasteEnd + "\r\r", "2\n4\n"},
		"too long, and one more behind":            {pasteBegin + long + "print 7" + pasteEnd + pasteBegin + " + 1\r8\r" + pasteEnd + "9\r", tooLong + "\n" + "9\n"},
		"whole, and too long behind":               {pasteBegin + loop + long + "7\r" + pasteEnd + "9\r", "1\n2\n" + tooLong + "\n" + "9\n"},
		"too long, and a gap behind":               {pasteBegin + long + "\r7\r" + pasteEnd + "9\r", tooLong + "\n" + "9\n"},
		"typed for too long":                       {"1" + strings.Repeat(" ", 4095) + "+ 1\r9\r", tooLong + "\n" + "9\n"},
		"typed, and some of it deleted":            {"1" + strings.Repeat(" ", 4095) + "+ 1\x7f\x7f\r9\r", tooLong + "\n" + "9\n"},
		"typed behind a paste that is long enough": {pasteBegin + "1" + strings.Repeat(" ", 4095) + pasteEnd + "+ 1\r9\r", tooLong + "\n" + "9\n"},
		"typed behind a longer paste":              {pasteBegin + "1" + strings.Repeat(" ", 9000) + pasteEnd + "+ 1\r9\r", tooLong + "\n" + "9\n"},
		"a longer paste alone":                     {pasteBegin + "1" + strings.Repeat(" ", 9000) + "+ 1" + pasteEnd + "\r9\r", "2\n9\n"},
		"dropped in half a letter":                 {"1\xc3\x037\r9\r", "7\n9\n"},
		"dropped in half a key":                    {"1\x1b[\x037\r9\r", "7\n9\n"},
		"the reserved letter":                      {pasteBegin + "for (n of 1 to 2)\r  print \"\U0010FFFF\"\r7\r" + pasteEnd + "9\r", isReserved + "\n9\n"},
		"the reserved letter from before":          {"8\r\"\U0010FFFF\"\r\x1b[A\r", "8\n" + isReserved + "\n8\n"},
		"the reserved letter behind a loop":        {pasteBegin + loop + "\"\U0010FFFF\"\r7\r" + pasteEnd + "9\r", "1\n2\n" + isReserved + "\n9\n"},
		"dropped in the middle of a paste":         {pasteBegin + "for (n of 1 to 2)\r  print\x03 n\r7\r8" + pasteEnd + "\r9\r", "9\n"},
		"dropped between two lines of a paste":     {pasteBegin + "for (n of 1 to 2)\r\x03  print n\r7\r" + pasteEnd + "9\r", "9\n"},
		"a letter deleted":                         {"\"a\uFFFD\x7fb\"\r\"a\uFFFDb\x1b[D\x7fc\x1b[C\"\r\x1b[A\r", "ab\nacb\nacb\n"},
		"as long as it goes":                       {"\"" + strings.Repeat("\uFFFD", 4094) + "\"\r", strings.Repeat("\uFFFD", 4094) + "\n"},
		"a letter from the line before":            {"\"\uFFFD\"\r\x1b[A\r", "\uFFFD\n\uFFFD\n"},
		"one more than that":                       {"\"" + strings.Repeat("\uFFFD", 4094) + "\" \r", tooLong + "\n"},
		"dropped at the end of a paste":            {"for (n of 1 to 2)\r" + pasteBegin + "7" + pasteEnd + "\x03for (n of 1 to 2)\rprint n\r\r", "1\n2\n"},
		"dropped at the beginning of a paste":      {pasteBegin + "\x03" + pasteEnd + "for (n of 1 to 2)\rprint n\r\r", "1\n2\n"},
		"dropped with a whole paste before it":     {"1 + " + pasteBegin + "2" + pasteEnd + "\x03" + pasteBegin + "3" + pasteEnd + "\r", "3\n"},
		"what no letter is":                        {"\"a\uFFFDb\"\r\"\xffb\"\r\"\xc3\"\r9\r", "a\uFFFDb\n\uFFFDb\n\uFFFD\n9\n"},
		"typed as far as it goes":                  {"1" + strings.Repeat(" ", 4092) + "+ 1\r9\r", "2\n9\n"},
	} {
		t.Run(name, func(t *testing.T) {
			for _, in := range []io.Reader{strings.NewReader(test.in), iotest.OneByteReader(strings.NewReader(test.in))} {
				var out strings.Builder
				if err := Run(newBoard(in), &out); err != nil {
					t.Fatal(err)
				}
				same(t, out.String(), test.want)
			}
		})
	}
}

func TestATerminalKeepsOnlyTheBeginningOfALongPaste(t *testing.T) {
	for name, junk := range map[string]string{
		"letters":              strings.Repeat("a", 2_000_000),
		"letters of two bytes": "a" + strings.Repeat("ä", 200_000),
		"escapes":              strings.Repeat("\x1b[20x", 200_000),
		"starts of an end":     strings.Repeat("\x1b\x1b[201", 200_000),
	} {
		t.Run(name, func(t *testing.T) {
			whole := pasteBegin + junk + "\rlast" + pasteEnd + "\rnext\r"
			for _, in := range []io.Reader{strings.NewReader(whole), iotest.OneByteReader(strings.NewReader(whole))} {
				read := enter(in)
				if len(read) != 3 || len(read[0].line) > mostBytes+3 || !utf8.ValidString(read[0].line) || !read[0].long {
					t.Fatal(len(read), len(read[0].line), read[0].long)
				}
				if read[1] != (entered{"last", true, false, 1, 1}) || read[2] != (entered{line: "next"}) {
					t.Fatal(read[1:])
				}
			}
		})
	}
}

func TestEachLineOfAPasteIsCountedAlone(t *testing.T) {
	near := strings.Repeat("a", mostBytes)
	want := []entered{{near, true, false, 1, 1}, {near, true, false, 1, 1}}
	if read := enter(strings.NewReader(pasteBegin + near + "\r" + near + "\r" + pasteEnd)); !slices.Equal(read, want) {
		t.Fatal(len(read), read[0].long, read[0].given)
	}
}

func TestAnEnterOfTwoKeysIsOne(t *testing.T) {
	want := []entered{{line: "for"}, {}, {line: "  print"}}
	for _, in := range []io.Reader{strings.NewReader("for\r\n\r\n  print\r\n"), iotest.OneByteReader(strings.NewReader("for\r\n\n  print\r\n"))} {
		if read := enter(in); !slices.Equal(read, want) {
			t.Error(read)
		}
	}
}

// The terminal waits for the end of a key, and would never stop when its memory for one is full.
func TestAnEscapeWithoutAnEndIsLeftOut(t *testing.T) {
	digits := strings.Repeat("1", 1000)
	want := []entered{{line: "[" + digits}, {"[A7", false, false, 1, 1}, {line: "67"}}
	if read := enter(strings.NewReader("\x1b[" + digits + "\r" + pasteBegin + "\x1b[A7" + pasteEnd + "\r7\x1b[D6\r")); !slices.Equal(read, want) {
		t.Error(read)
	}
}
