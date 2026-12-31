package repl

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/signal"
	"regexp"
	"strings"
	"unicode/utf8"

	"golang.org/x/term"
)

const welcome = `Roleplay. Type a line, or a loop such as
  for (n of 1 to 5)
    print "Line " + asText(n)
An empty line ends a block. Ctrl+C stops, Ctrl+D leaves.
`

// Main runs a REPL on this process's own input and output.
func Main() error {
	in := int(os.Stdin.Fd())
	if !term.IsTerminal(in) {
		return Run(&file{lines: bufio.NewReader(os.Stdin)}, os.Stdout)
	}
	// Without this, Ctrl+C between two lines would end the REPL.
	signal.Notify(make(chan os.Signal, 1), os.Interrupt)
	fmt.Print(welcome)
	keys := &keys{in: os.Stdin}
	board := &terminal{keys: keys, in: in, screen: term.NewTerminal(struct {
		io.Reader
		io.Writer
	}{keys, os.Stdout}, "")}
	board.screen.History = &past{leaveOut: keys.refused}
	board.screen.AutoCompleteCallback = keys.watch
	board.screen.SetBracketedPasteMode(true)
	defer board.screen.SetBracketedPasteMode(false)
	return Run(board, os.Stdout)
}

func running() (context.Context, func()) {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	return ctx, stop
}

// file is a keyboard that nobody sits at.
type file struct{ lines *bufio.Reader }

func (f *file) Line(string) (string, bool, error) {
	var line []byte
	long := false
	for {
		part, err := f.lines.ReadSlice('\n')
		// Of a line that is too long the beginning is enough.
		long = long || len(line)+len(part) > mostBytes
		if !long || len(line) == 0 {
			line = append(line, part...)
		}
		if errors.Is(err, bufio.ErrBufferFull) {
			continue
		}
		if long {
			return string(line), true, ErrTooLong
		}
		if errors.Is(err, io.EOF) && len(line) > 0 {
			err = nil
		}
		return strings.TrimRight(string(line), "\r\n"), true, err
	}
}

// A file counts as one paste.
func (f *file) Pasted() (int, int) { return 1, 1 }

func (f *file) Shows() bool { return false }

func (f *file) Running() (context.Context, func()) { return running() }

type terminal struct {
	screen *term.Terminal
	keys   *keys
	in     int
}

func (t *terminal) Line(prompt string) (string, bool, error) {
	before, err := term.MakeRaw(t.in)
	if err != nil {
		return "", false, err
	}
	if wide, high, err := term.GetSize(t.in); err == nil && wide > 0 {
		if err := t.screen.SetSize(wide, high); err != nil {
			return "", false, errors.Join(err, term.Restore(t.in, before))
		}
	}
	t.screen.SetPrompt(prompt)
	line, given, err := t.read()
	return line, given, errors.Join(err, term.Restore(t.in, before))
}

func (t *terminal) read() (string, bool, error) {
	t.keys.begin()
	line, err := t.screen.ReadLine()
	given := errors.Is(err, term.ErrPasteIndicator)
	if given {
		err = nil
	}
	given = given || t.keys.within
	if t.keys.dropped {
		t.keys.dropped, err = false, ErrDropped
	} else if t.keys.tooLong() {
		err = ErrTooLong
	}
	if err == nil && t.keys.odd {
		err = ErrReserved
	}
	line = strings.ReplaceAll(line, string(standIn), string(utf8.RuneError))
	return line, given, err
}

func (t *terminal) Pasted() (int, int) { return t.keys.first, t.keys.last }

func (t *terminal) Shows() bool { return true }

func (t *terminal) Running() (context.Context, func()) { return running() }

// keys hands on what is typed, at most up to one Enter at a time, so that what it noted is about the line being read.
// The terminal would take Ctrl+C for the end, so it gets the keys that empty the line instead. Of a line that is too
// long it gets only the beginning, since the terminal would keep all of a paste.
type keys struct {
	in      io.Reader
	raw     []byte
	waiting []byte
	dropped bool
	// length counts the bytes of this line.
	length int
	// escape is what came since an escape, as long as it could still be a key such as an arrow.
	escape []byte
	// pastes counts them, and enters the Enters of the one that runs.
	pasted         bool
	pastes, enters int
	// first and last are the pastes that this line has something of, or 0. within says that it began in the middle of one.
	first, last int
	within      bool
	// returned says that the last key was the first half of an Enter that has two, as Windows writes it.
	returned bool
	// letter is the beginning of one that has several bytes.
	letter []byte
	// full says that a letter was typed that the terminal left out, since the line has mostTyped already.
	full bool
	// odd says that the line had reserved in it.
	odd bool
}

const (
	ctrlC      = 3
	emptied    = "\x0b\x15\r" // to the end of the line, to its beginning, and Enter
	pasteBegin = "\x1b[200~"
	pasteEnd   = "\x1b[201~"
	// longestKey is more than any key sends. The terminal would wait forever for the end of a longer one.
	longestKey = 16
	// The letter for what can't be read makes the terminal wait forever, so reserved goes there in its place.
	standIn = reserved
)

// begin forgets what was noted about the line before.
func (k *keys) begin() {
	k.length, k.first, k.last, k.within, k.full, k.odd = 0, 0, 0, false, false, false
}

var marks = regexp.MustCompile("\x1b\\[20[01]~")

func (k *keys) Read(into []byte) (int, error) {
	for len(k.waiting) == 0 {
		if len(k.raw) == 0 {
			typed := make([]byte, 256)
			n, err := k.in.Read(typed)
			if err != nil {
				return 0, err
			}
			k.raw = typed[:n]
		}
		k.line()
	}
	n := copy(into, k.waiting)
	k.waiting = k.waiting[n:]
	return n, nil
}

// line hands on the raw bytes, and stops behind an Enter.
func (k *keys) line() {
	for len(k.raw) > 0 {
		key := k.raw[0]
		if len(k.escape) > 0 && (key < ' ' || len(k.escape) == longestKey) {
			k.text()
		}
		k.raw = k.raw[1:]
		second := k.returned && key == '\n'
		k.returned = key == '\r'
		if second {
			continue
		}
		if key == ctrlC {
			// What was typed before it is dropped too, so it needs no handing on. Only where a paste begins and ends has
			// to be known to the terminal as well.
			k.waiting = append(bytes.Join(marks.FindAll(k.waiting, -1), nil), emptied...)
			k.dropped, k.letter, k.escape = true, nil, nil
			k.mark()
			return
		}
		if key == '\r' || key == '\n' {
			k.noHalf()
			k.mark()
			k.waiting = append(k.waiting, key)
			k.enters++
			return
		}
		if key == pasteEnd[0] || len(k.escape) > 0 {
			k.escape = append(k.escape, key)
			if key == '~' || key >= 'a' && key <= 'z' || key >= 'A' && key <= 'Z' {
				k.special()
			}
			continue
		}
		k.hand([]byte{key})
	}
}

// special hands on a key such as an arrow. In a paste there are none, only the end of it.
func (k *keys) special() {
	is := string(k.escape)
	if is == pasteEnd || is == pasteBegin && !k.pasted {
		k.noHalf()
		k.waiting, k.pasted, k.escape = append(k.waiting, is...), is == pasteBegin, nil
		if k.pasted {
			k.pastes, k.enters = k.pastes+1, 0
		}
		return
	}
	if k.pasted {
		k.text()
		return
	}
	// It adds nothing to the line, so it isn't counted, and a half of it would make the terminal wait.
	k.waiting, k.escape = append(k.waiting, k.escape...), nil
}

// text hands on what stands behind an escape that begins no key, without the escape.
func (k *keys) text() {
	k.hand(k.escape[1:])
	k.escape = nil
}

// hand hands on what stands in the line, one whole letter at a time.
func (k *keys) hand(typed []byte) {
	if len(typed) == 0 {
		return
	}
	k.within = k.within || k.pasted && k.length == 0 && k.enters > 0
	k.mark()
	for _, key := range typed {
		k.letter = append(k.letter, key)
		for len(k.letter) > 0 && utf8.FullRune(k.letter) {
			k.whole()
		}
	}
}

func (k *keys) tooLong() bool { return k.length > mostBytes || k.full }

func (k *keys) refused() bool { return k.dropped || k.odd || k.tooLong() }

// mark notes that the line has something of the paste that runs.
func (k *keys) mark() {
	if !k.pasted {
		return
	}
	k.last = k.pastes
	if k.first == 0 {
		k.first = k.pastes
	}
}

func (k *keys) whole() {
	letter, size := utf8.DecodeRune(k.letter)
	k.letter = k.letter[size:]
	k.odd = k.odd || letter == reserved
	if letter == utf8.RuneError {
		letter = standIn
	}
	if k.length < mostBytes {
		k.waiting = utf8.AppendRune(k.waiting, letter)
	}
	k.length += size
}

// noHalf ends a letter of which not all bytes came.
func (k *keys) noHalf() {
	for len(k.letter) > 0 {
		k.whole()
	}
}

// watch hears of each key that is typed, before the terminal takes it.
func (k *keys) watch(line string, _ int, key rune) (string, int, bool) {
	k.full = k.full || key >= ' ' && utf8.ValidRune(key) && utf8.RuneCountInString(line) >= mostTyped
	return "", 0, false
}

// past holds the lines typed before, for the arrow keys.
type past struct {
	lines []string
	// leaveOut says that the line just entered didn't count.
	leaveOut func() bool
}

const remembered = 500

func (p *past) Add(line string) {
	if p.leaveOut() || strings.TrimSpace(line) == "" || len(p.lines) > 0 && p.lines[len(p.lines)-1] == line {
		return
	}
	p.lines = append(p.lines, line)
	p.lines = p.lines[max(0, len(p.lines)-remembered):]
}

func (p *past) Len() int { return len(p.lines) }

func (p *past) At(back int) string { return p.lines[len(p.lines)-1-back] }
