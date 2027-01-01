// Package repl reads what is typed, one entry after the other, and shows what comes out.
package repl

import (
	"context"
	"errors"
	"fmt"
	"io"
	"strings"

	"github.com/whaaaley/roleplay/src/checker"
	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/reader"
	"github.com/whaaaley/roleplay/src/runner"
	"github.com/whaaaley/roleplay/src/tree"
	"github.com/whaaaley/roleplay/src/words"
)

// ErrDropped is what a keyboard gives when somebody drops the line they were typing, with Ctrl+C.
var ErrDropped = errors.New("dropped")

// ErrTooLong is what a keyboard gives for a line of more than mostBytes, or mostTyped, with only the beginning of it.
var ErrTooLong = errors.New("too long")

// reserved is a letter that Unicode keeps for programs, so no text has it. The terminal needs it for itself.
const reserved = '\U0010FFFF'

// ErrReserved is what a terminal gives for a line with that letter.
var ErrReserved = errors.New("reserved")

var (
	tooLong    = fmt.Sprintf("this is too long, so it was dropped, with all that is pasted behind it. One entry has at most %d lines and %d bytes, and a line typed by hand %d letters", mostLines, mostBytes, mostTyped)
	isReserved = fmt.Sprintf("the letter %U can't be typed here, so this was dropped, with all that is pasted behind it", reserved)
)

// refusal says what a keyboard has against a line, or nothing when it is another error.
func refusal(err error) string {
	if errors.Is(err, ErrTooLong) {
		return tooLong
	}
	if errors.Is(err, ErrReserved) {
		return isReserved
	}
	return ""
}

// Keyboard is where the lines come from.
type Keyboard interface {
	// Line gives the next line. Given says that it came as a whole, from a paste or a file, with its own spaces.
	Line(prompt string) (line string, given bool, err error)
	// Running gives a context that ends when somebody presses Ctrl+C, and what to call afterwards.
	Running() (context.Context, func())
	// Pasted gives the numbers of the first and the last paste that the line has something of, or 0. A file is one paste.
	Pasted() (first, last int)
	// Shows says whether what was typed stands on the screen.
	Shows() bool
}

type repl struct {
	keyboard Keyboard
	out      io.Writer
	table    []tree.Row
	checker  *checker.Checker
	runner   *runner.Runner
	entry    []string
	indent   int
	// size is how many bytes the entry has. skipping is the paste with an entry that was too long, or 0.
	size     int
	skipping int
	// from is the paste that the last line of the entry has something of, or 0.
	from int
}

// One entry has at most this many lines and bytes. It is read again with each line, so this also limits that work.
const (
	mostLines = 500
	mostBytes = 64 << 10
	// mostTyped is how many letters of a line can be typed by hand.
	mostTyped = 4096
)

// paper is the one tool of a REPL.
type paper struct{ out io.Writer }

func (p paper) Print(text string) error {
	_, err := fmt.Fprintln(p.out, text)
	return err
}

// Run goes on until the lines end.
func Run(keyboard Keyboard, out io.Writer) error {
	table := append(words.Table(), words.Print())
	r := &repl{keyboard: keyboard, out: out, table: table, checker: checker.New(table, true), runner: runner.New(paper{out})}
	for {
		prompt := "> "
		if len(r.entry) > 0 {
			prompt = ". " + strings.Repeat(" ", r.indent)
		}
		line, given, err := keyboard.Line(prompt)
		if errors.Is(err, ErrDropped) {
			r.drop()
			_, r.skipping = keyboard.Pasted()
			continue
		}
		if errors.Is(err, io.EOF) {
			return r.finish()
		}
		if says := refusal(err); says != "" {
			// It can stand behind an entry that is whole.
			if err := r.before(line, given); err != nil {
				return err
			}
			if err := r.refuse(says); err != nil {
				return err
			}
			continue
		}
		if err != nil {
			return err
		}
		if err := r.take(line, given); err != nil {
			return err
		}
	}
}

// take adds a line to the entry, and runs the entry when it is whole.
func (r *repl) take(line string, given bool) error {
	if r.left() {
		return nil
	}
	r.skipping = 0
	if strings.TrimSpace(line) == "" {
		if given || len(r.entry) == 0 {
			return nil
		}
		// An empty line goes one block out, and from the last one the entry runs.
		r.indent -= 2
		if r.indent > 0 {
			return nil
		}
		return r.finish()
	}
	own := strings.HasPrefix(line, " ")
	if err := r.before(line, given); err != nil {
		return err
	}
	if r.left() {
		// Somebody stopped what ran before this line, and it is from the same paste.
		return nil
	}
	if !given && !own {
		line = strings.Repeat(" ", r.indent) + line
	}
	r.size += len(line) + 1
	if len(r.entry) == mostLines || r.size > mostBytes {
		return r.refuse(tooLong)
	}
	r.entry = append(r.entry, line)
	file, mistake := reader.Read(strings.Join(r.entry, "\n"), r.table)
	if mistake != nil && !file.Open {
		// Only the line that was just added can be wrong, so what stood before it stays.
		err := r.complain(mistake)
		r.entry = r.entry[:len(r.entry)-1]
		r.size -= len(line) + 1
		return err
	}
	_, r.from = r.keyboard.Pasted()
	if file.Brackets {
		return nil
	}
	r.indent = len(line) - len(strings.TrimLeft(line, " "))
	if file.Open {
		r.indent += 2
	}
	if r.indent == 0 {
		return r.finish()
	}
	return nil
}

func (r *repl) look() reader.File {
	file, _ := reader.Read(strings.Join(r.entry, "\n"), r.table)
	return file
}

// refuse drops the entry, and all that is pasted behind it, since nobody can tell where the entry ends.
func (r *repl) refuse(says string) error {
	r.drop()
	if r.left() {
		return nil
	}
	_, r.skipping = r.keyboard.Pasted()
	_, err := fmt.Fprintln(r.out, says)
	return err
}

// left says whether this line belongs to a paste that is left out. What was pasted into the same line goes with it.
func (r *repl) left() bool {
	first, last := r.keyboard.Pasted()
	if r.skipping == 0 || r.skipping != first {
		return false
	}
	r.skipping = last
	return true
}

// before runs the entry when this line, which was pasted, doesn't belong to it any more.
func (r *repl) before(line string, given bool) error {
	if given && line != "" && !strings.HasPrefix(line, " ") && len(r.entry) > 0 && !r.look().Brackets {
		return r.finish()
	}
	return nil
}

// drop forgets the lines of the entry.
func (r *repl) drop() { r.entry, r.indent, r.size, r.from = nil, 0, 0, 0 }

// finish runs the entry and begins a new one.
func (r *repl) finish() error {
	defer r.drop()
	file, mistake := reader.Read(strings.Join(r.entry, "\n"), r.table)
	if mistake != nil {
		return r.complain(mistake)
	}
	steps, keep, mistake := r.checker.Check(file.Lines)
	if mistake != nil {
		return r.complain(mistake)
	}
	return r.run(steps, keep)
}

func (r *repl) run(steps []program.Step, keep func()) error {
	ctx, done := r.keyboard.Running()
	defer done()
	err := r.runner.Run(ctx, steps)
	if err == nil {
		keep()
	}
	r.runner.Keep(r.checker.Live())
	if errors.Is(err, context.Canceled) {
		r.skipping = r.from
		_, err = fmt.Fprintln(r.out, "stopped")
		return err
	}
	var failed runner.Failed
	if errors.As(err, &failed) {
		says := failed.Says
		if failed.Case != nil {
			says += "\n" + strings.Join(failed.Case.Show(r.entry), "\n")
		}
		_, err = fmt.Fprintln(r.out, says)
		return err
	}
	return err
}

// complain points at the place of a mistake. The line itself is still above when it is the only one and was typed.
func (r *repl) complain(mistake *tree.Mistake) error {
	place := mistake.Place
	if len(r.entry) > 1 || !r.keyboard.Shows() {
		if _, err := fmt.Fprintf(r.out, "  %s\n", strings.ReplaceAll(r.entry[place.Line-1], "\t", " ")); err != nil {
			return err
		}
	}
	_, err := fmt.Fprintf(r.out, "%s^ %s\n", strings.Repeat(" ", place.Column+1), mistake.Says)
	return err
}
