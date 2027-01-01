package repl

import (
	"bufio"
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/signal"

	"golang.org/x/term"
)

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
