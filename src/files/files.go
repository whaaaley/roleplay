// Package files reads programs from files and runs their tests.
package files

import (
	"context"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"strings"

	"github.com/whaaaley/roleplay/src/checker"
	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/reader"
	"github.com/whaaaley/roleplay/src/runner"
	"github.com/whaaaley/roleplay/src/tree"
	"github.com/whaaaley/roleplay/src/words"
)

// ending is how the name of a program ends.
const ending = ".roleplay"

// ErrFailed says that a program doesn't compile or that a test failed. What was wrong has been written out already.
var ErrFailed = errors.New("not all is right")

// Test checks these files, and all those in these folders, and runs their tests.
func Test(ctx context.Context, out io.Writer, paths []string) error {
	files, err := find(paths)
	if err != nil {
		return err
	}
	passed, failed := 0, 0
	for _, file := range files {
		text, err := os.ReadFile(file)
		if err != nil {
			return err
		}
		if _, err := fmt.Fprintln(out, file); err != nil {
			return err
		}
		tests, mistake := check(string(text))
		if mistake != nil {
			failed++
			if err := show(out, string(text), mistake); err != nil {
				return err
			}
			continue
		}
		// Each has a runner of its own, so nothing of one test is there in the next.
		for _, test := range tests {
			err := runner.New(paper{out}).Run(ctx, []program.Step{test})
			var wrong runner.Failed
			if errors.As(err, &wrong) {
				failed++
				if _, err := fmt.Fprintf(out, "  %s\n", strings.ReplaceAll(wrong.Says, "\n", "\n  ")); err != nil {
					return err
				}
				continue
			}
			if err != nil {
				return err
			}
			passed++
		}
	}
	if _, err := fmt.Fprintf(out, "%d passed, %d failed\n", passed, failed); err != nil {
		return err
	}
	if failed > 0 {
		return ErrFailed
	}
	if passed == 0 {
		return errors.New("there is no test in these files")
	}
	return nil
}

// find gives the programs at these paths. Of a folder it takes all, also those further in.
func find(paths []string) ([]string, error) {
	var files []string
	for _, path := range paths {
		before := len(files)
		err := filepath.WalkDir(path, func(at string, entry fs.DirEntry, err error) error {
			if err != nil {
				return err
			}
			if !entry.IsDir() && strings.HasSuffix(at, ending) {
				files = append(files, at)
			}
			return nil
		})
		if err != nil {
			return nil, err
		}
		if len(files) == before {
			return nil, fmt.Errorf("%s has no file that ends in %s", path, ending)
		}
	}
	return files, nil
}

func check(text string) ([]program.Step, *tree.Mistake) {
	table := words.Table()
	file, mistake := reader.Read(text, table)
	if mistake != nil {
		return nil, mistake
	}
	return checker.New(table, false).File(file.Lines)
}

// show writes the line with the mistake, and below it what is wrong there.
func show(out io.Writer, text string, mistake *tree.Mistake) error {
	at, line := mistake.Place, ""
	if lines := strings.Split(text, "\n"); at.Line <= len(lines) {
		line = strings.ReplaceAll(lines[at.Line-1], "\t", " ")
	}
	_, err := fmt.Fprintf(out, "  line %d\n  %s\n  %s^ %s\n", at.Line, line, strings.Repeat(" ", at.Column-1), mistake.Says)
	return err
}

// paper is where the runner writes what it shows.
type paper struct{ io.Writer }

func (p paper) Print(text string) error {
	_, err := fmt.Fprintf(p, "  %s\n", text)
	return err
}
