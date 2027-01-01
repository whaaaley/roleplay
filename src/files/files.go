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
	"slices"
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

// Test checks programs and runs their tests. A file is a program of its own, and a folder is one with all the files in it, also those further in.
func Test(ctx context.Context, out io.Writer, paths []string) error {
	// All paths are looked at first, so that a wrong one is known before anything runs.
	programs := make([][]string, len(paths))
	for i, path := range paths {
		files, err := find(path)
		if err != nil {
			return err
		}
		programs[i] = files
	}
	all := &result{out: out}
	for _, program := range programs {
		if err := all.test(ctx, program); err != nil {
			return err
		}
	}
	if _, err := fmt.Fprintf(out, "%d passed, %d failed\n", all.passed, all.failed); err != nil {
		return err
	}
	if all.failed > 0 {
		return ErrFailed
	}
	if all.passed == 0 {
		return errors.New("there is no test in these files")
	}
	return nil
}

// result counts what came out so far.
type result struct {
	out            io.Writer
	passed, failed int
}

// test runs the tests of one program.
func (r *result) test(ctx context.Context, paths []string) error {
	texts := make([]string, len(paths))
	for i, path := range paths {
		text, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		texts[i] = string(text)
	}
	tests, at, mistake := check(paths, texts)
	if mistake != nil {
		r.failed++
		if _, err := fmt.Fprintln(r.out, paths[at]); err != nil {
			return err
		}
		return show(r.out, texts[at], mistake)
	}
	for i, path := range paths {
		if len(tests[i]) == 0 {
			continue
		}
		if _, err := fmt.Fprintln(r.out, path); err != nil {
			return err
		}
		for _, test := range tests[i] {
			if err := r.runs(ctx, test); err != nil {
				return err
			}
		}
	}
	return nil
}

// runs does one test. It has a runner of its own, so nothing of it is there in the next.
func (r *result) runs(ctx context.Context, test program.Step) error {
	err := runner.New(paper{r.out}).Run(ctx, []program.Step{test})
	var wrong runner.Failed
	if errors.As(err, &wrong) {
		r.failed++
		_, err := fmt.Fprintf(r.out, "  %s\n", strings.ReplaceAll(wrong.Says, "\n", "\n  "))
		return err
	}
	if err != nil {
		return err
	}
	r.passed++
	return nil
}

// find gives the files of the program at this path.
func find(path string) ([]string, error) {
	var files []string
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
	if len(files) == 0 {
		return nil, fmt.Errorf("%s has no file that ends in %s", path, ending)
	}
	names := map[string]string{}
	for _, file := range files {
		if other := names[named(file)]; other != "" {
			return nil, fmt.Errorf("%s and %s have the same name, and a program has each name once", other, file)
		}
		names[named(file)] = file
	}
	return files, nil
}

// named gives the name of a file without its folder and ending.
func named(path string) string { return strings.TrimSuffix(filepath.Base(path), ending) }

// check gives the tests of each file, or a mistake and which file it stands in.
func check(paths, texts []string) (tests [][]program.Step, at int, mistake *tree.Mistake) {
	table := words.Table()
	sources := make([]checker.Source, len(paths))
	for i, text := range texts {
		file, mistake := reader.Read(text, table)
		if mistake != nil {
			return nil, i, mistake
		}
		sources[i] = checker.Source{Name: named(paths[i]), Lines: file.Lines}
	}
	tests, mistake = checker.New(table, false).Files(sources)
	if mistake != nil {
		at = slices.IndexFunc(sources, func(one checker.Source) bool { return one.Name == mistake.File })
	}
	return tests, at, mistake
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
