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
	"github.com/whaaaley/roleplay/src/needed"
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

// Test checks programs, runs their tests and names those that are missing. A file is a program of its own, and a folder is one with all the files in it, also those further in.
func Test(ctx context.Context, out io.Writer, paths []string) error {
	return test(ctx, out, paths, looks{needs: true, breaks: true})
}

// looks says what is looked for beside the tests: those that are missing, and breaks that none of them notices.
type looks struct {
	needs, breaks bool
	// patience is how much work goes into all breaks of a program together, or 0 for what is usual.
	patience int
}

func test(ctx context.Context, out io.Writer, paths []string, more looks) error {
	// All paths are looked at first, so that a wrong one is known before anything runs.
	programs := make([][]string, len(paths))
	for i, path := range paths {
		files, err := find(path)
		if err != nil {
			return err
		}
		programs[i] = files
	}
	all := &result{out: out, looks: more}
	for _, program := range programs {
		if err := all.test(ctx, program); err != nil {
			return err
		}
	}
	ends := fmt.Sprintf("%d passed, %d failed", all.passed, all.failed)
	if all.missing > 0 {
		ends += fmt.Sprintf(", %d missing", all.missing)
	}
	if _, err := fmt.Fprintln(out, ends); err != nil {
		return err
	}
	if all.failed > 0 || all.missing > 0 {
		return ErrFailed
	}
	if all.passed == 0 {
		return errors.New("there is no test in these files")
	}
	return nil
}

// result counts what came out so far.
type result struct {
	out io.Writer
	// under is the file whose name was written last.
	under string
	looks
	passed, failed, missing int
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
	made, at, mistake := check(paths, texts)
	if mistake != nil {
		r.failed++
		if _, err := fmt.Fprintln(r.out, paths[at]); err != nil {
			return err
		}
		return show(r.out, texts[at], mistake)
	}
	seen, failed := needed.New(), r.failed
	for i, path := range paths {
		if len(made[i].Tests) == 0 {
			continue
		}
		if _, err := fmt.Fprintln(r.out, path); err != nil {
			return err
		}
		r.under = path
		for _, test := range made[i].Tests {
			if err := r.runs(ctx, test, texts[i], seen); err != nil {
				return err
			}
		}
	}
	if r.failed > failed {
		// What a failed test would have shown isn't known.
		return nil
	}
	if missing := r.missing; r.needs {
		if err := r.asks(paths, made, seen); err != nil || r.missing > missing {
			return err
		}
	}
	if !r.looks.breaks {
		return nil
	}
	return r.breaks(ctx, paths, made)
}

// runs does one test. It has a runner of its own, so nothing of it is there in the next.
func (r *result) runs(ctx context.Context, test program.Step, source string, seen *needed.Seen) error {
	err := runner.New(paper{r.out}).Notes(seen).Run(ctx, []program.Step{test})
	var wrong runner.Failed
	if errors.As(err, &wrong) {
		r.failed++
		says := strings.Split(wrong.Says, "\n")
		if wrong.Case != nil {
			for _, line := range wrong.Case.Show(strings.Split(source, "\n")) {
				says = append(says, "    "+line)
			}
		}
		for i, line := range says {
			says[i] = strings.TrimRight("  "+line, " ")
		}
		_, err := fmt.Fprintln(r.out, strings.Join(says, "\n"))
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

// check gives what each file holds, or a mistake and which file it stands in.
func check(paths, texts []string) (made []checker.Made, at int, mistake *tree.Mistake) {
	table := words.Table()
	sources := make([]checker.Source, len(paths))
	for i, text := range texts {
		file, mistake := reader.Read(text, table)
		if mistake != nil {
			return nil, i, mistake
		}
		sources[i] = checker.Source{Name: named(paths[i]), Lines: file.Lines}
	}
	made, mistake = checker.New(table, false).Files(sources)
	if mistake != nil {
		at = slices.IndexFunc(sources, func(one checker.Source) bool { return one.Name == mistake.File })
	}
	return made, at, mistake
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
