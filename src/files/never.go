package files

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/checker"
	"github.com/whaaaley/roleplay/src/needed"
)

// list is how the name of a list ends. It stands beside a file, and says which cases can never happen there, and why.
const list = ".never"

// never is a case on such a list.
type never struct {
	says string
	line int
	why  bool
}

// asks writes out which cases no test has shown.
func (r *result) asks(paths []string, made []checker.Made, seen *needed.Seen) error {
	files := make([]needed.File, len(made))
	for i, one := range made {
		files[i] = needed.File{Tables: one.Tables, Procedures: one.Procedures}
	}
	cases, idle := needed.Of(files)
	for i, path := range paths {
		if err := r.misses(path, cases[i], idle[i], seen); err != nil {
			return err
		}
	}
	return nil
}

func (r *result) misses(path string, cases []needed.Case, idle []needed.Idle, seen *needed.Seen) error {
	beside := strings.TrimSuffix(path, ending) + list
	text, err := os.ReadFile(beside)
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	nevers := listed(string(text))
	var lines, wrong []string
	for _, one := range idle {
		says := fmt.Sprintf("line %d: %s", one.Line, one.Says)
		if one.Wrong {
			wrong = append(wrong, says)
			continue
		}
		lines = append(lines, "  "+says)
	}
	for _, one := range seen.Missing(cases) {
		if !slices.ContainsFunc(nevers, func(never never) bool { return never.says == one.Says }) {
			wrong = append(wrong, fmt.Sprintf("line %d: no test shows this: %s", one.Line, one.Says))
		}
	}
	if err := r.writes(path, lines, wrong); err != nil {
		return err
	}
	wrong = nil
	for i, one := range nevers {
		if why := refuses(one, nevers[:i], cases, seen); why != "" {
			wrong = append(wrong, fmt.Sprintf("line %d: %s", one.line, why))
		}
	}
	return r.writes(beside, nil, wrong)
}

// refuses says what is wrong with a line of the list, or nothing.
func refuses(one never, above []never, cases []needed.Case, seen *needed.Seen) string {
	at := slices.IndexFunc(cases, func(is needed.Case) bool { return is.Says == one.says })
	switch {
	case one.says == "":
		return "a reason stands below the case it is about"
	case at < 0:
		return "no test is asked for that shows this: " + one.says
	case cases[at].Was(seen):
		return "a test shows this, so it can happen: " + one.says
	case slices.ContainsFunc(above, func(other never) bool { return other.says == one.says }):
		return "this stands on the list twice: " + one.says
	case !one.why:
		return "the reason is missing. It stands below, two spaces further in: " + one.says
	}
	return ""
}

// writes puts out lines about a file, if there are any. The wrong ones are counted.
func (r *result) writes(path string, lines, wrong []string) error {
	r.missing += len(wrong)
	for _, one := range wrong {
		lines = append(lines, "  "+one)
	}
	if len(lines) == 0 {
		return nil
	}
	if r.under != path {
		lines = append([]string{path}, lines...)
		r.under = path
	}
	_, err := fmt.Fprintln(r.out, strings.Join(lines, "\n"))
	return err
}

// listed reads a list. A case begins its line, and its reason stands below it, further in.
func listed(text string) []never {
	var made []never
	for i, line := range strings.Split(text, "\n") {
		is := strings.TrimSpace(line)
		switch {
		case is == "":
		case !strings.HasPrefix(line, " ") && !strings.HasPrefix(line, "\t"):
			made = append(made, never{says: is, line: i + 1})
		case len(made) == 0:
			made = append(made, never{line: i + 1})
		default:
			made[len(made)-1].why = true
		}
	}
	return made
}
