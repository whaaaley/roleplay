package files

import (
	"bytes"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// run writes these files into a new folder and tests what stands there. It gives what was written out, without the folder.
func run(t *testing.T, files map[string]string, paths ...string) (string, error) {
	t.Helper()
	return runs(t, files, false, paths...)
}

// runs does it. With needs, it looks for missing tests as well.
func runs(t *testing.T, files map[string]string, needs bool, paths ...string) (string, error) {
	t.Helper()
	folder := t.TempDir()
	for name, text := range files {
		path := filepath.Join(folder, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	for i := range paths {
		paths[i] = filepath.Join(folder, paths[i])
	}
	var out bytes.Buffer
	err := test(t.Context(), &out, paths, needs)
	return strings.ReplaceAll(out.String(), folder+string(filepath.Separator), ""), err
}

// TestPrograms runs each program of testdata/programs.txt. Behind # stands what it shows, and behind = what comes out.
func TestPrograms(t *testing.T) {
	text, err := os.ReadFile("testdata/programs.txt")
	if err != nil {
		t.Fatal(err)
	}
	for _, entry := range strings.Split("\n"+string(text), "\n# ")[1:] {
		title, rest, _ := strings.Cut(entry, "\n")
		t.Run(title, func(t *testing.T) {
			var lines, wants []string
			for _, line := range strings.Split(strings.TrimSuffix(rest, "\n"), "\n") {
				if want, ours := strings.CutPrefix(line, "= "); ours {
					wants = append(wants, want)
					continue
				}
				lines = append(lines, line)
			}
			got, err := run(t, map[string]string{"x.roleplay": strings.Join(lines, "\n") + "\n"}, "x.roleplay")
			got = strings.TrimPrefix(got, "x.roleplay\n")
			if err != nil && !errors.Is(err, ErrFailed) {
				got += err.Error() + "\n"
			}
			want := strings.Join(wants, "\n") + "\n"
			if got != want {
				t.Errorf("got\n%s\nand not\n%s", got, want)
			}
			if fine := strings.HasSuffix(want, " 0 failed\n"); fine != (err == nil) {
				t.Errorf("it ends with %v", err)
			}
		})
	}
}

const small = "function one(n: number(0 to 1))\n  return n\n\ntest \"It gives it back\"\n  expect one(1) == 1\n"

func TestFolders(t *testing.T) {
	other := strings.ReplaceAll(small, "one(", "two(")
	files := map[string]string{"b.roleplay": small, "a/c.roleplay": small, "a/e/d.roleplay": other, "a/notes.md": "# Notes", "x/wrong.roleplay": "table\n"}
	got, err := run(t, files, "a", "b.roleplay")
	if err != nil || strings.Count(got, "passed: ") != 3 || !strings.HasSuffix(got, "\n3 passed, 0 failed\n") {
		t.Errorf("two programs, one of them a folder, give %v and\n%s", err, got)
	}
	got, err = run(t, files, "x", "b.roleplay", "a")
	if !errors.Is(err, ErrFailed) || !strings.HasSuffix(got, "\n3 passed, 1 failed\n") {
		t.Errorf("one that is wrong beside them gives %v and\n%s", err, got)
	}
}

func TestTwoFilesOfOneName(t *testing.T) {
	got, err := run(t, map[string]string{"a/x.roleplay": small, "a/b/x.roleplay": small}, "a")
	if err == nil || !strings.HasSuffix(err.Error(), "have the same name, and a program has each name once") {
		t.Errorf("it gives %v and\n%s", err, got)
	}
}

// TestFolderPrograms runs each program of testdata/folders.txt. Behind @ stands the name of a file, behind # what the program shows, and behind = what comes out.
func TestFolderPrograms(t *testing.T) {
	text, err := os.ReadFile("testdata/folders.txt")
	if err != nil {
		t.Fatal(err)
	}
	for _, entry := range strings.Split("\n"+string(text), "\n# ")[1:] {
		title, rest, _ := strings.Cut(entry, "\n")
		t.Run(title, func(t *testing.T) {
			files, name, want := map[string]string{}, "", ""
			for line := range strings.Lines(strings.TrimSuffix(rest, "\n") + "\n") {
				if is, ours := strings.CutPrefix(line, "= "); ours {
					want += is
				} else if is, ours := strings.CutPrefix(line, "@ "); ours {
					name = strings.TrimSuffix(is, "\n") + ending
				} else {
					files[name] += line
				}
			}
			got, err := run(t, files, "")
			if err != nil && !errors.Is(err, ErrFailed) {
				got += err.Error() + "\n"
			}
			if got != want {
				t.Errorf("got\n%s\nand not\n%s", got, want)
			}
		})
	}
}

func TestNothingToRun(t *testing.T) {
	files := map[string]string{"a/notes.md": "# Notes"}
	for _, path := range []string{"a", "a/notes.md", "missing", "missing.roleplay"} {
		if got, err := run(t, files, path); err == nil || errors.Is(err, ErrFailed) {
			t.Errorf("%s gives %v and\n%s", path, err, got)
		}
	}
}
