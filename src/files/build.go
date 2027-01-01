package files

import (
	"encoding/binary"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"

	"github.com/whaaaley/roleplay/src/packed"
	"github.com/whaaaley/roleplay/src/program"
)

// Build checks the program at from and writes it to a file, as the engine runs it. With tests, it writes those about every case to that file, for Lean to prove. It doesn't run any.
func Build(out io.Writer, from, to, tests string) error {
	paths, err := find(from)
	if err != nil {
		return err
	}
	if err := distinct(paths, to, tests); err != nil {
		return err
	}
	texts, err := load(paths)
	if err != nil {
		return err
	}
	made, at, mistake := check(paths, texts)
	if mistake != nil {
		if _, err := fmt.Fprintln(out, paths[at]); err != nil {
			return err
		}
		if err := show(out, texts[at], mistake); err != nil {
			return err
		}
		return ErrFailed
	}
	var tables []*program.Table
	var procedures []*program.Procedure
	var trials []program.Test
	for _, file := range made {
		tables = append(tables, file.Tables...)
		procedures = append(procedures, file.Procedures...)
		for _, step := range file.Tests {
			if test, ours := step.(program.Test); ours {
				trials = append(trials, test)
			}
		}
	}
	numbers, err := packed.Program(tables, procedures)
	if err != nil {
		return err
	}
	if err := write(to, numbers); err != nil || tests == "" {
		return err
	}
	return write(tests, packed.Tests(numbers, procedures, trials))
}

// distinct refuses to write over the program's own text, or both files to one place.
func distinct(paths []string, to, tests string) error {
	places := slices.Clone(paths)
	for _, path := range []string{to, tests} {
		if path == "" {
			continue
		}
		for _, other := range places {
			if same(path, other) {
				return fmt.Errorf("%s is the same file as %s, and nothing was written", path, other)
			}
		}
		places = append(places, path)
	}
	return nil
}

// same says whether two paths lead to one file, also when it isn't there yet.
func same(one, other string) bool {
	first, err := os.Stat(one)
	if second, wrong := os.Stat(other); err == nil && wrong == nil {
		return os.SameFile(first, second)
	}
	return ends(one) == ends(other)
}

// ends follows links to where a file will be. Forty of them are more than a system follows. No path is shortened before its links are followed, since behind a linked folder .. leads out of where the link goes.
func ends(path string) string {
	for range 40 {
		to, err := os.Readlink(path)
		if err != nil {
			break
		}
		if !filepath.IsAbs(to) {
			folder, _ := filepath.Split(path)
			to = folder + to
		}
		path = to
	}
	folder, name := filepath.Split(path)
	if folder == "" {
		folder = "."
	}
	if real, err := filepath.EvalSymlinks(folder); err == nil {
		folder = real
	}
	if whole, err := filepath.Abs(folder); err == nil {
		folder = whole
	}
	return filepath.Join(folder, name)
}

func write(to string, numbers []uint32) error {
	held, err := binary.Append(nil, binary.LittleEndian, numbers)
	if err != nil {
		return err
	}
	return os.WriteFile(to, held, 0o644) //nolint:gosec // Whoever runs the app reads it.
}

func load(paths []string) ([]string, error) {
	texts := make([]string, len(paths))
	for i, path := range paths {
		text, err := os.ReadFile(path)
		if err != nil {
			return nil, err
		}
		texts[i] = string(text)
	}
	return texts, nil
}
