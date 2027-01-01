package files

import (
	"encoding/binary"
	"fmt"
	"io"
	"os"

	"github.com/whaaaley/roleplay/src/packed"
	"github.com/whaaaley/roleplay/src/program"
)

// Build checks the program at from and writes it to a file, as the engine runs it. With tests, it writes those about every case to that file, for Lean to prove. It doesn't run any.
func Build(out io.Writer, from, to, tests string) error {
	paths, err := find(from)
	if err != nil {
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
	return write(tests, packed.Tests(procedures, trials))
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
