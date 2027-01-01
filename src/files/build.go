package files

import (
	"encoding/binary"
	"fmt"
	"io"
	"os"

	"github.com/whaaaley/roleplay/src/packed"
	"github.com/whaaaley/roleplay/src/program"
)

// Build checks the program at from and writes it to a file, as the engine runs it. It doesn't run its tests.
func Build(out io.Writer, from, to string) error {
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
	for _, file := range made {
		tables = append(tables, file.Tables...)
		procedures = append(procedures, file.Procedures...)
	}
	numbers, err := packed.Program(tables, procedures)
	if err != nil {
		return err
	}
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
