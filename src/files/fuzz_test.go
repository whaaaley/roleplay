package files

import (
	"bytes"
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// FuzzPrograms puts lines of the programs in testdata together anew, and tests what comes of it. Whatever stands there, it has to end by itself.
func FuzzPrograms(f *testing.F) {
	var programs [][]string
	var all []string
	for _, path := range []string{"testdata/programs.txt", "../../testdata/reading/notes.roleplay"} {
		text, err := os.ReadFile(path)
		if err != nil {
			f.Fatal(err)
		}
		for _, entry := range strings.Split("\n"+string(text), "\n# ") {
			var lines []string
			for i, line := range strings.Split(entry, "\n") {
				if i > 0 && !strings.HasPrefix(line, "= ") {
					lines = append(lines, line)
				}
			}
			if len(lines) > 1 {
				programs = append(programs, lines)
				all = append(all, lines...)
			}
		}
	}
	for i := range programs {
		f.Add(uint8(i), []byte{})
		f.Add(uint8(i), []byte{1, byte(i), 2, 7, byte(i), 3})
	}
	path := filepath.Join(f.TempDir(), "x.roleplay")
	f.Fuzz(func(t *testing.T, which uint8, changes []byte) {
		lines := append([]string{}, programs[int(which)%len(programs)]...)
		// Three numbers are one change: what happens, to which line, and with which other one.
		for ; len(changes) >= 3; changes = changes[3:] {
			at, other := int(changes[1])%len(lines), int(changes[2])
			switch changes[0] % 4 {
			case 0:
				if len(lines) > 1 {
					lines = append(lines[:at], lines[at+1:]...)
				}
			case 1:
				lines[at] = all[(int(changes[0]/4)*256+other)%len(all)]
			case 2:
				lines[at], lines[other%len(lines)] = lines[other%len(lines)], lines[at]
			case 3:
				words := strings.Split(all[(int(changes[0]/4)*256+other)%len(all)], " ")
				ours := strings.Split(lines[at], " ")
				ours[other%len(ours)] = words[len(words)-1]
				lines[at] = strings.Join(ours, " ")
			}
		}
		if err := os.WriteFile(path, []byte(strings.Join(lines, "\n")), 0o600); err != nil {
			t.Fatal(err)
		}
		ctx, stop := context.WithTimeout(t.Context(), 5*time.Second)
		defer stop()
		var out bytes.Buffer
		_ = Test(ctx, &out, []string{path})
		if ctx.Err() != nil {
			t.Errorf("this doesn't end\n%s", strings.Join(lines, "\n"))
		}
	})
}
