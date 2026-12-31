package repl

import (
	"bufio"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"unicode/utf8"
)

// FuzzRun puts lines of the entries together anew. Whatever comes out, nothing may crash or go on forever.
func FuzzRun(f *testing.F) {
	files, err := filepath.Glob("testdata/*.txt")
	if err != nil {
		f.Fatal(err)
	}
	var lines []string
	for _, file := range files {
		text, err := os.ReadFile(file)
		if err != nil {
			f.Fatal(err)
		}
		for _, line := range strings.Split(string(text), "\n") {
			// A loop that uses up all of its work takes a while, so it isn't part of this.
			if line != "" && !strings.HasPrefix(line, "= ") && !strings.Contains(line, "9000000000000") && !slices.Contains(lines, line) {
				lines = append(lines, line)
			}
		}
		f.Add([]byte{}, strings.ReplaceAll(string(text), "9000000000000", "9"))
	}
	for i := range lines {
		f.Add([]byte{byte(i), byte(i + 1), byte(i + 2)}, lines[i])
	}
	f.Fuzz(func(t *testing.T, picks []byte, own string) {
		var text strings.Builder
		for _, pick := range picks {
			text.WriteString(lines[int(pick)%len(lines)] + "\n")
		}
		text.WriteString(own)
		if err := Run(&file{lines: bufio.NewReader(strings.NewReader(text.String()))}, io.Discard); err != nil {
			t.Fatal(err)
		}
	})
}

// FuzzKeys sends any bytes and then an Enter. The terminal has to give a line for each Enter without waiting for more,
// and a text that is pasted has to come out as it went in.
func FuzzKeys(f *testing.F) {
	for _, keys := range []string{"1 + 1", "ä\uFFFD\U0010FFFF\U0010FFFE", "\xff\xc3", "\x1b[A\x1b[D\x1b[1;3C\x7f", pasteBegin + "a\rb" + pasteEnd, "\x1b\x1b[201", "a\x03b", "\r\n\n\r", "\x1b[11111111111111111111", "\x15\x0b\x17\x0c\x01\x05\x08"} {
		f.Add(keys)
	}
	f.Fuzz(func(t *testing.T, keys string) {
		// Ctrl+D at the beginning of a line ends everything, as it should.
		keys = strings.ReplaceAll(keys, "\x04", "")
		b := newBoard(waits{strings.NewReader(keys + pasteEnd + "\r" + "7\r"), t})
		enters := strings.Count(strings.ReplaceAll(keys, "\r\n", "\r"), "\r") + strings.Count(strings.ReplaceAll(keys, "\r\n", ""), "\n") + strings.Count(keys, "\x03") + 1
		for range enters {
			if _, _, err := b.read(); err == io.EOF {
				t.Fatal("it ended")
			}
		}
		if line, given, err := b.read(); line != "7" || given || err != nil {
			t.Fatalf("a line typed behind it came out as %q, %v, %v", line, given, err)
		}
		if strings.ContainsFunc(keys, func(letter rune) bool { return letter < ' ' || letter == 0x7f }) || !utf8.ValidString(keys) || len(keys) > mostBytes || strings.ContainsRune(keys, reserved) {
			return
		}
		line, _, err := newBoard(waits{strings.NewReader(pasteBegin + keys + pasteEnd + "\r"), t}).read()
		if err != nil || line != keys {
			t.Fatalf("%q came out as %q, %v", keys, line, err)
		}
	})
}
