package files

import (
	"bytes"
	"encoding/binary"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

const everyNote = `
test "The owner changes the title"
  given note: Note, asker: User, newTitle: Note.title

  const answer = asker asks go(note.id, newTitle)

  if (asker.id == note.owner)
    expect answer == { title: note.title }
    expect read Note where { id: note.id } == note with { title: newTitle }
`

// tried builds a program and gives what the file of its tests holds.
func tried(t *testing.T, program string) []uint32 {
	t.Helper()
	folder := t.TempDir()
	from, to := filepath.Join(folder, "notes.roleplay"), filepath.Join(folder, "tests")
	if err := os.WriteFile(from, []byte(program), 0o600); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if err := Build(&out, from, filepath.Join(folder, "program"), to); err != nil {
		t.Fatal(out.String(), err)
	}
	held, err := os.ReadFile(to)
	if err != nil {
		t.Fatal(err)
	}
	all := make([]uint32, len(held)/4)
	if _, err := binary.Decode(held, binary.LittleEndian, all); err != nil {
		t.Fatal(err)
	}
	return all
}

func TestBuildWritesTestsAboutEveryCase(t *testing.T) {
	got := tried(t, tiny+everyNote)
	id, owner, title := said("id"), said("owner"), said("title")
	field := func(name []uint32) []uint32 { return append([]uint32{3}, name...) }
	// It stands under one if, and that compares who asks with the owner.
	under := slices.Concat([]uint32{1, 0, 2}, field(owner))
	want := slices.Concat(
		// The version and one test. The one with rows isn't in it.
		[]uint32{1, 1, 0}, said("The owner changes the title"),
		// It asks procedure 0 with the id of the row and the first value that given names.
		[]uint32{0, 2}, field(id), []uint32{4, 0},
		[]uint32{2},
		under, []uint32{0, 1}, title, field(title),
		under, []uint32{5, 1}, title, []uint32{4, 0},
	)
	if !slices.Equal(got, want) {
		t.Errorf("got  %v\nwant %v", got, want)
	}
}

func TestBuildWritesEachFormOfAnExpect(t *testing.T) {
	for _, one := range []struct {
		name, old, new string
		// says is how the last expect ends.
		says []uint32
	}{
		{"NotFound", "answer == { title: note.title }", "answer == NotFound", []uint32{1}},
		{"Refused", "answer == { title: note.title }", "answer == Refused", []uint32{2}},
		{"Worked", "answer == { title: note.title }", "answer == Worked", []uint32{3}},
		{"not Worked", "answer == { title: note.title }", "answer != Worked", []uint32{4}},
		{"as it was", "answer == { title: note.title }", "read Note where { id: note.id } == note", []uint32{5, 0}},
		{"a fixed text", "answer == { title: note.title }", `answer == { title: "Old" }`, slices.Concat([]uint32{0, 1}, said("title"), []uint32{1}, said("Old"))},
	} {
		t.Run(one.name, func(t *testing.T) {
			test := strings.Replace(everyNote, "    expect read Note where { id: note.id } == note with { title: newTitle }\n", "", 1)
			got := tried(t, tiny+strings.Replace(test, one.old, one.new, 1))
			if len(got) < len(one.says) || !slices.Equal(got[len(got)-len(one.says):], one.says) {
				t.Errorf("got %v, want %v at its end", got, one.says)
			}
		})
	}
}

func TestBuildWritesConditions(t *testing.T) {
	under := "(asker.id == note.owner)"
	asks := append([]uint32{0, 2, 3}, said("owner")...)
	for _, one := range []struct {
		name, new string
		want      []uint32
	}{
		{"not equal", "(asker.id != note.owner)", slices.Concat([]uint32{1, 1}, asks)},
		{"both", "(asker.id == note.owner && note.title == newTitle)", slices.Concat([]uint32{1, 2}, asks, []uint32{0, 3}, said("title"), []uint32{4, 0})},
		{"either", "(asker.id == note.owner || note.title == newTitle)", slices.Concat([]uint32{1, 3}, asks, []uint32{0, 3}, said("title"), []uint32{4, 0})},
		{"not", "(!(asker.id == note.owner))", slices.Concat([]uint32{1, 1}, asks)},
	} {
		t.Run(one.name, func(t *testing.T) {
			got := tried(t, tiny+strings.Replace(everyNote, under, one.new, 1))
			from := slices.Concat([]uint32{1, 1, 0}, said("The owner changes the title"), []uint32{0, 2, 3}, said("id"), []uint32{4, 0, 2})
			if !slices.Equal(got[:len(from)], from) || !slices.Equal(got[len(from):len(from)+len(one.want)], one.want) {
				t.Errorf("got %v, want %v behind %v", got, one.want, from)
			}
		})
	}
}

// What can't be written down yet stands there with the reason, so that no test is missing without a word.
func TestBuildSaysWhichTestsLeanCannotTakeYet(t *testing.T) {
	for _, one := range []struct{ name, old, new, says string }{
		{"a field of another row", "(asker.id == note.owner)", "(asker.id == other.owner)", "line 44 looks at a row that isn't the one asked for"},
		{"a name of who asks", "(asker.id == note.owner)", "(asker.name == note.title)", "line 44 looks at a field of who asks other than the id"},
		{"another comparison", "answer == { title: note.title }", "answer != NotFound", "line 45 has an expect that the proofs don't know yet"},
		{"the text of Refused", "answer == { title: note.title }", `answer == Refused "You may not do this."`, "line 45 names the text of a Refused"},
		{"another person's row", "(note.id, newTitle)", "(other.id, newTitle)", "line 44 looks at a row that isn't the one asked for"},
		{"a second request", "  if (asker", "  const twice = asker asks go(note.id, newTitle)\n\n  if (asker", "line 44 asks a second time"},
	} {
		t.Run(one.name, func(t *testing.T) {
			test := strings.NewReplacer("given note: Note,", "given note: Note, other: Note,", one.old, one.new).Replace(everyNote)
			got := tried(t, tiny+test)
			var text strings.Builder
			for _, letter := range got {
				text.WriteRune(rune(letter))
			}
			if got[2] != 1 || !strings.Contains(text.String(), one.says) {
				t.Errorf("got %q, want %q", text.String(), one.says)
			}
		})
	}
}
