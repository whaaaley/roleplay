package files

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

const tiny = `table User
  name: text(1 to 50)

  can
    read: signedIn

caller signedIn { knownUser }

use login for knownUser
use memory for read, save

table Note
  owner: User
  title: text(1 to 256)

  can
    read: owner
    edit(title): owner

procedure go(id: Note.id, newTitle: Note.title)
  fails: "No."
  only: edits Note where { id }

  const found = read Note where { id } pick { id, title }
  if (found == Nothing) return NotFound

  save found with { title: newTitle }
  return found pick { title }

test "It answers"
  const mia = new User { name: "Mia" }
  save mia
  const note = new Note { owner: mia.id, title: "Old" }
  save note

  const answer = mia asks go(note.id, "New")
  expect answer == Worked
`

// built builds a program and gives what its file holds, or what was said against it.
func built(t *testing.T, program string) ([]uint32, string) {
	t.Helper()
	folder := t.TempDir()
	from, to := filepath.Join(folder, "notes.roleplay"), filepath.Join(folder, "program")
	if err := os.WriteFile(from, []byte(program), 0o600); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if err := Build(&out, from, to, ""); err != nil {
		if _, err := os.Stat(to); err == nil {
			t.Error("a program that is refused left a file")
		}
		return nil, out.String() + err.Error()
	}
	held, err := os.ReadFile(to)
	if err != nil {
		t.Fatal(err)
	}
	all := make([]uint32, len(held)/4)
	if _, err := binary.Decode(held, binary.LittleEndian, all); err != nil {
		t.Fatal(err)
	}
	return all, ""
}

func said(text string) []uint32 {
	all := []uint32{uint32(len([]rune(text)))}
	for _, one := range text {
		all = append(all, uint32(one))
	}
	return all
}

func TestBuildWritesWhatTheDocsSay(t *testing.T) {
	got, wrong := built(t, tiny)
	if wrong != "" {
		t.Fatal(wrong)
	}
	want := slices.Concat(
		[]uint32{2},
		// The tables of the program.
		[]uint32{2}, said("User"), said("Note"),
		// Which of their fields hold a person: none, and the owner.
		[]uint32{2, 0, 1}, said("owner"),
		// Note, with its id, its owner and its title. Its one fact is that the owner asks.
		[]uint32{1, 1, 3}, said("id"), []uint32{0, 1, 1, 0}, said("owner"), []uint32{0, 1, 0, 0}, said("title"), []uint32{0, 0, 1, 256},
		[]uint32{1, 0, 1, 0},
		[]uint32{3, 1, 1, 1}, []uint32{3, 0, 0, 1},
		// The procedure: what it takes, its table, its id, its only, its pick.
		[]uint32{1}, said("go"), said("No."),
		[]uint32{2}, said("id"), []uint32{0, 1, 1, 0}, said("newTitle"), []uint32{0, 0, 1, 256},
		[]uint32{0, 0, 1}, []uint32{2, 0, 2},
		// Its lines: if, with, save, and return with a pick of the row that was read.
		[]uint32{0}, []uint32{1, 0, 1, 2, 1}, []uint32{2, 1}, []uint32{1, 0, 1, 2},
		// The code: the rights of each field behind pick, if, save with its one field, and the answer.
		[]uint32{2, 1, 1}, []uint32{1}, []uint32{2, 1, 1, 2, 1}, []uint32{3, 1, 2, 0},
		// No calculation, no function, and no steps of one.
		[]uint32{0, 0, 0},
	)
	if !slices.Equal(got, want) {
		t.Errorf("got  %v\nwant %v", got, want)
	}
}

func TestBuildRefusesWhatTheEngineDoesNotKnow(t *testing.T) {
	for _, one := range []struct{ name, old, new, says string }{
		{"a number", "  title: text(1 to 256)\n", "  title: text(1 to 256)\n  stars: optional number(0 to 5)\n", "Note.stars is neither a text nor a row, and the engine doesn't know other types yet"},
		{"a unique line", "  title: text(1 to 256)\n", "  title: text(1 to 256)\n  unique(title)\n", "the engine doesn't know unique yet, and Note has it"},
		{"an always line", "    edit(title): owner\n", "    edit(title): owner\n\n  always\n    title != \"x\"\n", "the engine doesn't know always yet, and Note has it"},
		{"a private field", "  title: text(1 to 256)\n", "  title: text(1 to 256)\n  secret: private optional text(0 to 9)\n", "the engine doesn't know private yet, and Note.secret is"},
		{"a caller as a right", "    read: owner\n", "    read: owner, signedIn\n", "the right in line 17 asks for signedIn, and the engine knows only an owner, the owner of a row it points to, a reader and an editor"},
		{"two rights with &&", "    read: owner\n", "    read: owner && signedIn\n", "the right in line 17 has &&, and the engine doesn't know that yet"},
		{"a limit on how often", "  only: edits Note where { id }\n", "  atMost: 20 each hour\n  only: edits Note where { id }\n", "go: the engine doesn't know atMost yet"},
		{"Done", "  return found pick { title }\n", "  return Done\n", "go: the engine doesn't know Done yet"},
		{"another condition", "  if (found == Nothing) return NotFound\n", "  if (found == Nothing) return NotFound\n  if (found.title == newTitle) return NotFound\n", "go: line 26 has an if that the engine doesn't know yet. It knows if (found == Nothing) return NotFound"},
		{"a fixed value", "with { title: newTitle }", "with { title: \"x\" }", "go: the engine can set a field only to an input yet, and title gets something else"},
		{"a field of the time", "pick { id, title }\n  if", "pick { id, title, madeAt }\n  if", "go: the engine doesn't know madeAt yet"},
		{"a second read", "  if (found == Nothing) return NotFound\n", "  if (found == Nothing) return NotFound\n  const more = read Note where { id } pick { id }\n  if (more == Nothing) return NotFound\n", "go: the engine knows only one read yet"},
		{"two fields that differ in a capital", "  title: text(1 to 256)\n", "  title: text(1 to 256)\n  titLe: optional text(1 to 256)\n", "a database can't tell Note.titLe from Note.title, so one of them needs another name"},
		{"two tables that differ in a capital", "table Note\n", "table NOte\n  owner: User\n\n  can\n    read: owner\n\ntable Note\n", "a database can't tell Note from NOte, so one of them needs another name"},
		{"a table named like the one of the requests", "table Note\n", "table Request\n  owner: User\n\n  can\n    read: owner\n\ntable Note\n", "a database can't tell Request from the table of the requests, so one of them needs another name"},
		{"a table with too many fields", "  title: text(1 to 256)\n", "  title: text(1 to 256)\n" + fields(98), "Note has more than 99 fields, and a database takes no more with the id"},
		{"a field that is set twice", "  save found with { title: newTitle }\n", "  const made = found with { title: newTitle }\n  save made with { title: newTitle }\n", "go: title is set twice on the way to one row, and the engine doesn't know that yet"},
		{"a row in a field", "(id: Note.id, newTitle: Note.title)", "(id: Note.id, newTitle: Note.title, by: User.id)", "go: owner points to a row, and the engine can set only texts yet"},
		{"a program that is too large", "fails: \"No.\"", "fails: \"" + strings.Repeat("x", 262144) + "\"", "and a file for the engine has 262144 at most"},
		{"no procedure", tiny[strings.Index(tiny, "procedure"):], "", "there is no procedure in this program"},
	} {
		t.Run(one.name, func(t *testing.T) {
			if !strings.Contains(tiny, one.old) {
				t.Fatal("this isn't in the program")
			}
			program := strings.Replace(tiny, one.old, one.new, 1)
			if one.name == "a row in a field" {
				program = strings.NewReplacer("edit(title): owner", "edit(title, owner): owner", "with { title: newTitle }", "with { title: newTitle, owner: by }", "go(note.id, \"New\")", "go(note.id, \"New\", mia.id)").Replace(program)
			}
			got, wrong := built(t, program)
			if got != nil || !strings.Contains(wrong, one.says) {
				t.Errorf("got %q, want %q", wrong, one.says)
			}
		})
	}
}

// fields gives so many more for a table.
func fields(count int) string {
	var all strings.Builder
	for i := range count {
		fmt.Fprintf(&all, "  x%d: optional text(1 to 256)\n", i)
	}
	return all.String()
}

func TestBuildHoldsToWhatADatabaseTakes(t *testing.T) {
	// wide is a program that picks and sets so many fields.
	wide := func(picks, sets int) string {
		picked, may, set := "id, title", "title", "title: newTitle"
		for i := range picks - 2 {
			picked += fmt.Sprintf(", x%d", i)
		}
		for i := range sets - 1 {
			may += fmt.Sprintf(", x%d", i)
			set += fmt.Sprintf(", x%d: newTitle", i)
		}
		return strings.NewReplacer("  title: text(1 to 256)\n", "  title: text(1 to 256)\n"+fields(40), "pick { id, title }", "pick { "+picked+" }", "edit(title)", "edit("+may+")", "{ title: newTitle }", "{ "+set+" }").Replace(tiny)
	}
	// named gives a name so many letters, wherever it stands.
	named := func(name string, long int) string {
		return regexp.MustCompile(`\b`+name+`\b`).ReplaceAllString(tiny, name+strings.Repeat("x", long-len(name)))
	}
	for _, one := range []struct {
		name, program, says string
	}{
		{"as many as it takes", wide(32, 32), ""},
		{"one more to read", wide(33, 32), "go: it picks 33 fields, and the engine takes 32 at most"},
		{"one more to set", wide(32, 33), "go: it sets more than 32 fields, and the engine takes no more"},
		{"a table with the longest name", named("Note", 64), ""},
		{"a table with a longer one", named("Note", 65), "takes no longer names"},
		{"a field with the longest name", named("title", 64), ""},
		{"a field with a longer one", named("title", 65), "takes no longer names"},
		{"a procedure with the longest name", named("go", 64), ""},
		{"a procedure with a longer one", named("go", 65), "takes no longer names"},
		{"an input with the longest name", named("newTitle", 64), ""},
		{"an input with a longer one", named("newTitle", 65), "takes no longer names"},
		{"as many fields as it takes", strings.Replace(tiny, "  title: text(1 to 256)\n", "  title: text(1 to 256)\n"+fields(97), 1), ""},
	} {
		t.Run(one.name, func(t *testing.T) {
			got, wrong := built(t, one.program)
			if (got == nil) != (one.says != "") || !strings.Contains(wrong, one.says) {
				t.Errorf("got %q, want %q", wrong, one.says)
			}
		})
	}
}

func TestBuildShowsAMistake(t *testing.T) {
	_, wrong := built(t, strings.Replace(tiny, "only: edits Note where { id }", "only: adds Note", 1))
	if !strings.Contains(wrong, "line 27") || !strings.Contains(wrong, ErrFailed.Error()) {
		t.Errorf("got %q", wrong)
	}
}

func TestBuildRefusesToSaveAnotherRowThanOnlyNames(t *testing.T) {
	program := strings.NewReplacer("go(id: Note.id,", "go(other: Note.id, id: Note.id,", "where { id }\n\n", "where { id: other }\n\n", "go(note.id,", "go(note.id, note.id,").Replace(tiny)
	_, wrong := built(t, program)
	if !strings.Contains(wrong, "go: only: names a row by other, and the one that was read is found by id") {
		t.Errorf("got %q", wrong)
	}
}

// The glue looks for a role in the row that was read, and not yet behind a dot.
func TestBuildRefusesARoleBehindADot(t *testing.T) {
	team := `table Team
  owner: User

  can
    read: owner

table Member
  team: Team
  user: User

  can
    read: user

role editor(t: Team.id) from Member where { team: t } take user

table Box
  team: Team

  can
    read: team.owner

table Note
  inside: Box
`
	program := strings.NewReplacer("table Note\n", team, "    read: owner\n", "    read: owner, editor(inside.team)\n", "  const note = new Note {", "  const team = new Team { owner: mia.id }\n  save team\n  const box = new Box { team: team.id }\n  save box\n  const note = new Note { inside: box.id,").Replace(tiny)
	_, wrong := built(t, program)
	if !strings.Contains(wrong, "asks for editor(inside.team), and the engine knows only") {
		t.Errorf("got %q", wrong)
	}
}

// The to-do app in the docs is part of the one that runs.
func TestDocsShowTheToDoAppThatRuns(t *testing.T) {
	shown := strings.TrimSuffix(shownIn(t, "todo.md"), "\n")
	runs, err := os.ReadFile(filepath.Join("..", "..", "testdata", "todo", "todos.roleplay"))
	if err != nil {
		t.Fatal(err)
	}
	parts := regexp.MustCompile(`\n\n(\S)`).ReplaceAllString("\n\n"+shown, "\x00$1")
	for _, part := range strings.Split(parts, "\x00")[1:] {
		if !strings.Contains("\n\n"+string(runs)+"\n", "\n"+part+"\n\n") {
			t.Errorf("this doesn't run like that:\n%s", part)
		}
	}
}

// How a role is found isn't in the file, so one that is found in another way than the glue knows has to be refused.
func TestBuildRefusesARoleThatIsFoundInAnotherWay(t *testing.T) {
	folder := filepath.Join("..", "..", "testdata", "engine", "bookmarks")
	paths, err := find(folder)
	if err != nil {
		t.Fatal(err)
	}
	texts, err := load(paths)
	if err != nil {
		t.Fatal(err)
	}
	for _, one := range []struct{ name, old, new string }{
		{"as it is", "", ""},
		{"readers may edit", "role editor(t: Team.id) from TeamMember where { team: t, role: TeamRole.editor }", "role editor(t: Team.id) from TeamMember where { team: t, role: TeamRole.reader }"},
		{"every member", "role editor(t: Team.id) from TeamMember where { team: t, role: TeamRole.editor }", "role editor(t: Team.id) from TeamMember where { team: t }"},
		{"whoever asked them in", "role: TeamRole.editor } take user", "role: TeamRole.editor } take host"},
	} {
		t.Run(one.name, func(t *testing.T) {
			copied := t.TempDir()
			for i, path := range paths {
				text := strings.Replace(texts[i], one.old, one.new, 1)
				if one.name == "whoever asked them in" {
					text = strings.Replace(text, "  user: User\n  role: TeamRole\n", "  user: User\n  host: User\n  role: TeamRole\n", 1)
					text = strings.ReplaceAll(text, ", role: TeamRole.editor }\n  save", ", host: ana.id, role: TeamRole.editor }\n  save")
					text = strings.ReplaceAll(text, ", role: TeamRole.reader }\n  const", ", host: ben.id, role: TeamRole.reader }\n  const")
				}
				if err := os.WriteFile(filepath.Join(copied, filepath.Base(path)), []byte(text), 0o600); err != nil {
					t.Fatal(err)
				}
			}
			var out bytes.Buffer
			err := Build(&out, copied, filepath.Join(copied, "program"), "")
			if one.old == "" {
				if err != nil {
					t.Error(out.String(), err)
				}
				return
			}
			if err == nil || !strings.Contains(err.Error(), "the engine knows the role editor only as") {
				t.Errorf("got %q and %v", out.String(), err)
			}
		})
	}
}

// Two functions without a name inside have nothing by which a map would keep them in order.
func TestBuildMakesTheSameFileEachTime(t *testing.T) {
	program := "function one()\n  return 1\n\nfunction two()\n  return 2\n\nfunction three()\n  return 3\n\nfunction all()\n  return one() + two() + three()\n\nprocedure gather()\n  who: anyone\n  fails: \"Failed to add.\"\n\n  return { all: all() }\n\ntest \"It adds them up\"\n  expect visitor asks gather() == { all: 6 }\n"
	first, wrong := built(t, program)
	if wrong != "" {
		t.Fatal(wrong)
	}
	for range 50 {
		if again, _ := built(t, program); !slices.Equal(first, again) {
			t.Fatal("the same program makes another file")
		}
	}
}
