package files

import (
	"errors"
	"os"
	"regexp"
	"strings"
	"testing"
)

// numbers stand before each line about a case. Which one it is isn't what these tests are about.
var numbers = regexp.MustCompile(`(?m)^  line \d+: `)

func read(t *testing.T, path string) string {
	t.Helper()
	text, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return string(text)
}

// without takes one test out of a program, from its title to the next one.
func without(t *testing.T, text, title string) string {
	t.Helper()
	before, rest, there := strings.Cut(text, "\ntest \""+title+"\"\n")
	if !there {
		t.Fatalf("no test is called %s", title)
	}
	if next := strings.Index(rest, "\ntest \""); next >= 0 {
		return before + rest[next:]
	}
	return before
}

// missing gives the lines about missing tests and the last line, without numbers.
func missing(t *testing.T, program, list string) string {
	t.Helper()
	got, err := runs(t, map[string]string{"x.roleplay": program, "x.never": list}, looks{needs: true}, "x.roleplay")
	if err != nil && !errors.Is(err, ErrFailed) {
		t.Fatal(err)
	}
	var lines []string
	for _, line := range strings.Split(strings.TrimSpace(got), "\n") {
		if at := numbers.FindString(line); at != "" {
			lines = append(lines, strings.TrimPrefix(strings.TrimPrefix(line, at), "no test shows this: "))
		}
	}
	if fine := len(lines) == 1; fine != (err == nil) {
		t.Errorf("it ends with %v after\n%s", err, got)
	}
	return strings.Join(lines, "\n")
}

// idle is about the table User, which no procedure of the program reads.
const idle = "no procedure needs read of User"

// TestNeeded takes one test or line out of a program that has all it needs, and looks at what is missing then.
func TestNeeded(t *testing.T) {
	program, list := read(t, "testdata/needed.roleplay"), read(t, "testdata/needed.never")
	if got := missing(t, program, list); got != idle {
		t.Fatalf("with all tests it says\n%s", got)
	}
	for _, test := range []struct {
		// out is the title of a test, or a line.
		out  string
		want []string
	}{
		{"The owner adds no room that is closed", nil},
		{"The keeper adds one that is closed", []string{"add(state to State.closed, clean to true) of Room: keeper", "add(state to State.closed, clean to true) of Room: state gets State.closed", "add(state to State.closed, clean to true) of Room: clean gets true"}},
		{"Who is both mixes nothing", []string{"add(state to State.open, clean to false) of Room: a row mixes it with add(state to State.closed, clean to true)"}},
		{"The keeper opens none", []string{"edit(state to State.closed) of Room: somebody who may set state only to State.closed tries another value"}},
		{"  expect (mia asks giveAway(hall.id, mia.id)) == Refused \"It is yours already.\"\n", []string{"giveAway gives Refused \"It is yours already.\""}},
		{"  expect (mia asks giveAway(hall.id, dan.id)) == Refused\n", []string{"giveAway: somebody may not edit owner of Room as it will be"}},
		// That an owner is refused, as in another test, doesn't show that one may.
		{"Who stays the keeper gives a room away", []string{"edit(owner) of Room: owner"}},
		{"  expect (dan asks giveAway(hall.id, dan.id)) == NotFound\n", []string{"giveAway: somebody may not read owner of Room"}},
		{"    ana: Refused\n", []string{"removeRoom: somebody may not remove Room"}},
		{"    dan: NotFound\n", []string{"removeRoom: somebody may not read Room"}},
		{"  expect (dan asks addRoom(mia.id, ana.id, State.open, false)) == Refused\n", []string{"addRoom: somebody may not add Room"}},
		{"  expect (ana asks addHelp(hall.id, ben.id)) == Refused\n", []string{"addHelp: somebody may not add Help", "addHelp: somebody may not attach Room behind room"}},
		{"  const same = mia asks look(pass.token)\n  expect same == { state: State.open }\n", []string{"read of Pass: room.owner"}},
	} {
		t.Run(strings.TrimSpace(test.out), func(t *testing.T) {
			less := strings.Replace(program, test.out, "", 1)
			if !strings.HasSuffix(test.out, "\n") {
				less = without(t, program, test.out)
			}
			if got := missing(t, less, list); got != strings.Join(append([]string{idle}, test.want...), "\n") {
				t.Errorf("it says\n%s", got)
			}
		})
	}
}

// TestNever changes the list beside the program.
func TestNever(t *testing.T) {
	program, list := read(t, "testdata/needed.roleplay"), read(t, "testdata/needed.never")
	const stray = "a case begins its line, and its reason stands right below it, two spaces further in"
	const look = "look: somebody may not read state of Room"
	for _, test := range []struct{ name, list, want string }{
		{"without it", "", "listHelp: somebody may not read clean of Room behind room\n" + look},
		{"a case that a test shows", list + "addRoom: somebody may not add Room\n  Nobody tries.\n", "a test shows this, so it can happen: addRoom: somebody may not add Room"},
		{"a case that isn't asked for", list + "look: somebody may not read name of Room\n  Nobody tries.\n", "no test is asked for that shows this: look: somebody may not read name of Room"},
		{"twice", list + look + "\n  Once more.\n", "this stands on the list twice: " + look},
		{"no reason", strings.Split(list, look)[0] + look + "\n", "the reason is missing. It stands right below, two spaces further in: " + look},
		{"a reason alone", "  Nobody tries.\n" + list, stray},
		{"a reason with one space", strings.Split(list, look)[0] + look + "\n Nobody tries.\n", stray + "\nthe reason is missing. It stands right below, two spaces further in: " + look},
		{"a reason with a tab", strings.Split(list, look)[0] + look + "\n\tNobody tries.\n", stray + "\nthe reason is missing. It stands right below, two spaces further in: " + look},
		{"a reason further down", strings.Split(list, look)[0] + look + "\n\n  Nobody tries.\n", stray + "\nthe reason is missing. It stands right below, two spaces further in: " + look},
	} {
		t.Run(test.name, func(t *testing.T) {
			if got := missing(t, program, test.list); got != idle+"\n"+test.want {
				t.Errorf("it says\n%s", got)
			}
		})
	}
}

// TestImpossible has small programs in which something can't happen, or only seems so.
func TestImpossible(t *testing.T) {
	const top = `use memory for read, list, save, remove
use login for knownUser

caller signedIn { knownUser }

table User
  name: text(1 to 50)

  can
    read: signedIn

table Note
  owner: User
  other: User
  title: text(1 to 50)

  can
`
	const start = `
test "It works"
  const mia = new User { name: "Mia" }
  save mia
  const ana = new User { name: "Ana" }
  save ana
  const note = new Note { owner: mia.id, other: mia.id, title: "A" }
  save note

`
	for _, test := range []struct{ name, rights, body, asks, want string }{
		{"a list of one's own rows", "read: owner", "  return list Note where { owner: me } limit 5 pick { title }", "try(note.id)) == Worked", ""},
		{"a list of all rows", "read: owner", "  return list Note limit 5 pick { title }", "try(note.id)) == Worked", "try: somebody may not read title of Note"},
		{"a right for everybody who is signed in", "read: signedIn", "  const found = read Note where { id } pick { title }\n  if (found == Nothing) return NotFound\n  return found pick { title }", "try(note.id)) == Worked", ""},
		{"a new row of one's own", "add: owner", "  save new Note { owner: me, other: me, title: \"B\" }\n  return Done", "try(note.id)) == Worked", ""},
		{"a check above the write", "read: signedIn\n    edit: owner", "  const found = read Note where { id } pick { owner }\n  if (found == Nothing) return NotFound\n  if (found.owner != me) return NotFound\n  save found with { title: \"B\" }\n  return Done", "try(note.id)) == Worked", ""},
		{"a check of something else above the write", "read: signedIn\n    edit: owner", "  const found = read Note where { id } pick { other }\n  if (found == Nothing) return NotFound\n  if (found.other != me) return NotFound\n  save found with { title: \"B\" }\n  return Done", "try(note.id)) == Worked", "try: somebody may not edit title of Note as it was"},
		{"one of two who may read it", "read: owner, other\n    edit: owner", "  const found = read Note where { id } pick { title }\n  if (found == Nothing) return NotFound\n  save found with { title: \"B\" }\n  return Done", "try(note.id)) == Worked", "try: somebody may not read title of Note\ntry: somebody may not edit title of Note as it was"},
		{"a right that nobody has", "read: owner", "  const found = read Note where { id } pick { title }\n  if (found == Nothing) return NotFound\n  remove found\n  return Done", "try(note.id)) == Refused", "nobody may ever remove Note\ntry: somebody may not read title of Note"},
	} {
		t.Run(test.name, func(t *testing.T) {
			only := ""
			if strings.Contains(test.body, "save new") {
				only = "  only: adds Note\n"
			} else if strings.Contains(test.body, "save found") {
				only = "  only: edits Note where { id }\n"
			} else if strings.Contains(test.body, "remove found") {
				only = "  only: removes Note where { id }\n"
			}
			check := ""
			if only != "" && strings.Contains(test.asks, "Worked") {
				check = "  expect count Note where { owner: mia.id, title: \"B\" } == 1\n"
			}
			program := top + "    " + test.rights + "\n\nprocedure try(id: Note.id)\n  fails: \"Failed.\"\n" + only + "\n" + test.body + "\n" + start + "  expect (mia asks " + test.asks + "\n" + check
			if got := missing(t, program, ""); got != strings.TrimSuffix(idle+"\n"+test.want, "\n") {
				t.Errorf("it says\n%s", got)
			}
		})
	}
}
