package files

import (
	"strings"
	"testing"
)

const door = `use memory for read, list, count, save, saveOnce, remove
use login for knownUser

caller signedIn { knownUser }

table User
  name: text(1 to 50)

  can
    read: signedIn

table Door
  owner: User
  label: text(0 to 50)
  token: secret

  can
    read: owner, token
    add: owner
    edit: owner
    remove: owner

role opens(d: Door.id) from Door where { id: d } take token

procedure paint(id: Door.id, label: Door.label)
  fails: "Failed."
  only: edit Door where { id }

  const found = read Door where { id } pick { label }
  if (found == Nothing) return NotFound

  save found with { label: label }
  return Done

test "The owner paints a door"
  const mia = new User { name: "Mia" }
  save mia
  const front = new Door { owner: mia.id, label: "Old" }
  save front

  const got = mia asks paint(front.id, "New")
  expect got == Done
  expect read Door where { id: front.id } == front with { label: "New" }
`

// refused gives what the checker says to the program with one piece of it replaced, and the line it points at.
func refused(t *testing.T, old, with string) (says, line string) {
	t.Helper()
	if !strings.Contains(door, old) {
		t.Fatalf("the program has no %q", old)
	}
	text := strings.Replace(door, old, with, 1)
	_, _, mistake := check([]string{"x.rp"}, []string{text})
	if mistake == nil {
		return "", ""
	}
	return mistake.Says, strings.TrimSpace(strings.Split(text, "\n")[mistake.Place.Line-1])
}

// TestWordsThatWent writes each word that was taken out of the language where it used to stand.
func TestWordsThatWent(t *testing.T) {
	const save = "  save found with { label: label }\n"
	for _, one := range []struct{ word, old, with, line, says string }{
		{"adds", "only: edit Door where { id }", "only: adds Door", "only: adds Door", "a promise begins with add, edit or remove"},
		{"edits", "only: edit Door where { id }", "only: edits Door where { id }", "only: edits Door where { id }", "a promise begins with add, edit or remove"},
		{"removes", "only: edit Door where { id }", "only: removes Door where { id }", "only: removes Door where { id }", "a promise begins with add, edit or remove"},
		{"adds in a list", "only: edit Door where { id }", "only:\n    edit Door where { id }\n    adds Door", "adds Door", "a promise begins with add, edit or remove"},
		{"together", save, "  together\n    save found with { label: label }\n", "save found with { label: label }", "nothing can stand further in below the line before"},
		{"newSecret", save, "  save new Door { owner: me, label, token: newSecret }\n", "save new Door { owner: me, label, token: newSecret }", "token is a secret, which the language makes by itself, so nobody names it"},
		{"start", save, "  const short = start(label, 5)\n" + save, "const short = start(label, 5)", "nothing is called start"},
		{"about", save, save + "  notify friends about { id }\n", "notify friends about { id }", `"about" can't stand here`},
		{"log", save, "  log \"painted\"\n" + save, "log \"painted\"", `log begins no line, so "painted" can't stand behind it`},
		{"cache", save, "  cache found\n" + save, "cache found", `cache begins no line, so "found" can't stand behind it`},
		{"change", "role opens", "change Door(old: Door)\n  return old with { label: \"\" }\n\nrole opens", "change Door(old: Door)", `change begins no line, so "Door" can't stand behind it`},
		{"loses in a change", "role opens", "change Door(old: Door)\n  loses: label\n\n  return old with { label: \"\" }\n\nrole opens", "change Door(old: Door)", `change begins no line, so "Door" can't stand behind it`},
		{"keeps in a change", "role opens", "change Door(old: Door)\n  loses: rows\n  keeps: newest\n\n  return old\n\nrole opens", "change Door(old: Door)", `change begins no line, so "Door" can't stand behind it`},
		// Inside a change the first line is refused already, so these two stand by themselves as well.
		{"loses", "  fails: \"Failed.\"\n", "  fails: \"Failed.\"\n  loses: label\n", "loses: label", "above its steps a procedure has only who:, fails:, atMost: and only:, and loses: is none of them"},
		{"keeps", "  fails: \"Failed.\"\n", "  fails: \"Failed.\"\n  keeps: newest\n", "keeps: newest", "above its steps a procedure has only who:, fails:, atMost: and only:, and keeps: is none of them"},
		{"holder in a right", "read: owner, token", "read: owner, holder", "read: owner, holder", "a field that holds a user has to stand here, or anyone or signedIn, or token, which is the secret of Door"},
		{"holder in a role", "take token", "take holder", "role opens(d: Door.id) from Door where { id: d } take holder", "Door has no field holder"},
	} {
		t.Run(one.word, func(t *testing.T) {
			if says, line := refused(t, one.old, one.with); says != one.says || line != one.line {
				t.Errorf("it says %q about %q", says, line)
			}
		})
	}
}

// TestWordsThatAreFree uses each of them as a name of the program's own.
func TestWordsThatAreFree(t *testing.T) {
	for _, word := range strings.Fields("adds edits removes together newSecret start about log cache change loses keeps holder") {
		t.Run(word, func(t *testing.T) {
			if says, _ := refused(t, "  save found with { label: label }\n", "  const "+word+" = label\n  save found with { label: "+word+" }\n"); says != "" {
				t.Errorf("as a name in a procedure it says %q", says)
			}
			text := strings.ReplaceAll(door, "token", word)
			if _, _, mistake := check([]string{"x.rp"}, []string{text}); mistake != nil {
				t.Errorf("as the name of a secret it says %q", mistake.Says)
			}
		})
	}
}

// TestARightSaysWhoItMeans gives a field the name of a caller, so a right could mean either.
func TestARightSaysWhoItMeans(t *testing.T) {
	for field, old := range map[string]string{"token": "a secret", "owner": "a user"} {
		t.Run(old, func(t *testing.T) {
			says, line := refused(t, "table User\n", "caller "+field+" { knownUser }\n\ntable User\n")
			want := field + " is a caller and also a field of Door, so nothing says which one has this right. Give one of them another name"
			if says != want || line != "read: owner, token" {
				t.Errorf("it says %q about %q", says, line)
			}
		})
	}
	if says, _ := refused(t, "table User\n", "caller label { knownUser }\n\ntable User\n"); says != "" {
		t.Errorf("a field that nobody can be has the name of a caller, and it says %q", says)
	}
}

// TestRemoveTakesAValue removes what stands in parentheses, and promises it on a line of its own.
func TestRemoveTakesAValue(t *testing.T) {
	const old, save = "  only: edit Door where { id }\n", "  save found with { label: label }\n"
	for _, promise := range []string{"  only: remove Door where { id }\n", "  only:\n    edit Door where { id }\n    remove Door where { id }\n"} {
		for _, step := range []string{"  remove found\n", "  remove (found)\n"} {
			text := strings.Replace(strings.Replace(door, old, promise, 1), save, step, 1)
			if _, _, mistake := check([]string{"x.rp"}, []string{text}); mistake != nil {
				t.Errorf("%q and %q: it says %q", promise, step, mistake.Says)
			}
		}
	}
}

// TestLimitsInLimits checks a list with many limits, each of them once. Twice each would be a million times.
func TestLimitsInLimits(t *testing.T) {
	const times = 20
	text := "function few()\n  return " + strings.Repeat("(", times) + "[1, 2]" + strings.Repeat(" limit 2)", times) + "\n\ntest \"Few\"\n  expect few() == [1, 2]\n"
	allowed := testing.AllocsPerRun(1, func() {
		if _, _, mistake := check([]string{"x.rp"}, []string{text}); mistake != nil {
			t.Errorf("it says %q", mistake.Says)
		}
	})
	if allowed > 100_000 {
		t.Errorf("checking it took %.0f pieces of memory", allowed)
	}
}
