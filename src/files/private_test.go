package files

import (
	"strings"
	"testing"
)

// TestGoingOut returns a list that was picked by a private field.
func TestGoingOut(t *testing.T) {
	const program = `use memory for read, list
use login for knownUser

caller signedIn { knownUser }

table User
  name: text(1 to 50)

  can
    read: signedIn

table Note
  owner: User
  title: text(0 to 50)
  hidden: private boolean

  can
    read: owner

procedure try()
  fails: "Failed."

  const page = list Note limit 9 pick { title, hidden }
  const few = page.rows where { hidden: true } pick { title }
  const all = { few, many: length(few) }
  const box = { inner: { title: "A", many: length(few) }, open: 1 }
  RETURN

test "It works"
  const mia = new User { name: "Mia" }
  save mia

  const answer = mia asks try()

  expect answer == Worked
`
	for gives, why := range map[string]string{
		"return { few }":                                                        "",
		"return { many: length(few) }":                                          "",
		"return { more: all.few }":                                              "",
		"return all pick { few, many }":                                         "",
		"return { all: all pick { few } }":                                      "",
		"return box pick { open }":                                              "",
		"return box pick { inner { title } }":                                   "",
		"return box pick { inner { title, many } }":                             "",
		"const part = box pick { inner { title } }\n  return part":              "",
		"const part = box pick { inner { title } }\n  return { part }":          "",
		"const part = box pick { inner { title, many } }\n  return part":        "inner in this is private, so the return has to name it, such as pick { inner }",
		"return box pick { inner }":                                             "many in inner is private, so the return has to name it, such as inner { many }",
		"return { box: box pick { inner } }":                                    "many in inner is private, so the return has to name it, such as inner { many }",
		"return { rows: page.rows pick { title }, more: [box] pick { inner } }": "many in inner is private, so the return has to name it, such as inner { many }",
		"return { inner: box.inner }":                                           "many in this is private, so the return has to name it, such as pick { many }",
		"return all":                                                            "few in this is private, so the return has to name it, such as pick { few }",
		"return { all }":                                                        "few in this is private, so the return has to name it, such as pick { few }",
		"return all with { few: [] }":                                           "many in this is private, so the return has to name it, such as pick { many }",
		"return { rows: page.rows pick { title }, more: [all] }":                "few in this is private, so the return has to name it, such as pick { few }",
	} {
		t.Run(gives, func(t *testing.T) {
			_, _, mistake := check([]string{"x.rp"}, []string{strings.Replace(program, "RETURN", gives, 1)})
			got := ""
			if mistake != nil {
				got = mistake.Says
			}
			if got != why {
				t.Errorf("it says %q", got)
			}
		})
	}
}

// TestPrivate stores what is made of a private value in a field that everybody may read.
func TestPrivate(t *testing.T) {
	const program = `use memory for read, list, count, save
use login for knownUser

caller signedIn { knownUser }

table User
  name: text(1 to 50)

  can
    read: signedIn

table Note
  owner: User
  title: text(0 to 50)
  done: boolean
  many: number(0 to 9007199254740991)
  few: number(0 to 9)
  memo: private text(0 to 50)
  hidden: private boolean
  key: secret
  unique(title)
  unique(memo)

  can
    read: owner
    edit: owner

function same(is: boolean)
  return is

procedure try(id: Note.id, by: Note.title)
  fails: "Failed."
  only: edit Note where { id }

  const found = read Note where { id } pick { title, done, memo, hidden, many }
  if (found == Nothing) return NotFound
  const page = list Note limit 9 pick { title, memo, hidden, done, few }
  const sets = page.rows pick { title, memo, hidden, done, few }
  const open = page.rows pick { title, done, few }
  STEPS
  return Done

test "It works"
  const mia = new User { name: "Mia" }
  save mia
  const note = new Note { owner: mia.id, title: "A", done: false, many: 0, few: 0, memo: "", hidden: false }
  save note

  const answer = mia asks try(note.id, "B")

  expect answer == Done
`
	for steps, private := range map[string]bool{
		"save found with { done: found.hidden }":                                                                                                             true,
		"const is = found.hidden\n  save found with { done: is }":                                                                                            true,
		"save found with { done: !found.hidden }":                                                                                                            true,
		"save found with { done: found.done && found.hidden }":                                                                                               true,
		"save found with { done: same(found.hidden) }":                                                                                                       true,
		"const all = { is: found.hidden }\n  save found with { done: all.is }":                                                                               true,
		"save found with { done: every (n of sets, n.hidden) }":                                                                                              true,
		"save found with { done: found.hidden == true }":                                                                                                     false,
		"save found with { done: found.memo == \"\" }":                                                                                                       false,
		"save found with { done: every (n of sets, n.memo == \"\") }":                                                                                        false,
		"save found with { done: same(found.done) }":                                                                                                         false,
		"save found with { many: length(page.rows where { hidden: true }) }":                                                                                 true,
		"save found with { many: length(sets where { hidden: true }) }":                                                                                      true,
		"save found with { many: length(sets where { hidden: true } pick { title }) }":                                                                       true,
		"save found with { many: length(sets where { title: found.memo }) }":                                                                                 true,
		"const memos = [found.memo]\n  save found with { many: length(sets where { title: in memos }) }":                                                     true,
		"save found with { many: length(each (n of sets where { hidden: true }, n.title)) }":                                                                 true,
		"save found with { many: sum (n of sets where { hidden: true }, n.few) }":                                                                            true,
		"save found with { many: length((sets where { hidden: true }) where { done: true }) }":                                                               true,
		"save found with { many: length(open limit length(found.memo)) }":                                                                                    true,
		"const few = sets where { hidden: true }\n  if (few == []) return NotFound\n  const one = first(few)\n  save found with { title: one.title }":        true,
		"const few = page.rows where { hidden: true }\n  if (few == []) return NotFound\n  const one = first(few)\n  save found with { title: one.title }":   true,
		"const few = list Note where { hidden: true } limit 5 pick { title }\n  save found with { many: length(few.rows) }":                                  true,
		"save found with { many: count Note where { hidden: true } }":                                                                                        true,
		"const few = list Note limit (1 + length(found.memo)) pick { title }\n  save found with { many: length(few.rows) }":                                  true,
		"const few = list Note limit (1 + length(found.title)) pick { title }\n  save found with { many: length(few.rows) }":                                 false,
		"const other = read Note where { title: found.memo } pick { done }\n  if (other == Nothing) return NotFound\n  save found with { done: other.done }": true,
		"const other = read Note where { memo: by } pick { done }\n  if (other == Nothing) return NotFound\n  save found with { done: other.done }":          true,
		"const other = read Note where { title: by } pick { done }\n  if (other == Nothing) return NotFound\n  save found with { done: other.done }":         false,
		"save found with { done: every (n of sets where { hidden: true }, n.done) }":                                                                         true,
		"save found with { done: every (n of open where { done: true }, n.few == 1) }":                                                                       false,
		"save found with { many: count Note where { done: true } }":                                                                                          false,
		"save found with { many: length(open where { done: true }) }":                                                                                        false,
		"save found with { many: length(open where { title: by }) }":                                                                                         false,
		"save found with { many: length(sets pick { title }) }":                                                                                              false,
		"save found with { many: length(open) }":                                                                                                             false,
		"save found with { many: sum (n of open, n.few) }":                                                                                                   false,
		"save found with { title: \"abc\" limit length(found.memo) }":                                                                                        true,
		"save found with { title: found.memo limit 2 }":                                                                                                      true,
		"save found with { title: found.title limit 2 }":                                                                                                     false,
		"save found with { memo: found.memo limit 2, hidden: every (n of sets, n.hidden) }":                                                                  false,
	} {
		t.Run(steps, func(t *testing.T) {
			_, _, mistake := check([]string{"x.rp"}, []string{strings.Replace(program, "STEPS", steps, 1)})
			if mistake != nil && !strings.HasPrefix(mistake.Says, "this is private, and ") {
				t.Fatalf("line %d: %s", mistake.Place.Line, mistake.Says)
			}
			if private != (mistake != nil) {
				t.Errorf("it is taken for private: %v", mistake != nil)
			}
		})
	}
}

// TestPrivateReference returns what stands behind a private field that points to another row.
func TestPrivateReference(t *testing.T) {
	const program = `use memory for read, list
use login for knownUser

caller signedIn { knownUser }

table User
  name: text(1 to 50)

  can
    read: signedIn

function boxed(memo: text(0 to 50))
  return { box: { memo, title: "A" }, more: [memo] }

table Box
  owner: User
  title: text(0 to 50)
  memo: private text(0 to 50)

  can
    read: owner

table Note
  owner: User
  hidden: private boolean
  box: private Box

  can
    read: owner

procedure try(id: Note.id)
  fails: "Failed."

  const found = read Note where { id } pick { id, box { title, memo } }
  if (found == Nothing) return NotFound
  const page = list Note limit 9 pick { hidden, box { title, memo } }
  const few = page.rows where { hidden: true }
  const sets = few pick { box { title, memo } }
  if (few == []) return NotFound
  const one = first(few)
  const boxes = list Box limit 3 pick { memo }
  if (boxes.rows == []) return NotFound
  const hers = first(boxes.rows)
  const made = boxed(hers.memo)
  RETURN

test "It works"
  const mia = new User { name: "Mia" }
  save mia
  const box = new Box { owner: mia.id, title: "A", memo: "B" }
  save box
  const note = new Note { owner: mia.id, hidden: true, box: box.id }
  save note

  const answer = mia asks try(note.id)

  expect answer == Worked
`
	const why = "memo in box is private, so the return has to name it, such as box { memo }"
	for gives, why := range map[string]string{
		"return found pick { box }":                        why,
		"return found pick { box { title, memo } }":        "",
		"return found pick { box { title } }":              "",
		"return one pick { box }":                          why,
		"return { memos: each (n of boxes.rows, n.memo) }": "",
		"const none = each (n of few, {})\n  if (none == []) return NotFound\n  const all = { box: first(none) }\n  return all pick { box }": "",
		"const none = each (n of few, {})\n  if (none == []) return NotFound\n  return { box: first(none) }":                                 "",
		"return made pick { more }":                                                 "",
		"return made pick { box { memo } }":                                         "",
		"return made pick { box }":                                                  "something private is in box, so the return has to name its fields, such as box { memo }",
		"return { box: made.box }":                                                  "something private is in this, so the return has to name its fields, such as pick { name }",
		"return one pick { box { memo } }":                                          "",
		"return { sets: sets pick { box } }":                                        why,
		"return { sets: sets pick { box { memo } } }":                               "",
		"return { rows: few pick { box } }":                                         why,
		"const all = found pick { box { title } }\n  return all pick { box }":       "something private is in box, so the return has to name its fields, such as box { title }",
		"const all = found pick { box { title, memo } }\n  return all pick { box }": why,
	} {
		t.Run(gives, func(t *testing.T) {
			_, _, mistake := check([]string{"x.rp"}, []string{strings.Replace(program, "RETURN", gives, 1)})
			got := ""
			if mistake != nil {
				got = mistake.Says
			}
			if got != why {
				t.Errorf("it says %q", got)
			}
		})
	}
}
