package files

import (
	"io/fs"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/whaaaley/roleplay/src/reader"
	"github.com/whaaaley/roleplay/src/tree"
	"github.com/whaaaley/roleplay/src/words"
)

// unsettled are the words that mean two things today. Each gets another name for one of them, so this list only gets shorter.
var unsettled = []string{"each", "for", "from", "given", "take", "to"}

// blocks are what a word can stand in, each named after the word it begins with.
var blocks = []string{"file", "table", "role", "procedure", "function", "test", "query", "change"}

// ruled is one line of a table in docs/spec.md.
type ruled struct {
	cells []string
	line  int
}

func (r ruled) state() string { return r.cells[len(r.cells)-1] }

func (r ruled) reason() string { return r.cells[len(r.cells)-2] }

// names are the words between backticks in one cell.
func (r ruled) names(cell int) []string {
	var found []string
	for _, name := range regexp.MustCompile("`([^`]+)`").FindAllStringSubmatch(r.cells[cell], -1) {
		found = append(found, strings.ReplaceAll(name[1], `\|`, "|"))
	}
	return found
}

// spec reads docs/spec.md: the lines of each kind of table, by what stands over the first column.
func spec(t *testing.T) map[string][]ruled {
	t.Helper()
	text, err := os.ReadFile("../../docs/spec.md")
	if err != nil {
		t.Fatal(err)
	}
	found := map[string][]ruled{}
	var head string
	for i, line := range strings.Split(string(text), "\n") {
		if !strings.HasPrefix(line, "|") {
			head = ""
			continue
		}
		var cells []string
		for _, cell := range regexp.MustCompile(`(?:\\\||[^|])+`).FindAllString(line, -1) {
			cells = append(cells, strings.TrimSpace(cell))
		}
		if head == "" {
			head = cells[0]
			continue
		}
		if strings.HasPrefix(cells[0], "---") {
			continue
		}
		found[head] = append(found[head], ruled{cells, i + 1})
	}
	return found
}

// known gives every word of the table of words, with those that only stand inside of another, such as take.
func known() []string {
	all := map[string]bool{}
	for _, row := range words.Table() {
		all[row.Word] = true
		for _, take := range row.Takes {
			if take.Part == tree.Fixed {
				all[take.Word] = true
			}
		}
	}
	return slices.Sorted(maps.Keys(all))
}

// dictionary gives the words in the word lists of the other docs, but for the names that each app brings itself.
func dictionary(t *testing.T) []string {
	t.Helper()
	var found []string
	for _, name := range []string{"dictionary.md", "tests.md"} {
		text, err := os.ReadFile("../../docs/" + name)
		if err != nil {
			t.Fatal(err)
		}
		ours, _, _ := strings.Cut(string(text), "\n## Names from our apps\n")
		for _, row := range regexp.MustCompile("(?m)^\\| `([A-Za-z]+)` \\|").FindAllStringSubmatch(ours, -1) {
			found = append(found, row[1])
		}
	}
	return found
}

// stands says for each word in which blocks it can stand, and whether it does so yet. Those that mean two things are open, and work all the same.
func stands(lines []ruled) (places map[string][]string, built map[string]bool) {
	places, built = map[string][]string{}, map[string]bool{}
	for _, line := range lines {
		for _, word := range line.names(0) {
			places[word] = append(places[word], strings.Split(line.cells[2], ", ")...)
			built[word] = built[word] || line.state() == "built" || slices.Contains(unsettled, word)
		}
	}
	return places, built
}

func TestSpecGivesAReasonForEachRule(t *testing.T) {
	found := spec(t)
	for _, head := range []string{"Rule", "Word", "Name", "Block"} {
		if len(found[head]) == 0 {
			t.Errorf("docs/spec.md has no table under %s", head)
		}
	}
	for head, lines := range found {
		for _, line := range lines {
			if !slices.Contains([]string{"built", "proposed", "open"}, line.state()) {
				t.Errorf("line %d: %q is no state. It is built, proposed or open", line.line, line.state())
			}
			if missing := line.reason() == "None found"; missing && line.state() != "open" {
				t.Errorf("line %d: under %s a rule without a reason is open", line.line, head)
			}
		}
	}
}

// TestSpecLinksLeadSomewhere follows each link to the heading that a reason comes from.
func TestSpecLinksLeadSomewhere(t *testing.T) {
	for head, lines := range spec(t) {
		for _, line := range lines {
			for _, link := range regexp.MustCompile(`\]\(([^)#]+)#?([^)]*)\)`).FindAllStringSubmatch(line.reason(), -1) {
				text, err := os.ReadFile(filepath.Join("../../docs", link[1]))
				if err != nil {
					t.Errorf("line %d, under %s: %v", line.line, head, err)
					continue
				}
				found := link[2] == ""
				for _, heading := range regexp.MustCompile(`(?m)^#+ (.+)$`).FindAllStringSubmatch(string(text), -1) {
					anchor := regexp.MustCompile(`[^a-z0-9 _-]`).ReplaceAllString(strings.ToLower(heading[1]), "")
					found = found || strings.ReplaceAll(anchor, " ", "-") == link[2]
				}
				if !found {
					t.Errorf("line %d: %s has no heading %s", line.line, link[1], link[2])
				}
			}
		}
	}
}

func TestSpecGivesEachWordOneMeaning(t *testing.T) {
	means := map[string]int{}
	found := spec(t)
	for _, line := range slices.Concat(found["Word"], found["Name"]) {
		for _, word := range line.names(0) {
			means[word]++
			if slices.Contains(unsettled, word) && line.state() != "open" {
				t.Errorf("line %d: %s means two things, so each of them is open", line.line, word)
			}
		}
	}
	for _, word := range slices.Concat(known(), dictionary(t)) {
		if means[word] == 0 {
			t.Errorf("docs/spec.md has no line for %s", word)
		}
	}
	for word, count := range means {
		if count > 2 || count > 1 && !slices.Contains(unsettled, word) {
			t.Errorf("%s has %d meanings. Give one of them another word", word, count)
		}
	}
	for _, word := range unsettled {
		if means[word] < 2 {
			t.Errorf("%s has one meaning now, so it goes off the list", word)
		}
	}
}

func TestSpecSaysWhereEachWordStands(t *testing.T) {
	found := spec(t)
	places, _ := stands(found["Word"])
	refused := map[string]int{}
	for _, line := range found["Block"] {
		for _, block := range strings.Split(line.cells[0], ", ") {
			if !slices.Contains(blocks, block) {
				t.Errorf("line %d: %q is no block", line.line, block)
			}
			for _, word := range line.names(1) {
				refused[block+" "+word]++
			}
		}
	}
	for word, where := range places {
		for _, block := range where {
			if !slices.Contains(blocks, block) {
				t.Errorf("%s stands in %q, which is no block", word, block)
			}
		}
	}
	for _, block := range blocks {
		for _, word := range known() {
			count := refused[block+" "+word]
			if stands := slices.Contains(places[word], block); stands && count > 0 {
				t.Errorf("%s stands in a %s and is refused there", word, block)
			} else if !stands && count != 1 {
				t.Errorf("%d lines say why %s can't stand in a %s", count, word, block)
			}
		}
	}
}

// uses gives the words in a tree that the table of words knows.
func uses(node *tree.Node, table map[string]tree.Row, met func(string)) {
	if node == nil {
		return
	}
	row, ours := table[node.Word]
	if ours && (node.Kind == tree.Phrase || node.Kind == tree.Symbol || node.Kind == tree.Brackets) {
		met(node.Word)
		for i, take := range row.Takes {
			// The type of a function stands behind gives, and both can be left out.
			if take.Part == tree.Fixed && (!take.Rest || i < len(node.Parts)) {
				met(take.Word)
			}
		}
	}
	if node.Kind == tree.Brackets && node.Of != nil && node.Of.Kind == tree.Name && table[node.Of.Word].Calls {
		met(node.Of.Word)
	}
	uses(node.Of, table, met)
	for _, part := range slices.Concat(node.Parts, node.Block) {
		uses(part, table, met)
	}
}

// programs gives the files of each program that the checker lets through: those in testdata, and those of programs.txt.
func programs(t *testing.T) []string {
	t.Helper()
	folders := map[string][]string{}
	err := filepath.WalkDir("../../testdata", func(path string, _ fs.DirEntry, err error) error {
		if filepath.Ext(path) == ending {
			folders[filepath.Dir(path)] = append(folders[filepath.Dir(path)], path)
		}
		return err
	})
	if err != nil {
		t.Fatal(err)
	}
	var texts []string
	for _, paths := range folders {
		for _, path := range paths {
			text, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			texts = append(texts, string(text))
		}
	}
	for _, name := range []string{"testdata/programs.txt", "testdata/folders.txt"} {
		together, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		for _, entry := range strings.Split("\n"+string(together), "\n# ")[1:] {
			_, text, _ := strings.Cut(entry, "\n")
			text = regexp.MustCompile(`(?m)^= .*\n?`).ReplaceAllString(text, "")
			var paths, files []string
			for _, file := range strings.Split("\n"+text, "\n@ ") {
				path, rest, several := strings.Cut(file, "\n")
				if strings.HasPrefix(text, "@ ") && strings.TrimSpace(file) == "" {
					continue
				}
				if !several || path == "" {
					path, rest = "x"+ending, file
				}
				paths, files = append(paths, path), append(files, rest)
			}
			if _, _, mistake := check(paths, files); mistake == nil {
				texts = append(texts, files...)
			}
		}
	}
	return texts
}

func TestSpecHoldsForEachProgram(t *testing.T) {
	places, built := stands(spec(t)["Word"])
	table := map[string]tree.Row{}
	for _, row := range words.Table() {
		table[row.Word] = row
	}
	met := map[string]bool{}
	for _, text := range programs(t) {
		file, mistake := reader.Read(text, words.Table())
		if mistake != nil {
			t.Fatal(mistake)
		}
		for _, line := range file.Lines {
			block := line.Word
			if !slices.Contains(blocks, block) {
				block = "file"
			}
			met["file "+line.Word] = true
			uses(line, table, func(word string) {
				if word != line.Word {
					met[block+" "+word] = true
				}
			})
		}
	}
	for _, block := range blocks {
		for _, word := range known() {
			says := slices.Contains(places[word], block)
			if met[block+" "+word] && !says {
				t.Errorf("a program has %s in a %s, and docs/spec.md says that it can't", word, block)
			}
			if says && built[word] && pieces[word] != "" && around[block] != "" && refusal(block, pieces[word]) == nil {
				met[block+" "+word] = true
			}
			if says && built[word] && !met[block+" "+word] && block != "query" && block != "change" {
				t.Errorf("docs/spec.md lets %s stand in a %s, and no program shows it", word, block)
			}
		}
	}
}

// before stands in front of each block that a word is tried in.
const before = `table User
  name: text(1 to 50)

  can
    read: signedIn

caller signedIn { knownUser }

use login for knownUser
use memory for read, save, list, saveOnce, remove, together

table Note
  owner: User
  title: text(1 to 256)

  can
    read: owner
    add: owner
    edit(title): owner
    remove: owner

table Mark
  owner: User
  note: partOf Note
  unique(owner, note)

  can
    read: owner
    add: owner

function one()
  return 1

test "One is one"
  expect one() == 1

`

// around is each block with room for one more line, where %s stands. With "const extra = 1" there, or a line of its own kind, it is let through.
var around = map[string]string{
	"file":      "%s\n",
	"table":     "table Other\n  owner: User\n  size: number(0 to 9)\n  %s\n\n  can\n    read: owner\n",
	"role":      "role helper(n: Note.id) from Note where { id: n } take owner\n  %s\n",
	"procedure": "procedure look(id: Note.id)\n  fails: \"No.\"\n  only:\n    edits Note where { id }\n    adds Note where { owner: me }\n    adds Mark where { owner: me }\n\n  const found = read Note where { id } pick { title }\n  if (found == Nothing) return NotFound\n\n  %s\n  return Done\n\ntest \"Somebody looks\"\n  const mia = new User { name: \"Mia\" }\n  save mia\n  const note = new Note { owner: mia.id, title: \"a\" }\n  save note\n  expect mia asks look(note.id) == Done\n",
	"function":  "function work(id: number(0 to 9))\n  %s\n  return 1\n",
	"test":      "procedure look(id: Note.id)\n  fails: \"No.\"\n\n  const found = read Note where { id } pick { title }\n  if (found == Nothing) return NotFound\n  return Done\n\ntest \"Somebody looks\"\n  const mia = new User { name: \"Mia\" }\n  save mia\n  const note = new Note { owner: mia.id, title: \"a\" }\n  save note\n  const id = note.id\n\n  %s\n  expect mia asks look(id) == Done\n",
}

// fillers are lines that each block lets through, so a refusal is about the word that is tried there.
var fillers = map[string]string{"file": "enum Kind { a, b }", "table": "more: text(0 to 9)", "role": "", "procedure": "const extra = 1", "function": "const extra = 1", "test": "const extra = 1"}

// pieces has one line for each word, as it is written where the word can stand.
var pieces = map[string]string{
	"function": "function two()\n  return 2", "role": "role other(n: Note.id) from Note where { id: n } take owner", "from": "from notes take { Note }", "take": "from notes take { Note }",
	"use": "use memory for count", "test": "test \"More\"\n  expect one() == 1", "gives": "gives size: number(0 to 9)", "if": "if (1 == one())\n  const x = 1", "for": "for (item of [1, 2])\n  const x = item",
	"expect": "expect one() == 1", "given": "given now = \"2030-02-01\"", "limit": "const x = [1, 2] limit 1", "newest": "const x = list Note newest limit 1 pick { title }",
	"table": "table More\n  owner: User\n\n  can\n    read: owner", "procedure": "procedure more()\n  who: signedIn\n  fails: \"No.\"\n\n  return Done\n\ntest \"More\"\n  const mia = new User { name: \"Mia\" }\n  save mia\n  expect mia asks more() == Done",
	"enum": "enum Kind { a, b }", "caller": "caller other { knownUser }", "can": "can\n  read: owner", "always": "always\n  size > 0",
	"together": "together\n  save new Note { owner: me, title: \"a\" }", "const": "const x = 1", "save": "save new User { name: \"Ana\" }", "saveOnce": "saveOnce new Mark { owner: me, note: id }",
	"remove": "remove note", "return": "if (1 == one()) return Done", "read": "const x = read Note where { id } pick { title }", "list": "const x = list Note limit 1 pick { title }", "count": "const x = count Note",
	"new": "const x = new User { name: \"Ana\" }", "partOf": "note: partOf Note", "optional": "note: optional Note", "private": "note: private text(0 to 9)", "in": "const x = 1 in [1, 2]",
	"edits": "only: edits Note where { id }", "removes": "only: removes Note where { id }", "adds": "only: adds Note where { owner: me }",
	"Refused": "const x = Refused \"No.\"", "AlreadyDone": "const x = AlreadyDone []", "where": "const x = [{ a: 1 }] where { a: 1 }", "with": "const x = { a: 1 } with { a: 2 }", "pick": "const x = { a: 1, b: 2 } pick { a }",
	"*": "const x = 1 * 2", "/": "const x = 1 / 2", "%": "const x = 1 % 2", "+": "const x = 1 + 2", "-": "const x = 2 - 1", "to": "more: number(1 to 2)", "asks": "const x = mia asks look(id)\nexpect x == Done",
	"each": "const x = each (item of [1, 2], item + 1)", "==": "const x = 1 == 2", "!=": "const x = 1 != 2", "<": "const x = 1 < 2", "<=": "const x = 1 <= 2", ">": "const x = 1 > 2", ">=": "const x = 1 >= 2",
	"&&": "const x = 1 == 2 && 2 == 1", "||": "const x = 1 == 2 || 2 == 1", "of": "const x = sum (item of [1, 2], item)", "=": "const x = 1",
	"query": "query found()\n  gives size: number(0 to 9)", "change": "change Note(old: Note)\n  return Nothing", "notify": "notify me about { title: \"a\" }", "about": "notify me about { title: \"a\" }",
	"log": "log \"a\"", "stream": "return stream Note limit 1 pick { title }", "address": "const x = address \"a\"", "copyFiles": "const x = copyFiles \"a\"", "sends": "expect sends mia { title: \"a\" }",
}

// refusal says what is wrong with a block that has this line in it, or nothing.
func refusal(block, piece string) *tree.Mistake {
	head, _, _ := strings.Cut(around[block], "%s")
	in := head[strings.LastIndex(head, "\n")+1:]
	_, _, mistake := check([]string{"x" + ending}, []string{before + strings.Replace(around[block], "%s", strings.ReplaceAll(piece, "\n", "\n"+in), 1)})
	return mistake
}

// heads stand only in the first lines of a block or of a file, and "around" has room further down.
var heads = []string{"from", "take", "gives", "edits", "removes", "adds"}

func TestSpecHoldsForTheChecker(t *testing.T) {
	for block, filler := range fillers {
		if mistake := refusal(block, filler); mistake != nil {
			t.Fatalf("a %s is refused before any word is tried in it: %s", block, mistake)
		}
	}
	places, built := stands(spec(t)["Word"])
	for _, word := range known() {
		if pieces[word] == "" {
			t.Errorf("no piece shows how %s is written", word)
			continue
		}
		through := slices.Contains(heads, word)
		for block := range around {
			mistake := refusal(block, pieces[word])
			through = through || mistake == nil
			if mistake == nil && !slices.Contains(places[word], block) {
				t.Errorf("the checker lets %s stand in a %s, and docs/spec.md says that it can't", word, block)
			}
		}
		if built[word] && !through {
			t.Errorf("the piece for %s is let through nowhere, so it shows nothing", word)
		}
	}
}
