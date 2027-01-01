package reader_test

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/whaaaley/roleplay/src/reader"
	"github.com/whaaaley/roleplay/src/tree"
	"github.com/whaaaley/roleplay/src/words"
)

// drawn writes a tree on one line: ( ) around what belongs together, the word first.
func drawn(node *tree.Node) string {
	parts := []string{node.Word}
	switch node.Kind {
	case tree.Name, tree.Number:
		return node.Word
	case tree.Text:
		return `"` + node.Word + `"`
	case tree.Label:
		parts[0] += ":"
	case tree.Phrase, tree.Brackets, tree.Symbol:
	}
	if node.Of != nil {
		parts = append(parts, "<"+drawn(node.Of)+">")
	}
	for _, part := range node.Parts {
		parts = append(parts, drawn(part))
	}
	for _, line := range node.Block {
		parts = append(parts, "/ "+drawn(line))
	}
	return "(" + strings.Join(parts, " ") + ")"
}

func read(t *testing.T, text string) string {
	t.Helper()
	file, mistake := reader.Read(text, words.Table())
	if mistake != nil {
		t.Fatalf("%q: %v", text, mistake)
	}
	var lines []string
	for _, line := range file.Lines {
		lines = append(lines, drawn(line))
	}
	return strings.Join(lines, "\n")
}

func TestEveryExampleInTheDocsIsRead(t *testing.T) {
	paths, err := filepath.Glob("../../docs/*.md")
	if err != nil {
		t.Fatal(err)
	}
	examples := 0
	for _, path := range paths {
		// The sketch for screens isn't decided, so its words are in no table.
		if filepath.Base(path) == "frontend.md" {
			continue
		}
		text, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		for _, example := range regexp.MustCompile("(?ms)^```lang\n(.*?)^```").FindAllStringSubmatch(string(text), -1) {
			examples++
			if _, mistake := reader.Read(example[1], words.Table()); mistake != nil {
				t.Errorf("%s: %v\n%s", filepath.Base(path), mistake, strings.Split(example[1], "\n")[mistake.Place.Line-1])
			}
		}
	}
	if examples < 30 {
		t.Errorf("only %d examples were found", examples)
	}
}

func TestReadsAsDocsStructureSays(t *testing.T) {
	for text, want := range map[string]string{
		`const a = "Hello " + name + "!"`: `(const (= a (+ (+ "Hello " name) "!")))`,
		`const a = 9 - 3 - 2`:             `(const (= a (- (- 9 3) 2)))`,
		`const a = 1 + 2 * 3`:             `(const (= a (+ 1 (* 2 3))))`,
		`const a = -b * c`:                `(const (= a (* (- b) c)))`,
		`const a = 1 to n + 1`:            `(const (= a (to 1 (+ n 1))))`,
		`const a = list Share where { receiver: me } newest limit 100 pick { message, readAt }`: `(const (= a (pick <(limit <(newest <(where <(list Share)> ({ (receiver: me)))>)> 100)> ({ message readAt))))`,
		`const a = (a + b) limit 3`:                                           `(const (= a (limit <(( (+ a b))> 3)))`,
		`const a = every (item of items, item in friends)`:                    `(const (= a (( <every> (of item items) (in item friends))))`,
		`expect !(a == b) && c`:                                               `(expect (&& (! (( (== a b))) c))`,
		`expect read Note where { id } pick { id } == Nothing`:                `(expect (== (pick <(where <(read Note)> ({ id))> ({ id)) Nothing))`,
		`given now = "2030-02-01"`:                                            `(given (= now "2030-02-01"))`,
		`given !copyFiles`:                                                    `(given (! copyFiles))`,
		`given article: Bookmark, asker: User`:                                `(given (article: Bookmark) (asker: User))`,
		`read(name): self(id)`:                                                `(read: <(( name)> (( <self> id))`,
		`role: role`:                                                          `(role: role)`,
		`count: count Share where { bookmark }`:                               `(count: (where <(count Share)> ({ bookmark)))`,
		`edit(role to TeamRole.reader): editor(team)`:                         `(edit: <(( (to role (. TeamRole reader)))> (( <editor> team))`,
		`atMost: 20 each hour`:                                                `(atMost: (each 20 hour))`,
		`role editor(t: Team.id) from TeamMember where { team: t } take user`: `(role (( <editor> (t: (. Team id))) (where <TeamMember> ({ (team: t))) user)`,
		`use memory for save, read, list`:                                     `(use memory save read list)`,
		`return { team, user, role }`:                                         `(return ({ team user role))`,
		`return Refused "No."`:                                                `(return (Refused "No."))`,
		`return Refused`:                                                      `(return Refused)`,
		`if (a) return b`:                                                     `(if (( a) / (return b))`,
		"if (a)\n  return b":                                                  `(if (( a) / (return b))`,
		"const a = [\n1,\n   2\n]":                                            `(const (= a ([ 1 2)))`,
		"for (n of ns)\n  if (n == 1) return n\n\n// no\n  save n\nsave a":    "(for (( (of n ns)) / (if (( (== n 1)) / (return n)) / (save n))\n(save a)",
		`function total(items: { price: number(0 to 9) }[0 to 100]) gives number(0 to 9)`: `(function (( <total> (items: ([ <({ (price: (( <number> (to 0 9))))> (to 0 100)))) (( <number> (to 0 9)))`,
	} {
		if got := read(t, text); got != want {
			t.Errorf("%s\n got %s\nwant %s", text, got, want)
		}
	}
}

func TestRefuses(t *testing.T) {
	for text, want := range map[string]string{
		"const a = b == c == d":             "== and == can't stand in one row",
		"const a = b && c || d":             "&& and || together need parentheses",
		"const a = 1 to 2 to 3":             "to and to can't stand in one row",
		"const a = a + b limit 3":           "+ beside limit needs parentheses",
		"const a = (1 + 2":                  "a bracket is still open",
		"const a = (1]":                     "can't stand here",
		"const a = 1 +":                     "a value is missing here, before the end of the line",
		"const a = 1 2":                     `"2" can't stand here`,
		"const":                             "behind const stands a value",
		"for (n of ns)":                     "stand below it",
		"for (n of ns)\n   save n":          "stands 3 spaces further in",
		"save a\n  save b":                  "nothing can stand further in",
		"for (n of ns)\n    save n":         "stands 4 spaces further in",
		"if (a) return b\n  save c":         "nothing can stand further in",
		"  save a":                          "the first line begins without spaces",
		"for (n of ns)\n\tlog n":            "a tab can't stand here",
		`save "a`:                           "no quote at its end",
		"save 3x":                           "a number has only digits",
		"save 007":                          "doesn't begin with 0",
		"save é":                            `"é" can't stand here`,
		"save \xff":                         "isn't text in UTF-8",
		"test a\n  expect b":                "a text in quotes",
		"save a limit":                      "a number, a name or ( )",
		"save a.":                           "behind a dot stands a name",
		strings.Repeat("(", 10001):          "too long",
		"save " + strings.Repeat("(", 9000): "still open",
	} {
		_, mistake := reader.Read(text, words.Table())
		if mistake == nil || !strings.Contains(mistake.Says, want) {
			t.Errorf("%.60q: got %v, want %q", text, mistake, want)
		}
	}
}

func FuzzNothingCrashesIt(f *testing.F) {
	for _, text := range []string{"for (n of 1 to 5)\n  save asText(n)", "read(name): self(id)", "given !a, b: C", "((((", "a.b(c)[d]{e}", "- - ! x limit 3"} {
		f.Add(text)
	}
	f.Fuzz(func(t *testing.T, text string) {
		_, mistake := reader.Read(text, words.Table())
		if mistake == nil {
			return
		}
		if lines := strings.Split(text, "\n"); mistake.Place.Line < 1 || mistake.Place.Line > len(lines) {
			t.Errorf("line %d of %d", mistake.Place.Line, len(lines))
		}
	})
}

// With work that grows by the square of the length, this would take minutes.
func TestLongSpacesAreReadQuickly(t *testing.T) {
	file, mistake := reader.Read("\"ä€\" +"+strings.Repeat(" ", 2_000_000)+"§", words.Table())
	if mistake == nil || file.Lines != nil {
		t.Fatal("§ was read")
	}
	if want := 7 + 2_000_000; mistake.Place.Column != want {
		t.Errorf("the mistake is at column %d and not %d", mistake.Place.Column, want)
	}
}
