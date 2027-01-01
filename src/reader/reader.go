// Package reader turns the text of a file into a tree. It knows no word of the language, only the table it is handed.
package reader

import (
	"fmt"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/whaaaley/roleplay/src/tree"
)

// File is what was read.
type File struct {
	Lines []*tree.Node
	// Open says that the text could go on: brackets are open, or a line can still get a block.
	Open bool
	// Brackets says that it is open because of brackets.
	Brackets bool
}

// deepest is how far blocks can stand inside each other.
const deepest = 100

// line is one line of the file, or several that brackets hold together.
type line struct {
	tokens []token
	indent int
}

func fail(place tree.Place, says string, with ...any) {
	panic(&tree.Mistake{Place: place, Says: fmt.Sprintf(says, with...)})
}

// Read reads a whole text. File says whether it could go on, also when there is a mistake.
func Read(text string, table []tree.Row) (file File, mistake *tree.Mistake) {
	defer func() {
		if caught := recover(); caught != nil {
			found, ours := caught.(*tree.Mistake)
			if !ours {
				panic(caught)
			}
			mistake = found
		}
	}()
	if !utf8.ValidString(text) {
		fail(invalid(text), "this isn't text in UTF-8")
	}
	lines, open := gather(text)
	if open {
		file.Open, file.Brackets = true, true
		first := lines[len(lines)-1].tokens
		fail(first[len(first)-1].place, "a bracket is still open")
	}
	r := &reader{rows: map[stand]tree.Row{}, lines: lines}
	for _, row := range table {
		r.rows[stand{row.Word, row.Stand}] = row
	}
	if len(lines) > 0 && lines[0].indent > 0 {
		fail(lines[0].tokens[0].place, "the first line begins without spaces")
	}
	file.Lines = r.block(0, &file.Open)
	return file, nil
}

// invalid finds the first byte that belongs to no letter.
func invalid(text string) tree.Place {
	place := tree.Place{Line: 1, Column: 1}
	for at, letter := range text {
		if letter == utf8.RuneError && !strings.HasPrefix(text[at:], string(utf8.RuneError)) {
			break
		}
		place.Column++
		if letter == '\n' {
			place = tree.Place{Line: place.Line + 1, Column: 1}
		}
	}
	return place
}

// gather puts lines together where brackets are open at the end of one, and leaves out the empty ones.
func gather(text string) (lines []line, open bool) {
	depth := 0
	for i, raw := range strings.Split(text, "\n") {
		raw = strings.TrimSuffix(raw, "\r")
		tokens := split(raw, i+1)
		if len(tokens) == 0 {
			continue
		}
		if depth > 0 {
			last := &lines[len(lines)-1]
			last.tokens = append(last.tokens, tokens...)
			if len(last.tokens) > most {
				fail(tokens[0].place, "this line is too long to read")
			}
		} else {
			lines = append(lines, line{tokens, tokens[0].place.Column - 1})
		}
		for _, t := range tokens {
			if t.sort != sign {
				continue
			}
			if strings.Contains("([{", t.text) {
				depth++
			}
			if strings.Contains(")]}", t.text) {
				depth = max(0, depth-1)
			}
		}
	}
	return lines, depth > 0
}

type stand struct {
	word  string
	stand tree.Stand
}

type reader struct {
	rows  map[stand]tree.Row
	lines []line
	next  int // the line to read next
	line  []token
	at    int // the token to read next
	// promises says that the lines to read next stand below only:.
	promises bool
}

// block reads the lines that stand at this indent.
func (r *reader) block(indent int, open *bool) []*tree.Node {
	var nodes []*tree.Node
	for r.next < len(r.lines) && r.lines[r.next].indent == indent {
		r.line, r.at = r.lines[r.next].tokens, 0
		place := r.line[0].place
		r.next++
		node, under := r.wholeLine()
		node.Last = r.line[len(r.line)-1].place.Line
		nodes = append(nodes, node)
		last := r.next == len(r.lines)
		*open = last && under != tree.Nothing
		deeper := !last && r.lines[r.next].indent > indent
		if !deeper {
			if under == tree.Something || under == tree.OrReturn {
				fail(place, "the lines that belong to this one stand below it, two spaces further in")
			}
			continue
		}
		first := r.lines[r.next]
		if under == tree.Nothing {
			fail(first.tokens[0].place, "nothing can stand further in below the line before")
		}
		if first.indent != indent+2 {
			fail(first.tokens[0].place, "this line stands %d spaces further in, and it has to be two", first.indent-indent)
		}
		if indent/2 == deepest {
			fail(first.tokens[0].place, "this is too deep inside other blocks")
		}
		r.promises = begins(r.line, "only")
		node.Block = r.block(indent+2, open)
		r.promises = false
		if r.next < len(r.lines) && r.lines[r.next].indent > indent {
			fail(r.lines[r.next].tokens[0].place, "this line stands at no block that is open")
		}
	}
	return nodes
}

func (r *reader) peek() token {
	if r.at < len(r.line) {
		return r.line[r.at]
	}
	last := r.line[len(r.line)-1]
	last.place.Column += utf8.RuneCountInString(last.text)
	if last.sort == quoted {
		last.place.Column += 2
	}
	return token{end, "", last.place}
}

func (r *reader) is(text string) bool {
	t := r.peek()
	return (t.sort == sign || t.sort == word) && t.text == text
}

func (r *reader) expect(text, says string) token {
	t := r.peek()
	if !r.is(text) {
		fail(t.place, "%s", says)
	}
	r.at++
	return t
}

func (r *reader) done() {
	if t := r.peek(); t.sort != end {
		fail(t.place, "%s can't stand here", shown(t))
	}
}

// known ends a line like done. When only the first word of it could be read, that word is what is wrong, and not the one behind it.
func (r *reader) known() {
	first, promised := 0, r.promises
	if begins(r.line, "only") {
		promised, first = true, 2
	}
	t := r.peek()
	if r.at == first+1 && r.line[first].sort == word && t.sort != end && t.sort != sign {
		if promised {
			fail(r.line[first].place, "a promise begins with add, edit or remove")
		}
		fail(r.line[first].place, "%s begins no line, so %s can't stand behind it", r.line[first].text, shown(t))
	}
	r.done()
}

// begins says whether a line has this name and a colon in front.
func begins(line []token, name string) bool {
	return len(line) > 1 && line[0].text == name && line[0].sort == word && line[1].sort == sign && line[1].text == ":"
}

func shown(t token) string {
	if t.sort == end {
		return "the end of the line"
	}
	return fmt.Sprintf("%q", t.text)
}

// wholeLine reads one line and says whether a block belongs to it.
func (r *reader) wholeLine() (*tree.Node, tree.Under) {
	if label := r.label(true); label != nil {
		r.known()
		if len(label.Parts) == 0 {
			return label, tree.Something
		}
		return label, tree.Nothing
	}
	row, ours := r.rows[stand{r.peek().text, tree.Begins}]
	if r.promises || !ours || r.peek().sort != word || len(row.Takes) > 0 && r.at+1 < len(r.line) && r.bare(1) && !r.isNext("-", "!") {
		value := r.value(loosest)
		r.known()
		return value, tree.Nothing
	}
	node := r.phrase(row)
	if row.Under != tree.OrReturn || !r.is("return") {
		r.done()
		return node, row.Under
	}
	back := r.phrase(r.rows[stand{"return", tree.Begins}])
	r.done()
	node.Block = []*tree.Node{back}
	return node, tree.Nothing
}

// bare says whether the token this far on shows that the word before it is only a name.
func (r *reader) bare(on int) bool {
	if r.at+on >= len(r.line) {
		return true
	}
	t := r.line[r.at+on]
	if t.sort == word {
		row, between := r.rows[stand{t.text, tree.Between}]
		if row.Calls && r.at+on+1 < len(r.line) && r.line[r.at+on+1].text == "(" {
			return false
		}
		_, before := r.rows[stand{t.text, tree.Before}]
		_, behind := r.rows[stand{t.text, tree.Behind}]
		return between && !before || behind
	}
	return t.sort == sign && !strings.Contains("({[", t.text)
}

// isNext says whether the token behind this one is one of these signs.
func (r *reader) isNext(signs ...string) bool {
	next := r.line[r.at+1]
	return next.sort == sign && slices.Contains(signs, next.text)
}

// label reads a whole label, or nothing if none stands here. One that begins a line takes all behind it.
func (r *reader) label(whole bool) *tree.Node {
	if r.peek().sort != word {
		return nil
	}
	colon := r.at + 1
	if colon < len(r.line) && r.line[colon].text == "(" && r.line[colon].sort == sign {
		depth := 0
		for ; colon < len(r.line); colon++ {
			if r.line[colon].sort != sign {
				continue
			}
			if strings.Contains("([{", r.line[colon].text) {
				depth++
			}
			if strings.Contains(")]}", r.line[colon].text) {
				depth--
			}
			if depth == 0 {
				colon++
				break
			}
		}
	}
	if colon >= len(r.line) || r.line[colon].sort != sign || r.line[colon].text != ":" {
		return nil
	}
	name := r.peek()
	r.at++
	node := &tree.Node{Kind: tree.Label, Word: name.text, Place: name.place}
	if r.is("(") {
		node.Of = r.brackets(nil)
	}
	r.at++
	if !whole {
		node.Parts = []*tree.Node{r.value(loosest)}
	} else if r.peek().sort != end {
		node.Parts = r.items()
	}
	return node
}

// items reads things with commas between them. Each is a label or a value.
func (r *reader) items() []*tree.Node {
	items := []*tree.Node{r.item()}
	for r.is(",") {
		r.at++
		items = append(items, r.item())
	}
	return items
}

func (r *reader) item() *tree.Node {
	if label := r.label(false); label != nil {
		return label
	}
	return r.value(loosest)
}

// phrase reads a word and what its row says belongs to it.
func (r *reader) phrase(row tree.Row) *tree.Node {
	node := &tree.Node{Kind: tree.Phrase, Word: row.Word, Place: r.peek().place}
	r.at++
	for _, take := range row.Takes {
		if take.Rest && !r.is(take.Word) {
			break
		}
		node.Parts = append(node.Parts, r.part(row, take)...)
	}
	return node
}

func (r *reader) part(row tree.Row, take tree.Take) []*tree.Node {
	t := r.peek()
	missing := func(what string) { fail(t.place, "behind %s stands %s, not %s", row.Word, what, shown(t)) }
	switch take.Part {
	case tree.AName:
		if t.sort != word {
			missing("a name")
		}
		if before, ours := r.rows[stand{t.text, tree.Before}]; ours && !r.bare(1) {
			if before.Takes[0].Part == tree.AName && r.isNext("(") {
				fail(t.place, "%s is a word of the language, so it can't be a name", t.text)
			}
			return []*tree.Node{r.phrase(before)}
		}
		return []*tree.Node{r.tight()}
	case tree.AValue:
		if t.sort == end {
			missing("a value")
		}
		return []*tree.Node{r.value(loosest)}
	case tree.AnItem:
		return []*tree.Node{r.item()}
	case tree.Items:
		return r.items()
	case tree.AText:
		if t.sort != quoted {
			missing("a text in quotes")
		}
		return []*tree.Node{r.tight()}
	case tree.Braces:
		if !r.is("{") {
			missing("{ }")
		}
		return []*tree.Node{r.brackets(nil)}
	case tree.Parens:
		if !r.is("(") {
			missing("( )")
		}
		return []*tree.Node{r.brackets(nil)}
	case tree.Amount:
		if t.sort != word && t.sort != digits && !r.is("(") {
			missing("a number, a name or ( )")
		}
		return []*tree.Node{r.tight()}
	case tree.Literal:
		if t.sort != quoted && !r.is("[") {
			missing("a text or a list")
		}
		return []*tree.Node{r.tight()}
	case tree.Fixed:
		if !r.is(take.Word) {
			missing(take.Word)
		}
		r.at++
	}
	return nil
}
