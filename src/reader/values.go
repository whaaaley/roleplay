package reader

import (
	"strings"

	"github.com/whaaaley/roleplay/src/tree"
)

// loosest is looser than any row binds, so a value read with it ends only where no value goes on.
const loosest = 100

// value reads a value in which nothing holds looser than this.
func (r *reader) value(binds int) *tree.Node {
	left := r.single()
	var before *tree.Row
	for {
		t := r.peek()
		row, ours := r.rows[stand{t.text, tree.Between}]
		if !ours || t.sort != word && t.sort != sign || row.Binds >= binds {
			return left
		}
		if before != nil && before.Binds == row.Binds {
			if row.Chain == tree.Never {
				fail(t.place, "%s and %s can't stand in one row", before.Word, row.Word)
			}
			if row.Chain == tree.OnlyAlike && before.Word != row.Word {
				fail(t.place, "%s and %s together need parentheses", before.Word, row.Word)
			}
		}
		r.at++
		right := r.value(row.Binds)
		for _, side := range []*tree.Node{left, right} {
			if row.Apart && r.behind(side) {
				fail(t.place, "%s beside %s needs parentheses", row.Word, side.Word)
			}
		}
		left = &tree.Node{Kind: tree.Symbol, Word: row.Word, Place: t.place, Parts: []*tree.Node{left, right}}
		before = &row
	}
}

func (r *reader) behind(node *tree.Node) bool {
	_, ours := r.rows[stand{node.Word, tree.Behind}]
	return node.Kind == tree.Phrase && ours
}

// single reads a value without anything between two: ! and minus before it, and the words behind it.
func (r *reader) single() *tree.Node {
	var signs []token
	for r.is("!") || r.is("-") {
		signs = append(signs, r.peek())
		r.at++
	}
	node := r.one()
	for {
		t := r.peek()
		row, ours := r.rows[stand{t.text, tree.Behind}]
		if !ours || t.sort != word {
			break
		}
		phrase := r.phrase(row)
		phrase.Of = node
		node = phrase
	}
	for i := len(signs) - 1; i >= 0; i-- {
		node = &tree.Node{Kind: tree.Symbol, Word: signs[i].text, Place: signs[i].place, Parts: []*tree.Node{node}}
	}
	return node
}

// one reads a word with the value behind it, or something that holds together by itself.
func (r *reader) one() *tree.Node {
	t := r.peek()
	if row, ours := r.rows[stand{t.text, tree.Before}]; ours && t.sort == word && !r.bare(1) {
		return r.phrase(row)
	}
	return r.tight()
}

// tight reads a name, a number, a text or brackets, with the dots and brackets behind it.
func (r *reader) tight() *tree.Node {
	t := r.peek()
	var node *tree.Node
	if t.sort == word {
		node = &tree.Node{Kind: tree.Name, Word: t.text, Place: t.place}
	}
	if t.sort == digits {
		node = &tree.Node{Kind: tree.Number, Word: t.text, Place: t.place}
	}
	if t.sort == quoted {
		node = &tree.Node{Kind: tree.Text, Word: t.text, Place: t.place}
	}
	if t.sort == sign && strings.Contains("([{", t.text) {
		node = r.brackets(nil)
	} else if node == nil {
		fail(t.place, "a value is missing here, before %s", shown(t))
	} else {
		r.at++
	}
	for {
		dot := r.peek()
		if r.is(".") {
			r.at++
			name := r.peek()
			if name.sort != word {
				fail(name.place, "behind a dot stands a name, not %s", shown(name))
			}
			r.at++
			field := &tree.Node{Kind: tree.Name, Word: name.text, Place: name.place}
			node = &tree.Node{Kind: tree.Symbol, Word: ".", Place: dot.place, Parts: []*tree.Node{node, field}}
			continue
		}
		if node.Kind == tree.Number || node.Kind == tree.Text || dot.sort != sign || !strings.Contains("([{", dot.text) {
			return node
		}
		node = r.brackets(node)
	}
}

// brackets reads what stands between two of them.
func (r *reader) brackets(of *tree.Node) *tree.Node {
	open := r.peek()
	node := &tree.Node{Kind: tree.Brackets, Word: open.text, Place: open.place, Of: of}
	close := map[string]string{"(": ")", "[": "]", "{": "}"}[open.text]
	r.at++
	if !r.is(close) {
		node.Parts = r.items()
	}
	t := r.peek()
	if !r.is(close) {
		fail(t.place, "%s can't stand here. A comma or %s would fit", shown(t), close)
	}
	r.at++
	return node
}
