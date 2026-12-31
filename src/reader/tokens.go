package reader

import (
	"strings"
	"unicode/utf8"

	"github.com/whaaaley/roleplay/src/tree"
)

type sort int

const (
	word sort = iota
	digits
	quoted
	sign
	end
)

type token struct {
	sort  sort
	text  string
	place tree.Place
}

// most is how many tokens one line can have. It keeps what is read from filling the memory.
const most = 10000

// signs are longest first, so that <= is never read as < and =.
var signs = []string{"==", "!=", "<=", ">=", "&&", "||", "<", ">", "=", "+", "-", "*", "/", "%", "!", ".", ",", ":", "(", ")", "[", "]", "{", "}"}

func letter(c byte) bool { return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' }

func digit(c byte) bool { return c >= '0' && c <= '9' }

// split takes one line apart. Each word is a copy, so that a name that is kept doesn't keep the whole text.
func split(line string, number int) []token {
	var tokens []token
	column, counted := 1, 0
	for at := 0; at < len(line); {
		column += utf8.RuneCountInString(line[counted:at])
		counted = at
		place := tree.Place{Line: number, Column: column}
		rest, from := line[at:], at
		if rest[0] == ' ' {
			at++
			continue
		}
		if strings.HasPrefix(rest, "//") {
			break
		}
		if len(tokens) == most {
			fail(place, "this line is too long to read")
		}
		if letter(rest[0]) {
			for at < len(line) && (letter(line[at]) || digit(line[at])) {
				at++
			}
			tokens = append(tokens, token{word, strings.Clone(line[from:at]), place})
			continue
		}
		if digit(rest[0]) {
			for at < len(line) && digit(line[at]) {
				at++
			}
			if at < len(line) && letter(line[at]) {
				fail(place, "a name begins with a letter, and a number has only digits")
			}
			if at-from > 1 && line[from] == '0' {
				fail(place, "a number doesn't begin with 0")
			}
			tokens = append(tokens, token{digits, strings.Clone(line[from:at]), place})
			continue
		}
		if rest[0] == '"' {
			close := strings.IndexByte(rest[1:], '"')
			if close < 0 {
				fail(place, "this text has no quote at its end")
			}
			at += close + 2
			tokens = append(tokens, token{quoted, strings.Clone(rest[1 : close+1]), place})
			continue
		}
		for _, one := range signs {
			if strings.HasPrefix(rest, one) {
				tokens = append(tokens, token{sign, one, place})
				at += len(one)
				break
			}
		}
		if at == from {
			odd, _ := utf8.DecodeRuneInString(rest)
			if odd == '\t' {
				fail(place, "a tab can't stand here, only spaces")
			}
			fail(place, "%q can't stand here", string(odd))
		}
	}
	return tokens
}
