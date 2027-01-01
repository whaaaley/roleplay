package checker

import (
	"maps"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

var (
	opposite = map[string]string{"==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">"}
	turned   = map[string]string{"==": "==", "!=": "!=", "<": ">", ">": "<", "<=": ">=", ">=": "<="}
)

// narrow makes the limits of names as narrow as they are where this condition holds, or where it doesn't.
func (s *scope) narrow(node *tree.Node, holds bool) {
	node = bare(node)
	if node.Kind != tree.Symbol {
		return
	}
	if node.Word == "!" {
		s.narrow(node.Parts[0], !holds)
		return
	}
	// Of a && that doesn't hold nobody knows which side it was, and of a || that holds neither.
	if node.Word == "&&" && holds || node.Word == "||" && !holds {
		s.narrow(node.Parts[0], holds)
		s.narrow(node.Parts[1], holds)
		return
	}
	sign, compares := opposite[node.Word]
	if !compares {
		return
	}
	if holds {
		sign = node.Word
	}
	left, right := bare(node.Parts[0]), bare(node.Parts[1])
	leftKind, rightKind := s.now(left), s.now(right)
	s.closer(left, leftKind, sign, rightKind)
	s.closer(right, rightKind, turned[sign], leftKind)
}

// now gives the type of one side. Of a name it is what the condition so far has made of it.
func (s *scope) now(node *tree.Node) program.Type {
	if one, there := s.names[s.path(node)]; there {
		return one.kind
	}
	return s.checked[node]
}

// path is a name, or a field reached from one, such as found.rows. Neither gets a new value, so what a condition says of it stays true. Of all else it is empty.
func (s *scope) path(node *tree.Node) string {
	node = bare(node)
	if _, there := s.names[node.Word]; there && node.Kind == tree.Name {
		return node.Word
	}
	if node.Kind == tree.Symbol && node.Word == "." {
		if of := s.path(node.Parts[0]); of != "" {
			return of + "." + node.Parts[1].Word
		}
	}
	return ""
}

// dropPaths drops what conditions have said about the fields of a name, which now stands for something else.
func (s *scope) dropPaths(word string) {
	maps.DeleteFunc(s.names, func(path string, _ name) bool { return strings.HasPrefix(path, word+".") })
}

func (s *scope) closer(node *tree.Node, kind program.Type, sign string, other program.Type) {
	path := s.path(node)
	if path == "" {
		return
	}
	one, there := s.names[path]
	if !there {
		one.kind = kind
	}
	switch is := kind.(type) {
	case program.Number:
		if than, ours := other.(program.Number); ours {
			is = closerNumber(is, sign, than)
			if is.NotZero && is.Low == 0 {
				is.Low = 1
			}
			if is.NotZero && is.High == 0 {
				is.High = -1
			}
			// Where nothing is left, nobody ever gets there, and the wider limits are true as well.
			if is.Low <= is.High {
				one.kind = is
			} else if s.building != nil && s.building.one != nil {
				s.dead = true
			}
		}
	case program.Text:
		if than, ours := other.(program.Text); ours {
			if sign == "==" {
				is.Low, is.High = max(is.Low, than.Low), min(is.High, than.High)
			}
			if sign == "!=" && than.High == 0 {
				is.Low = max(is.Low, 1)
			}
			if is.Low <= is.High {
				one.kind = is
			}
		}
	}
	_, answer := one.kind.(program.Answer)
	// An answer that isn't [ ] could also be Refused, so that says nothing about how long it is.
	if _, low, high, list := listed(one.kind); list && !(answer && sign == "!=") {
		_, least, most, both := listed(other)
		if both && sign == "==" {
			low, high = max(low, least), min(high, most)
		}
		if both && sign == "!=" && most == 0 {
			low = max(low, 1)
		}
		if low <= high {
			one.kind = long(one.kind, low, high)
		}
	}
	s.names[path] = one
}

func closerNumber(is program.Number, sign string, than program.Number) program.Number {
	switch sign {
	case "==":
		is.Low, is.High, is.NotZero = max(is.Low, than.Low), min(is.High, than.High), is.NotZero || than.NotZero
	case "!=":
		if than.Low != than.High {
			break
		}
		is.NotZero = is.NotZero || than.Low == 0
		if is.Low == than.Low {
			is.Low++
		}
		if is.High == than.Low {
			is.High--
		}
	case "<":
		is.High = min(is.High, than.High-1)
	case "<=":
		is.High = min(is.High, than.High)
	case ">":
		is.Low = max(is.Low, than.Low+1)
	case ">=":
		is.Low = max(is.Low, than.Low)
	}
	return is
}
