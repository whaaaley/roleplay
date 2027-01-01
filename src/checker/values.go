package checker

import (
	"math/big"
	"strconv"
	"unicode/utf8"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// value checks a value, and notes its type for whoever looks at it again.
func (s *scope) value(node *tree.Node) (program.Value, program.Type) {
	s.visits++
	value, kind := s.once(node)
	s.checked[node] = kind
	if is := s.marked(node, kind); is.any() {
		s.marks[node] = is
	}
	return value, kind
}

func (s *scope) once(node *tree.Node) (program.Value, program.Type) {
	if s.building != nil && (node.Kind == tree.Phrase && node.Of == nil || node.Kind == tree.Symbol && (node.Word == "asks" || node.Word == "to")) {
		fail(node, "a function works only with what it is given, so %s can't stand in it", node.Word)
	}
	switch node.Kind {
	case tree.Number:
		is, err := strconv.ParseInt(node.Word, 10, 64)
		if err != nil || is > program.Most {
			fail(node, "this number is too large. The largest is %d", int64(program.Most))
		}
		return program.FixedNumber{Is: is}, program.Number{Low: is, High: is}
	case tree.Text:
		long := int64(utf8.RuneCountInString(node.Word))
		if long > program.Longest {
			fail(node, "this text is too long. The longest has %d characters", program.Longest)
		}
		return program.FixedText{Is: node.Word}, program.Text{Low: long, High: long}
	case tree.Name:
		switch node.Word {
		case "true", "false":
			return program.FixedBoolean{Is: node.Word == "true"}, program.Boolean{}
		case "Nothing":
			return program.FixedNothing{}, program.Missing{}
		case "Done", "NotFound", "Refused", "SignedOut", "Worked":
			if s.building != nil {
				fail(node, "%s is an answer, and only a procedure gives one", node.Word)
			}
			return program.FixedOutcome{Is: node.Word}, program.Outcome{}
		case "me":
			if s.inside == nil {
				fail(node, "me is who asks a procedure, so it stands only in one")
			}
			s.inside.NeedsUser = true
			s.used(s.tables["User"])
			return program.Me{}, program.Points{To: s.tables["User"]}
		}
		if node.Word == "newSecret" {
			fail(node, "newSecret stands only behind the secret of a new row")
		}
		if node.Word == "again" {
			return s.again(node)
		}
		if node.Word == "AlreadyDone" {
			return program.Already{}, program.Outcome{}
		}
		if node.Word == "now" {
			if s.building != nil {
				fail(node, "a function knows no time. It works only with what it is given, so now can be handed to it")
			}
			return program.Now{}, program.Time{}
		}
		one, there := s.names[node.Word]
		if there {
			return program.Named{Slot: one.slot}, one.kind
		}
		if s.words[node.Word] {
			fail(node, "%s doesn't work yet, or not here", node.Word)
		}
		fail(node, "nothing is called %s%s", node.Word, s.elsewhere(node.Word))
	case tree.Brackets:
		return s.brackets(node)
	case tree.Symbol:
		return s.symbol(node)
	case tree.Phrase:
		if value, kind, ours := s.asking(node); ours {
			return value, kind
		}
		if node.Of != nil {
			return s.change(node)
		}
		if node.Word == "new" {
			return s.fresher(node)
		}
		if node.Word == "Refused" && node.Parts[0].Kind == tree.Text {
			return program.FixedOutcome{Is: "Refused", Says: node.Parts[0].Word}, program.Outcome{}
		}
		if node.Word == "AlreadyDone" && node.Parts[0].Kind == tree.Brackets {
			return s.already(node.Parts[0])
		}
		fail(node, "%s doesn't work yet", node.Word)
	case tree.Label:
		fail(node, "a value has to stand here, and no colon")
	}
	return nil, nil
}

func (s *scope) brackets(node *tree.Node) (program.Value, program.Type) {
	if node.Of == nil {
		if node.Word == "{" {
			return s.set(node)
		}
		if node.Word == "[" {
			return s.items(node)
		}
		if len(node.Parts) != 1 {
			fail(node, "one value has to stand between ( and )")
		}
		return s.value(node.Parts[0])
	}
	if node.Word == "[" {
		fail(node, "an item of a list is reached with first, rest or for, and not by its place")
	}
	if node.Of.Kind != tree.Name || node.Word != "(" {
		fail(node.Of, "this doesn't work yet")
	}
	if node.Of.Word == "length" || node.Of.Word == "start" {
		return s.text(node)
	}
	switch node.Of.Word {
	case "sum", "each", "every":
		return s.overs(node)
	case "first", "rest":
		return s.end(node)
	case "asText":
		return s.digits(node)
	}
	return s.call(node)
}

func (s *scope) digits(node *tree.Node) (program.Value, program.Type) {
	if len(node.Parts) != 1 {
		fail(node, "asText takes one number")
	}
	value, kind := s.value(node.Parts[0])
	number, ours := kind.(program.Number)
	if !ours {
		fail(node.Parts[0], "asText takes a number, and this is %s", called(kind))
	}
	return program.AsText{Of: value}, written(number)
}

// written gives how long a number is in digits, with its minus.
func written(number program.Number) program.Text {
	long := func(n int64) int64 { return int64(len(strconv.FormatInt(n, 10))) }
	low, high := long(number.Low), long(number.High)
	if number.Zero() || number.Low < 0 && number.High > 0 {
		return program.Text{Low: 1, High: max(low, high)}
	}
	return program.Text{Low: min(low, high), High: max(low, high)}
}

func (s *scope) symbol(node *tree.Node) (program.Value, program.Type) {
	if len(node.Parts) == 1 && node.Word == "-" {
		zero := program.FixedNumber{Is: 0}
		value, kind := s.value(node.Parts[0])
		return s.math(node, zero, program.Number{}, value, kind)
	}
	switch node.Word {
	case "+", "-", "*", "/", "%":
		left, leftKind := s.value(node.Parts[0])
		right, rightKind := s.value(node.Parts[1])
		return s.math(node, left, leftKind, right, rightKind)
	case "to":
		return s.span(node)
	case ".":
		return s.dot(node)
	case "asks":
		return s.asks(node)
	case "==", "!=", "<", "<=", ">", ">=":
		return s.compare(node)
	case "in":
		return s.in(node)
	case "&&", "||", "!":
		return s.logic(node)
	case "=":
		fail(node, "a single = only stands behind const")
	}
	fail(node, "%s doesn't work yet", node.Word)
	return nil, nil
}

func (s *scope) span(node *tree.Node) (program.Value, program.Type) {
	if !s.repl {
		fail(node, "a list such as 1 to 10 works only in the REPL")
	}
	from, fromKind := s.value(node.Parts[0])
	to, toKind := s.value(node.Parts[1])
	low, lowOurs := fromKind.(program.Number)
	high, highOurs := toKind.(program.Number)
	if !lowOurs || !highOurs {
		fail(node, "to stands between two numbers")
	}
	if high.High < low.Low {
		fail(node, "the smaller number stands first")
	}
	span := program.Span{Of: program.Number{Low: low.Low, High: high.High}}
	span.Low, span.High = max(0, high.Low-low.High+1), min(program.Most, high.High-low.Low+1)
	return program.Range{From: from, To: to}, span
}

func (s *scope) math(node *tree.Node, left program.Value, leftKind program.Type, right program.Value, rightKind program.Type) (program.Value, program.Type) {
	first, firstText := leftKind.(program.Text)
	second, secondText := rightKind.(program.Text)
	if firstText && secondText && node.Word == "+" {
		long := program.Text{Low: first.Low + second.Low, High: first.High + second.High}
		if long.High > program.Longest {
			fail(node, "this text could get longer than %d characters", program.Longest)
		}
		return program.Join{Left: left, Right: right}, long
	}
	_, _, _, firstList := listed(leftKind)
	_, _, _, secondList := listed(rightKind)
	if firstList && secondList && node.Word == "+" {
		return chain(node, left, right, leftKind, rightKind)
	}
	a, aOurs := leftKind.(program.Number)
	b, bOurs := rightKind.(program.Number)
	if !aOurs || !bOurs {
		if node.Word == "+" && (firstText && bOurs || aOurs && secondText) {
			fail(node, "a text and a number don't go together. asText( ) makes a text of a number")
		}
		fail(node, "%s doesn't work between %s and %s", node.Word, called(leftKind), called(rightKind))
	}
	made := program.Math{Sign: node.Word[0], Left: left, Right: right}
	if s.building != nil && s.building.loose {
		return made, program.Number{Low: -program.Most, High: program.Most}
	}
	return made, limits(node, a, b)
}

// ends gives the numbers of the right side at which the result can be smallest or largest.
func ends(sign string, b program.Number) []int64 {
	if sign != "/" || b.Low > 0 || b.High < 0 {
		return []int64{b.Low, b.High}
	}
	// Zero lies between them, so the numbers beside it count too.
	var all []int64
	for _, y := range []int64{b.Low, -1, 1, b.High} {
		if y != 0 && y >= b.Low && y <= b.High {
			all = append(all, y)
		}
	}
	return all
}

// limits works out the smallest and the largest number that can come out.
func limits(node *tree.Node, a, b program.Number) program.Number {
	if node.Word == "/" || node.Word == "%" {
		if b.Zero() {
			fail(node, "this could divide by zero")
		}
	}
	if node.Word == "%" {
		most := max(b.High, -b.Low, b.Low, -b.High) - 1
		return program.Number{Low: max(min(a.Low, 0), -most), High: min(max(a.High, 0), most)}
	}
	var corners []*big.Int
	for _, x := range []int64{a.Low, a.High} {
		for _, y := range ends(node.Word, b) {
			one, other := big.NewInt(x), big.NewInt(y)
			switch node.Word {
			case "+":
				one.Add(one, other)
			case "-":
				one.Sub(one, other)
			case "*":
				one.Mul(one, other)
			case "/":
				one.Quo(one, other)
			}
			corners = append(corners, one)
		}
	}
	low, high := corners[0], corners[0]
	for _, corner := range corners {
		if corner.Cmp(low) < 0 {
			low = corner
		}
		if corner.Cmp(high) > 0 {
			high = corner
		}
	}
	most := big.NewInt(program.Most)
	if low.CmpAbs(most) > 0 || high.CmpAbs(most) > 0 {
		fail(node, "this could get larger than a number can hold, which is %d", int64(program.Most))
	}
	return program.Number{Low: low.Int64(), High: high.Int64()}
}
