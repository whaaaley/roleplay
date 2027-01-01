package checker

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// carries says whether there is a secret in a value of this type.
func carries(kind program.Type) bool {
	switch kind := kind.(type) {
	case program.Secret:
		return true
	case program.Optional:
		return carries(kind.Of)
	case program.List:
		return kind.Of != nil && carries(kind.Of)
	case program.Set:
		return slices.ContainsFunc(kind.Kinds, carries)
	}
	return false
}

// openly refuses to pick the rows of a list by a secret. How many there are would say something about it, and it belongs to one row anyway.
func (s *scope) openly(braces *tree.Node, kind func(field string) program.Type) {
	if s.inside == nil && s.building == nil {
		return
	}
	for _, part := range braces.Parts {
		if is := kind(part.Word); is != nil && carries(is) {
			fail(part, "%s is a secret and belongs to one row, so only the where of a read compares it", part.Word)
		}
	}
}

// drawn reads what a new row gets as its secret.
func (s *scope) drawn(node *tree.Node, field string) program.Value {
	if s.inside == nil {
		fail(node, "a secret is drawn by itself here, so a test doesn't name it")
	}
	if node.Kind != tree.Name || node.Word != "newSecret" {
		fail(node, "%s is a secret, and a new row gets a new one: %s: newSecret", field, field)
	}
	return program.NewSecret{}
}

// needs notes who has to ask for this right to be there at all.
func (s *scope) needs(table *program.Table, verb program.Verb, fields []string) {
	if !s.open(table, verb, fields, true) {
		s.inside.NeedsUser = true
	}
	if !s.open(table, verb, fields, false) {
		s.inside.Known = true
	}
}

// visitors says whether somebody without an account can be this. With secrets, somebody who sends one counts.
func (s *scope) visitors(who program.Who, table *program.Table, secrets bool) bool {
	if who.Caller != nil {
		return who.Caller.Open()
	}
	if who.Role != nil && who.Role.Take == "holder" {
		table = who.Role.From
	} else if !who.Holder {
		return false
	}
	return secrets && slices.ContainsFunc(s.inside.Takes, func(one program.Parameter) bool {
		kind, ours := one.Kind.(program.Secret)
		return ours && kind.Of == table
	})
}
