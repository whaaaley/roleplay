package checker

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// role reads a line such as role editor(t: Team.id) from TeamMember where { team: t } take user.
func (s *scope) role(line *tree.Node) {
	title := s.title(line.Parts[0], "role")
	head := line.Parts[0]
	made := &program.Role{Name: title.Word, Size: weight(line)}
	if len(head.Parts) != 1 || head.Parts[0].Kind != tree.Label || head.Parts[0].Of != nil || len(head.Parts[0].Parts) != 1 {
		fail(head, "a role takes the id of one row, such as %s(t: Team.id)", made.Name)
	}
	takes := head.Parts[0]
	id := takes.Parts[0]
	if id.Kind != tree.Symbol || id.Word != "." || id.Parts[1].Word != "id" {
		fail(id, "what goes into a role is the id of a row, such as Team.id")
	}
	if slices.Contains(fixedWords, takes.Word) {
		fail(takes, "%s is a value of the language, so it can't be a name", takes.Word)
	}
	made.Of = s.table(id.Parts[0])

	var parts []*tree.Node
	split(line.Parts[1], &parts)
	in := &role{scope: s, Role: made, takes: takes.Word}
	made.From, made.Where = in.looks(parts[0], nil)
	if made.From.Field(takes.Word) != nil {
		fail(takes, "%s has a field %s, so what goes in needs another name", made.From.Name, takes.Word)
	}
	for _, part := range parts[1:] {
		made.Also = append(made.Also, in.beside(part))
	}
	if !in.used {
		fail(takes, "nothing is held against %s, so everybody would come out for every row", takes.Word)
	}
	made.Take = in.people(line.Parts[2])
	s.roles[made.Name], s.fresh[made.Name] = made, true
}

// role is what is known while one is read. used says that what goes in is held against something.
type role struct {
	*scope
	*program.Role
	takes string
	used  bool
}

// split takes conditions apart that stand between &&.
func split(node *tree.Node, into *[]*tree.Node) {
	if node.Kind == tree.Symbol && node.Word == "&&" {
		split(node.Parts[0], into)
		split(node.Parts[1], into)
		return
	}
	*into = append(*into, node)
}

// looks reads a table with its where. from is the table whose fields can stand behind a colon, or nil for this one.
func (r *role) looks(node *tree.Node, from *program.Table) (*program.Table, []program.Match) {
	if node.Kind != tree.Phrase || node.Word != "where" || node.Of == nil {
		fail(node, "a table and its where have to stand here, such as TeamMember where { team: %s }", r.takes)
	}
	table := r.table(node.Of)
	if from == nil {
		from = table
	}
	var made []program.Match
	for _, part := range node.Parts[0].Parts {
		if part.Kind != tree.Label || part.Of != nil {
			fail(part, "a field, a colon and what it is held against have to stand here, such as team: %s", r.takes)
		}
		if slices.ContainsFunc(made, func(one program.Match) bool { return one.Name == part.Word }) {
			fail(part, "%s stands here twice", part.Word)
		}
		kind := field(part, table, part.Word)
		if several(kind) {
			fail(part, "%s consists of several values, so a where can't compare it", part.Word)
		}
		match, with := r.against(part.Parts[0], from)
		if !alike(with, kind) {
			fail(part.Parts[0], "%s is %s, and this is %s", part.Word, called(kind), called(with))
		}
		match.Name = part.Word
		made = append(made, match)
	}
	if len(made) == 0 {
		fail(node, "at least one field has to stand here")
	}
	return table, made
}

// field gives the type of a field, or of the id.
func field(node *tree.Node, table *program.Table, name string) program.Type {
	if name == "id" {
		return program.Points{To: table}
	}
	one := table.Field(name)
	if one == nil {
		fail(node, "%s has no field %s", table.Name, name)
	}
	return one.Kind
}

// against reads what stands behind a colon in the where of a role.
func (r *role) against(node *tree.Node, from *program.Table) (program.Match, program.Type) {
	if node.Kind == tree.Name && node.Word == r.takes {
		r.used = true
		return program.Match{Given: true}, program.Points{To: r.Of}
	}
	if node.Kind == tree.Name && (node.Word == "id" || from.Field(node.Word) != nil) {
		return program.Match{Other: node.Word}, field(node, from, node.Word)
	}
	if node.Kind == tree.Symbol && node.Word == "." && node.Parts[0].Kind == tree.Name && r.enums[node.Parts[0].Word] != nil {
		value, kind := r.value(node)
		return program.Match{Is: value}, kind
	}
	fail(node, "behind the colon stands %s, a field of %s or a value of an enum", r.takes, from.Name)
	return program.Match{}, nil
}

// beside reads a further condition, such as Friend where { owner: receiver } != Nothing.
func (r *role) beside(node *tree.Node) program.Beside {
	if node.Kind != tree.Symbol || node.Word != "!=" && node.Word != "==" || node.Parts[1].Kind != tree.Name || node.Parts[1].Word != "Nothing" {
		fail(node, "behind && a role asks whether a row is there, such as Friend where { owner: %s } != Nothing", r.takes)
	}
	table, where := r.looks(node.Parts[0], r.From)
	return program.Beside{Table: table, Where: where, Not: node.Word == "=="}
}

// people reads what stands behind take.
func (r *role) people(node *tree.Node) string {
	if node.Kind != tree.Name {
		fail(node, "behind take stands a field that holds a user")
	}
	if node.Word == "holder" {
		if secret := r.From.Secret(); secret == "" {
			fail(node, "%s has no secret, so nobody holds one", r.From.Name)
		}
		return "holder"
	}
	kind := field(node, r.From, node.Word)
	if optional, ours := kind.(program.Optional); ours {
		kind = optional.Of
	}
	if to := pointsTo(kind); to == nil || to.Name != "User" {
		fail(node, "%s holds no user", node.Word)
	}
	return node.Word
}

// playing reads a role behind a right, such as editor(team), or editor(inside.team) through one dot.
func (s *scope) playing(node *tree.Node, table *program.Table) program.Who {
	if s.waiting == nil {
		fail(node, "a role works only in a file so far")
	}
	role := s.roles[node.Of.Word]
	if role == nil {
		fail(node.Of, "no role is called %s%s", node.Of.Word, s.elsewhere(node.Of.Word))
	}
	s.home(node.Of.Word)
	if len(node.Parts) != 1 {
		fail(node, "one field of %s stands between ( and ), or id", table.Name)
	}
	of := node.Parts[0]
	path, kind := through(of, table)
	if optional, ours := kind.(program.Optional); ours {
		kind = optional.Of
	}
	if pointsTo(kind) != role.Of {
		fail(of, "%s takes the id of a %s, and this is %s", role.Name, role.Of.Name, called(kind))
	}
	return program.Who{Role: role, Path: path}
}

// through reads what a role takes: a field, or a field of the row that one points to. Nothing lies further away, so that a right never costs more than one row on the way.
func through(of *tree.Node, table *program.Table) ([]string, program.Type) {
	if of.Kind == tree.Name {
		return []string{of.Word}, field(of, table, of.Word)
	}
	if of.Kind != tree.Symbol || of.Word != "." || of.Parts[0].Kind != tree.Name || of.Parts[1].Kind != tree.Name {
		fail(of, "one field of %s stands between ( and ), or id, or a field behind one dot", table.Name)
	}
	first, second := of.Parts[0], of.Parts[1]
	if first.Word == "id" || second.Word == "id" {
		fail(of, "a dot leads to a field of another row, and an id is no such field")
	}
	kind := field(first, table, first.Word)
	if optional, ours := kind.(program.Optional); ours {
		kind = optional.Of
	}
	to := pointsTo(kind)
	if to == nil {
		fail(first, "%s points to no row", first.Word)
	}
	return []string{first.Word, second.Word}, field(second, to, second.Word)
}
