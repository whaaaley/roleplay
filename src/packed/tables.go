package packed

import (
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// table is one that a procedure reads. Its first field is its id.
type table struct {
	is   *program.Table
	name int
	// fields are written already, and facts are what its rights ask about a row.
	fields []field
	facts  []fact
	// read and edit have a number for each field, in which each bit stands for a fact that gives the right.
	read, edit []uint32
}

// field is one as it stands in the file, and row says that it points to one.
type field struct {
	numbers []uint32
	row     bool
}

// fact is the owner, the owner of a row it points to, or a role there.
type fact struct {
	kind, field int
	name        string
}

const (
	holds = iota
	through
	role
)

// most is how many facts a table can have, since they travel as the bits of one number.
const most = 32

func (f *file) open(of *program.Table) *table {
	made := &table{is: of, name: slices.Index(f.all, of)}
	if len(of.Uniques) > 0 {
		stop("the engine doesn't know unique yet, and %s has it", of.Name)
	}
	if len(of.Always) > 0 {
		stop("the engine doesn't know always yet, and %s has it", of.Name)
	}
	made.fields = append(made.fields, field{slices.Concat(word("id"), f.kind("id", program.Points{To: of})), true})
	for _, one := range of.Fields {
		if one.Private {
			stop("the engine doesn't know private yet, and %s.%s is", of.Name, one.Name)
		}
		_, text := inside(one.Kind).(program.Text)
		made.fields = append(made.fields, field{slices.Concat(word(one.Name), f.kind(of.Name+"."+one.Name, one.Kind)), !text})
	}
	made.read, made.edit = make([]uint32, len(made.fields)), make([]uint32, len(made.fields))
	for _, right := range of.Rights {
		switch right.Verb {
		case program.Read:
			facts := made.asks(right)
			// Whoever may read something knows that the row is there.
			made.read[0] |= facts
			made.gives(made.read, right, facts)
		case program.Edit:
			if len(right.To) > 0 {
				stop("the right in line %d says to which value, and the engine doesn't know that yet", right.Line)
			}
			made.gives(made.edit, right, made.asks(right))
		case program.Add, program.Remove, program.Attach:
			// No procedure the engine knows needs them.
		}
	}
	return made
}

// gives adds these facts to the fields that a right names, or to all of them.
func (t *table) gives(rights []uint32, right program.Right, facts uint32) {
	for i := range t.is.Fields {
		if right.Fields == nil || slices.Contains(right.Fields, t.is.Fields[i].Name) {
			rights[i+1] |= facts
		}
	}
}

// asks gives the facts of which one has to hold for this right.
func (t *table) asks(right program.Right) uint32 {
	all := uint32(0)
	for _, joined := range right.Who {
		if len(joined) != 1 {
			stop("the right in line %d has &&, and the engine doesn't know that yet", right.Line)
		}
		found := t.fact(joined[0], right.Line)
		at := slices.Index(t.facts, found)
		if at < 0 {
			at = len(t.facts)
			t.facts = append(t.facts, found)
		}
		if at == most {
			stop("the rights of %s ask for more than %d facts, and the engine takes no more", t.is.Name, most)
		}
		all |= 1 << at
	}
	return all
}

func (t *table) fact(who program.Who, line int) fact {
	switch {
	case who.Role == nil && len(who.Path) == 1:
		return fact{holds, t.field(who.Path[0]), ""}
	case who.Role == nil && len(who.Path) == 2:
		return fact{through, t.field(who.Path[0]), who.Path[1]}
	case who.Role != nil && (who.Role.Name == "reader" || who.Role.Name == "editor") && len(who.Path) == 1 && who.Path[0] != "id":
		if !usual(who.Role) {
			stop("the engine knows the role %s only as %s(t: Team.id) from TeamMember where { team: t, role: TeamRole.%s } take user yet", who.Role.Name, who.Role.Name, who.Role.Name)
		}
		return fact{role, t.field(who.Path[0]), who.Role.Name}
	}
	asks := "a secret"
	if who.Caller != nil {
		asks = who.Caller.Name
	}
	if who.Role != nil {
		asks = who.Role.Name + "(" + strings.Join(who.Path, ".") + ")"
	}
	stop("the right in line %d asks for %s, and the engine knows only an owner, the owner of a row it points to, a reader and an editor", line, asks)
	return fact{}
}

// usual says whether a role is found in the one way that the glue has. How it is found isn't in the file, so any other way would be lost.
func usual(role *program.Role) bool {
	if role.Of.Name != "Team" || role.From.Name != "TeamMember" || role.Take != "user" || len(role.Also) > 0 || len(role.Where) != 2 {
		return false
	}
	return slices.ContainsFunc(role.Where, func(match program.Match) bool { return match.Name == "team" && match.Given }) &&
		slices.ContainsFunc(role.Where, func(match program.Match) bool {
			is, ours := match.Is.(program.FixedChoice)
			return match.Name == "role" && ours && is.Of.Name == "TeamRole" && is.Is == role.Name
		})
}

// field gives the place of a field. The id has the first.
func (t *table) field(name string) int {
	if name == "id" {
		return 0
	}
	at := slices.IndexFunc(t.is.Fields, func(field program.Field) bool { return field.Name == name })
	if at < 0 {
		stop("the engine doesn't know %s yet", name)
	}
	return at + 1
}

func (t *table) numbers() []uint32 {
	return slices.Concat(
		[]uint32{number(t.name)},
		many(t.fields, func(one field) []uint32 { return one.numbers }),
		many(t.facts, func(f fact) []uint32 { return append([]uint32{number(f.kind), number(f.field)}, word(f.name)...) }),
		each(t.read), each(t.edit),
	)
}
