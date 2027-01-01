// Package needed says which tests a program needs, and which of them it has.
package needed

import (
	"cmp"
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

type (
	// Question is a right that a place in a procedure asks for.
	Question struct {
		Procedure *program.Procedure
		At        program.Spot
		// Along is the field that leads from the row to the one this is about, or empty.
		Along string
		Verb  program.Verb
		Table *program.Table
		// Field is empty when it is about the row as a whole.
		Field string
		// After says that it is about the row as an edit leaves it.
		After bool
	}
	// Name is one of those who have a right, by where they stand in it.
	Name struct {
		Right *program.Right
		At    int
	}
	// Setting is a value behind to. Other says that somebody tried another one.
	Setting struct {
		Right *program.Right
		At    int
		Other bool
	}
	// Ending is a return.
	Ending struct {
		Procedure *program.Procedure
		At        program.Spot
	}
	// Mix is a new row that takes values from two lines.
	Mix struct{ One, Other *program.Right }

	// Seen is what happened while the tests ran.
	Seen struct {
		No    map[Question]bool
		Yes   map[Name]bool
		Set   map[Setting]bool
		Ended map[Ending]bool
		Mixed map[Mix]bool
	}

	// File is what stands in one file of a program.
	File struct {
		Functions  []*program.Function
		Tables     []*program.Table
		Procedures []*program.Procedure
	}
	// Case is something that a test has to show. No two in one file say the same.
	Case struct {
		Says string
		Line int
		Was  func(*Seen) bool
		// No is the question that somebody has to get a no to, or nil.
		No *Question
	}
	// Idle is a right that no test can be about.
	Idle struct {
		Says string
		Line int
		// Wrong says that the program asks for something that nobody may do.
		Wrong bool
		// Right is the one that no procedure needs, or nil.
		Right *program.Right
	}
)

// New gives a list on which nothing stands yet.
func New() *Seen {
	return &Seen{map[Question]bool{}, map[Name]bool{}, map[Setting]bool{}, map[Ending]bool{}, map[Mix]bool{}}
}

// Of gives the cases that each file needs, and the rights that no test can be about.
func Of(files []File) (cases [][]Case, idle [][]Idle) {
	cases, idle = make([][]Case, len(files)), make([][]Idle, len(files))
	asked := &uses{rights: map[*program.Right]bool{}, sets: map[Setting]bool{}}
	for i, file := range files {
		for _, procedure := range file.Procedures {
			w := &walk{procedure: procedure, uses: asked, rows: map[string]*row{}, slots: map[program.Slot]string{}, gives: map[program.Slot][]either{}, seen: map[program.Spot]string{}}
			w.takes()
			w.steps(procedure.Steps, nil)
			cases[i], idle[i] = append(cases[i], w.cases...), append(idle[i], w.idle...)
		}
	}
	for i, file := range files {
		for _, table := range file.Tables {
			for at := range table.Rights {
				right := &table.Rights[at]
				if !asked.rights[right] {
					idle[i] = append(idle[i], Idle{Says: fmt.Sprintf("no procedure needs %s of %s", Written(right), table.Name), Line: right.Line, Right: right})
					continue
				}
				cases[i] = append(cases[i], asked.of(table, right)...)
			}
			cases[i] = append(cases[i], asked.mixes(table)...)
		}
		slices.SortStableFunc(cases[i], func(a, b Case) int { return cmp.Compare(a.Line, b.Line) })
		slices.SortStableFunc(idle[i], func(a, b Idle) int { return cmp.Compare(a.Line, b.Line) })
		apart(cases[i])
	}
	return cases, idle
}

// apart gives a number to each one after the first that says the same.
func apart(cases []Case) {
	count := map[string]int{}
	for i := range cases {
		says := cases[i].Says
		count[says]++
		if count[says] > 1 {
			cases[i].Says = fmt.Sprintf("%s (%d)", says, count[says])
		}
	}
}

// uses are the rights that procedures ask for, and how they set the values behind to.
type uses struct {
	rights map[*program.Right]bool
	// sets says which of these could happen.
	sets map[Setting]bool
}

// of gives the cases of one line under can.
func (u *uses) of(table *program.Table, right *program.Right) []Case {
	var made []Case
	for i, all := range right.Who {
		name := Name{right, i}
		made = append(made, Case{Says: fmt.Sprintf("%s of %s: %s", Written(right), table.Name, People(all)), Line: right.Line, Was: func(s *Seen) bool { return s.Yes[name] }})
	}
	for i, to := range right.To {
		for _, other := range []bool{false, true} {
			setting := Setting{right, i, other}
			if !u.sets[setting] {
				continue
			}
			says := fmt.Sprintf("%s of %s: %s gets %s", Written(right), table.Name, to.Name, fixed(to.Is))
			if other {
				says = fmt.Sprintf("%s of %s: somebody who may set %s only to %s tries another value", Written(right), table.Name, to.Name, fixed(to.Is))
			}
			made = append(made, Case{Says: says, Line: right.Line, Was: func(s *Seen) bool { return s.Set[setting] }})
		}
	}
	return made
}

// mixes gives the cases in which a new row takes a value from each of two lines. It takes two fields on which both differ.
func (u *uses) mixes(table *program.Table) []Case {
	var made []Case
	for i := range table.Rights {
		for j := i + 1; j < len(table.Rights); j++ {
			one, other := &table.Rights[i], &table.Rights[j]
			if one.Verb != program.Add || other.Verb != program.Add || !u.rights[one] || differing(one, other) < 2 {
				continue
			}
			mix := Mix{one, other}
			made = append(made, Case{Says: fmt.Sprintf("%s of %s: a row mixes it with %s", Written(one), table.Name, Written(other)), Line: other.Line, Was: func(s *Seen) bool { return s.Mixed[mix] }})
		}
	}
	return made
}

// differing counts the fields to which two lines give different values.
func differing(one, other *program.Right) int {
	count := 0
	for _, to := range one.To {
		if slices.ContainsFunc(other.To, func(also program.Pair) bool { return also.Name == to.Name && also.Is != to.Is }) {
			count++
		}
	}
	return count
}

// Covers says whether a line is about this field. An empty one stands for the row.
func Covers(right *program.Right, verb program.Verb, field string) bool {
	return right.Verb == verb && (field == "" || verb == program.Add || right.Fields == nil || slices.Contains(right.Fields, field))
}

// Plain gives the name by which a field is asked for. Who may read anything of a row may read these two.
func Plain(field string) string {
	if field == "id" || field == "madeAt" {
		return ""
	}
	return field
}

// Written gives a line under can as it stands there, without its names.
func Written(right *program.Right) string {
	fields := slices.Clone(right.Fields)
	for i, field := range fields {
		if at := slices.IndexFunc(right.To, func(to program.Pair) bool { return to.Name == field }); at >= 0 {
			fields[i] = field + " to " + fixed(right.To[at].Is)
		}
	}
	if len(fields) == 0 {
		return string(right.Verb)
	}
	return string(right.Verb) + "(" + strings.Join(fields, ", ") + ")"
}

func People(all []program.Who) string {
	names := make([]string, len(all))
	for i, who := range all {
		switch {
		case who.Caller != nil:
			names[i] = who.Caller.Name
		case who.Holder:
			names[i] = "holder"
		case who.Role != nil:
			names[i] = who.Role.Name + "(" + strings.Join(who.Path, ".") + ")"
		default:
			names[i] = strings.Join(who.Path, ".")
		}
	}
	return strings.Join(names, " && ")
}

// fixed writes a value that is known before the program runs. Any other one gives nothing.
func fixed(value program.Value) string {
	switch value := value.(type) {
	case program.FixedChoice:
		return value.Of.Name + "." + value.Is
	case program.FixedBoolean:
		return strconv.FormatBool(value.Is)
	case program.FixedNumber:
		return strconv.FormatInt(value.Is, 10)
	case program.FixedText:
		return strconv.Quote(value.Is)
	case program.FixedNothing:
		return "Nothing"
	case program.Me:
		return "me"
	case program.Now:
		return "now"
	}
	return ""
}

// Missing gives the cases that no test has shown.
func (s *Seen) Missing(cases []Case) []Case {
	return slices.DeleteFunc(slices.Clone(cases), func(one Case) bool { return one.Was(s) })
}

// sorted gives the names of a set in order.
func sorted(set map[string]bool) []string { return slices.Sorted(maps.Keys(set)) }
