// Package breaks breaks a program on purpose, in one small way at a time, so that one can see whether a test notices.
package breaks

import (
	"fmt"
	"slices"

	"github.com/whaaaley/roleplay/src/needed"
	"github.com/whaaaley/roleplay/src/program"
)

// Break is one way to break a program. Says goes on after the words "no test notices when".
type Break struct {
	Line int
	Says string
	// In is the table, procedure or function that is broken. A test that has nothing to do with it can't notice.
	In any
	// Put breaks it, and gives back what mends it again.
	Put func() (mend func())
}

// Of gives the breaks of each file. A right that no procedure needs can't be missed, so it has none.
func Of(files []needed.File) [][]Break {
	cases, idle := needed.Of(files)
	// refused says whether anybody can ever be without this right. When a row always belongs to whoever makes it, nobody is.
	refused := func(table *program.Table, right *program.Right) bool {
		return slices.ContainsFunc(slices.Concat(cases...), func(one needed.Case) bool {
			return one.No != nil && one.No.Table == table && needed.Covers(right, one.No.Verb, one.No.Field)
		})
	}
	made := make([][]Break, len(files))
	for i, file := range files {
		adds := func(in any, all []Break) {
			for _, one := range all {
				one.In = in
				made[i] = append(made[i], one)
			}
		}
		for _, table := range file.Tables {
			for at := range table.Rights {
				if !slices.ContainsFunc(idle[i], func(one needed.Idle) bool { return one.Right == &table.Rights[at] }) {
					adds(table, rights(&table.Rights[at], refused(table, &table.Rights[at])))
				}
			}
		}
		for _, function := range file.Functions {
			adds(function, steps(function.Steps))
		}
		for _, procedure := range file.Procedures {
			adds(procedure, steps(procedure.Steps))
		}
		slices.SortStableFunc(made[i], func(a, b Break) int { return a.Line - b.Line })
	}
	return made
}

// swap puts one value in the place of another.
func swap[T any](at *T, other T) func() func() {
	return func() func() {
		old := *at
		*at = other
		return func() { *at = old }
	}
}

// everybody passes every check, with an account or without.
var everybody = []program.Who{{Caller: &program.Caller{Name: "anyone"}}}

// rights breaks one line under can. open says that it can be opened to everybody, so that it makes a difference.
func rights(right *program.Right, open bool) []Break {
	var made []Break
	adds := func(put func() func(), says string, with ...any) {
		made = append(made, Break{Line: right.Line, Says: fmt.Sprintf(says, with...), Put: put})
	}
	what := needed.Written(right)
	for at, who := range right.Who {
		open = open && (len(who) > 1 || who[0].Caller == nil || len(who[0].Caller.Checks) > 0)
		adds(swap(&right.Who, slices.Delete(slices.Clone(right.Who), at, at+1)), "%s has no right to %s", needed.People(who), what)
	}
	if open {
		adds(swap(&right.Who, append(slices.Clone(right.Who), everybody)), "everybody has the right to %s", what)
	}
	for at, to := range right.To {
		adds(swap(&right.To, slices.Delete(slices.Clone(right.To), at, at+1)), "%s can be anything in %s", to.Name, what)
	}
	return made
}

// steps breaks the lines of a procedure or a function.
func steps(all []program.Step) []Break {
	var made []Break
	for i := range all {
		at := &all[i]
		out := func(line int, word string) {
			made = append(made, Break{Line: line, Says: "this " + word + " is left out", Put: swap[program.Step](at, program.Several{})})
		}
		switch step := (*at).(type) {
		case program.If:
			out(step.Line, "if")
			made = append(made, steps(step.Steps)...)
		case program.For:
			made = append(made, steps(step.Steps)...)
		case program.Together:
			made = append(made, steps(step.Steps)...)
		case program.Delete:
			out(step.At.Line, "remove")
		case program.Save:
			word := "save"
			if step.Once {
				word = "saveOnce"
			}
			out(step.At.Line, word)
			for _, one := range fewer(step.Row) {
				other := step
				other.Row = one.is
				made = append(made, Break{Line: step.At.Line, Says: one.name + " isn't set", Put: swap[program.Step](at, other)})
			}
		case program.Const:
			for _, one := range fewer(step.Is) {
				other := step
				other.Is = one.is
				made = append(made, Break{Line: step.At.From, Says: one.name + " isn't set", Put: swap[program.Step](at, other)})
			}
		}
	}
	return made
}

// short is a row that sets one field less, and the name of that field.
type short struct {
	name string
	is   program.Value
}

// fewer leaves out one field of a row at a time, where a program without it would still compile.
func fewer(row program.Value) []short {
	var made []short
	switch row := row.(type) {
	case program.With:
		if len(row.Fields) < 2 {
			return nil
		}
		for at, pair := range row.Fields {
			made = append(made, short{pair.Name, program.With{Of: row.Of, Fields: slices.Delete(slices.Clone(row.Fields), at, at+1)}})
		}
	case program.New:
		for at, pair := range row.Fields {
			field := row.Table.Field(pair.Name)
			if _, optional := field.Kind.(program.Optional); optional {
				made = append(made, short{pair.Name, program.New{Table: row.Table, Fields: slices.Delete(slices.Clone(row.Fields), at, at+1)}})
			}
		}
	}
	return made
}
