// Package packed writes a checked program as numbers, for the engine and for Lean. docs/file.md says how they stand in the file.
package packed

import (
	"errors"
	"fmt"
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// version is the number a file begins with. It changes with each change of the layout.
const version = 2

// largest is how many numbers a file has at most, which makes one megabyte. Lean and the glue hold it to the same.
const largest = 262144

// A database takes only so many values, names and columns in one statement. widest is how many fields a procedure can pick, and how many it can set, longest the letters of a name, and columns the fields of a table with its id.
const (
	widest  = 32
	longest = 64
	columns = 100
)

// Program gives the numbers of a program, or says what in it the engine doesn't know yet.
func Program(tables []*program.Table, procedures []*program.Procedure) (numbers []uint32, err error) {
	if len(procedures) == 0 {
		return nil, errors.New("there is no procedure in this program")
	}
	defer func() {
		if found := recover(); found != nil {
			says, ours := found.(unknown)
			if !ours {
				panic(found)
			}
			numbers, err = nil, errors.New(string(says))
		}
	}()
	clear(tables)
	file := &file{all: tables}
	var asks, reckons []*program.Procedure
	for _, one := range procedures {
		if one.Who == nil {
			asks = append(asks, one)
		} else {
			reckons = append(reckons, one)
		}
	}
	wrote := many(asks, file.procedure)
	names := many(tables, func(t *program.Table) []uint32 { return word(t.Name) })
	people := many(tables, func(t *program.Table) []uint32 { return many(holding(t), word) })
	rights := many(file.read, func(t *table) []uint32 { return t.numbers() })
	all := slices.Concat([]uint32{version}, names, people, rights, wrote)
	all = append(all, file.reckoned(reckons, len(all))...)
	if len(all) > largest {
		stop("this program takes %d numbers, and a file for the engine has %d at most", len(all), largest)
	}
	return all, nil
}

// clear holds names and fields to the rules of the file, which are the same for every tool. Many databases don't tell a capital from a small letter, and the numbers of the requests need a table of their own.
func clear(tables []*program.Table) {
	seen := map[string]string{"request": "the table of the requests"}
	for _, table := range tables {
		apart(seen, table.Name, table.Name)
		if len(table.Fields) >= columns {
			stop("%s has more than %d fields, and a database takes no more with the id", table.Name, columns-1)
		}
		fields := map[string]string{"id": table.Name + ".id"}
		for _, field := range table.Fields {
			apart(fields, field.Name, table.Name+"."+field.Name)
		}
	}
}

// short stops at a name that is too long, also at one that no database sees, so that there is one rule for all.
func short(name, whole string) {
	if len(name) > longest {
		stop("%s is longer than %d letters, and the engine takes no longer names", whole, longest)
	}
}

func apart(seen map[string]string, name, whole string) {
	short(name, whole)
	small := strings.ToLower(name)
	if other, taken := seen[small]; taken {
		stop("a database can't tell %s from %s, so one of them needs another name", whole, other)
	}
	seen[small] = whole
}

// holding gives the fields of a table that hold a person, so that Lean can check a right such as team.owner.
func holding(t *program.Table) []string {
	var names []string
	for _, field := range t.Fields {
		if isUser(field.Kind) {
			names = append(names, field.Name)
		}
	}
	return names
}

func isUser(kind program.Type) bool {
	to, ours := inside(kind).(program.Points)
	return ours && to.To.Name == "User"
}

// inside gives the type behind optional.
func inside(kind program.Type) program.Type {
	if optional, ours := kind.(program.Optional); ours {
		return optional.Of
	}
	return kind
}

// unknown is something the engine doesn't know yet.
type unknown string

func stop(text string, with ...any) { panic(unknown(fmt.Sprintf(text, with...))) }

func number(n int) uint32 { return uint32(n) } //nolint:gosec // Lean checks that each fits, by writing the file once more.

func many[T any](all []T, one func(T) []uint32) []uint32 {
	wrote := []uint32{number(len(all))}
	for _, item := range all {
		wrote = append(wrote, one(item)...)
	}
	return wrote
}

func word(text string) []uint32 {
	return many([]rune(text), func(r rune) []uint32 { return []uint32{uint32(r)} })
}

func each(all []uint32) []uint32 {
	return many(all, func(n uint32) []uint32 { return []uint32{n} })
}

// file has the tables that a procedure reads, in the order in which they are first read.
type file struct {
	all  []*program.Table
	read []*table
	// functions are those that were called so far, each with its steps.
	functions []*program.Function
	works     []*work
}

func (f *file) table(of *program.Table) int {
	at := slices.IndexFunc(f.read, func(t *table) bool { return t.is == of })
	if at < 0 {
		at = len(f.read)
		f.read = append(f.read, f.open(of))
	}
	return at
}

// kind writes a type: whether it can be Nothing, what it is, and its limits or its table.
func (f *file) kind(name string, of program.Type) []uint32 {
	optional := uint32(0)
	if inside, ours := of.(program.Optional); ours {
		optional, of = 1, inside.Of
	}
	switch of := of.(type) {
	case program.Text:
		return []uint32{optional, 0, number(int(of.Low)), number(int(of.High))}
	case program.Points:
		return []uint32{optional, 1, number(slices.Index(f.all, of.To)), 0}
	}
	stop("%s is neither a text nor a row, and the engine doesn't know other types yet", name)
	return nil
}
