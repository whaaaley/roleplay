package packed

import (
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// What a value is that goes into a calculation or comes out. docs/file.md has the same list.
const (
	kindText = iota
	_
	kindNumber
	kindBoolean
	kindChoice
	kindList
	kindSet
)

// function gives the place of a function among those that are called, and reads it when it is new. Those it calls itself stand in front of it, so that each calls only what is known already, or itself.
func (f *file) function(is *program.Function) uint32 {
	if at := slices.Index(f.functions, is); at >= 0 {
		return number(at)
	}
	var calls []*program.Function
	for one := range is.Uses {
		if called, ours := one.(*program.Function); ours && called != is {
			calls = append(calls, called)
		}
	}
	// A map has no order, and the same program has to make the same file each time. A name stands once in a whole program.
	slices.SortFunc(calls, func(a, b *program.Function) int { return strings.Compare(a.Name, b.Name) })
	for _, one := range calls {
		f.function(one)
	}
	at := len(f.functions)
	f.functions, f.works = append(f.functions, is), append(f.works, nil)
	f.works[at] = f.worked(is.Name, is.Takes, is.Steps)
	return number(at)
}

// reckoned writes the procedures that touch no table, the functions they call, and behind them the steps of all. before is how many numbers stand in front.
func (f *file) reckoned(procedures []*program.Procedure, before int) []uint32 {
	made, heads := make([]*work, len(procedures)), make([][]uint32, len(procedures))
	for i, one := range procedures {
		if len(one.Who.Checks) != 0 {
			stop("%s: the engine knows only who: anyone for a procedure without a table yet", one.Name)
		}
		if one.AtMost != 0 {
			stop("%s: the engine doesn't know atMost yet", one.Name)
		}
		made[i] = f.worked(one.Name, one.Takes, one.Steps)
		heads[i] = slices.Concat(word(one.Fails), f.head(made[i], one.Takes, one.Gives, nil))
	}
	// Reading the procedures has found the functions.
	functions := make([][]uint32, len(f.works))
	for i, one := range f.works {
		functions[i] = f.head(one, f.functions[i].Takes, f.functions[i].Gives, f.functions[i].Cases)
	}
	// Behind each head stands the byte where its steps begin. Three lists have their length in front.
	at := before + 3
	for _, head := range slices.Concat(heads, functions) {
		at += len(head) + 1
	}
	begins := make([]uint32, 0, len(made)+len(f.works))
	all := slices.Concat(made, f.works)
	for _, one := range all {
		begins = append(begins, number(4*at))
		at += len(one.code)
	}
	wrote := []uint32{number(len(heads))}
	for i, head := range heads {
		wrote = append(append(wrote, head...), begins[i])
	}
	wrote = append(wrote, number(len(functions)))
	for i, head := range functions {
		wrote = append(append(wrote, head...), begins[len(made)+i])
	}
	var steps []uint32
	for _, one := range all {
		for call, function := range one.calls {
			one.code[call] = begins[len(made)+int(function)]
		}
		steps = append(steps, one.code...)
	}
	return slices.Concat(wrote, []uint32{number(len(steps))}, steps)
}

// head writes what goes in and out, how many names there are, what comes out in each case when a test says so, and the lines. How many numbers these take stands in front of them, so that the glue can pass them by.
func (f *file) head(w *work, takes []program.Parameter, gives program.Type, cases []int64) []uint32 {
	short(w.name, w.name)
	return slices.Concat(word(w.name),
		many(takes, func(takes program.Parameter) []uint32 {
			short(takes.Name, w.name+": "+takes.Name)
			return slices.Concat(word(takes.Name), f.shape(w.name+": "+takes.Name, takes.Kind))
		}),
		f.shape(w.name, gives), []uint32{w.names}, each(slices.Concat(many(cases, wide), many(w.lines, line.words))))
}

// shape writes what a value is that goes in or out, with its limits.
func (f *file) shape(name string, of program.Type) []uint32 {
	optional := uint32(0)
	if inside, ours := of.(program.Optional); ours {
		optional, of = 1, inside.Of
	}
	switch of := of.(type) {
	case program.Text:
		return []uint32{optional, kindText, number(int(of.Low)), number(int(of.High))}
	case program.Number:
		return slices.Concat([]uint32{optional, kindNumber}, wide(of.Low), wide(of.High))
	case program.Boolean:
		return []uint32{optional, kindBoolean}
	case program.Choice:
		return slices.Concat([]uint32{optional, kindChoice}, many(of.Of.Values, word))
	case program.List:
		if of.Of == nil {
			break
		}
		return slices.Concat([]uint32{optional, kindList, number(int(of.Low)), number(int(of.High))}, f.shape(name, of.Of))
	case program.Set:
		set := order(of.Names, of.Kinds)
		wrote := []uint32{optional, kindSet, number(len(set.Names))}
		for i, field := range set.Names {
			wrote = slices.Concat(wrote, word(field), f.shape(name+"."+field, set.Kinds[i]))
		}
		return wrote
	}
	stop("%s: the engine doesn't know such a value in a calculation yet", name)
	return nil
}

// wide writes a number of 64 bits, the lower half first.
func wide(is int64) []uint32 {
	all := uint64(is) //nolint:gosec // The same 64 bits, read as a number without a sign.
	return []uint32{uint32(all), uint32(all >> 32)}
}
