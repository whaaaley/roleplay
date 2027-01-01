package packed

import (
	"slices"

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

// function writes the steps of a function once. It is known before they are written, since it can call itself.
func (f *file) function(is *program.Function) {
	if slices.Contains(f.functions, is) {
		return
	}
	at := len(f.functions)
	f.functions, f.works = append(f.functions, is), append(f.works, nil)
	if len(is.Steps) == 0 {
		stop("%s is written by hand, and the engine doesn't call on other code yet", is.Name)
	}
	f.works[at] = f.worked(is.Name, is.Takes, is.Steps)
}

// reckoned writes the procedures that touch no table, and behind them the steps of these and of all functions. before is how many numbers stand in front.
func (f *file) reckoned(procedures []*program.Procedure, before int) []uint32 {
	made := make([]*work, len(procedures))
	heads := make([][]uint32, len(procedures))
	long := 1
	for i, one := range procedures {
		short(one.Name, one.Name)
		if len(one.Who.Checks) != 0 {
			stop("%s: the engine knows only who: anyone for a procedure without a table yet", one.Name)
		}
		if one.AtMost != 0 {
			stop("%s: the engine doesn't know atMost yet", one.Name)
		}
		made[i] = f.worked(one.Name, one.Takes, one.Steps)
		heads[i] = slices.Concat(word(one.Name), word(one.Fails),
			many(one.Takes, func(takes program.Parameter) []uint32 {
				short(takes.Name, one.Name+": "+takes.Name)
				return slices.Concat(word(takes.Name), f.shape(one.Name+": "+takes.Name, takes.Kind))
			}),
			f.shape(one.Name, one.Gives))
		// Behind each head stands where its steps begin.
		long += len(heads[i]) + 1
	}
	all := slices.Concat(made, f.works)
	// The steps are one list, and its length stands in front.
	at := before + long + 1
	places := map[*work]int{}
	for _, one := range all {
		places[one] = at
		at += len(one.code)
	}
	wrote := []uint32{number(len(procedures))}
	for i, head := range heads {
		wrote = append(append(wrote, head...), number(4*places[made[i]]))
	}
	wrote = append(wrote, number(at-before-long-1))
	for _, one := range all {
		for call, function := range one.calls {
			one.code[call] = number(4 * places[f.works[slices.Index(f.functions, function)]])
		}
		wrote = append(wrote, one.code...)
	}
	return wrote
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
