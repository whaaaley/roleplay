package packed

import (
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// value reads a value. It gives what kind of value that is, of which only the shape counts here: the checker has looked at the limits.
func (w *work) value(is program.Value) (node, program.Type) {
	switch is := is.(type) {
	case program.FixedNumber:
		return fixed(is.Is), program.Number{}
	case program.FixedText:
		return text(is.Is), program.Text{}
	case program.FixedBoolean:
		if is.Is {
			return fixed(1), program.Boolean{}
		}
		return fixed(0), program.Boolean{}
	case program.FixedNothing:
		return fixed(nothing), program.Missing{}
	case program.FixedChoice:
		return fixed(slices.Index(is.Of.Values, is.Is)), program.Choice{Of: is.Of}
	case program.Named:
		return name(w.places[is.Slot]), w.kinds[is.Slot]
	case program.Math:
		return two{signs[is.Sign], w.plain(is.Left), w.plain(is.Right)}, program.Number{}
	case program.Join:
		return join{letter, w.plain(is.Left), w.plain(is.Right)}, program.Text{}
	case program.AsText:
		return one{workDigits, w.plain(is.Of)}, program.Text{}
	case program.Length:
		return one{workLong, w.plain(is.Of)}, program.Number{}
	case program.Start:
		return two{workFirst, w.plain(is.Of), w.plain(is.Count)}, program.Text{}
	case program.Compare:
		return w.compare(is), program.Boolean{}
	case program.Both:
		// True is 1 and false is 0, so both hold when their product is 1. No side can go wrong, so the right one is worked out in any case.
		return two{workMul, w.plain(is.Left), w.plain(is.Right)}, program.Boolean{}
	case program.Either:
		return not(two{workMul, not(w.plain(is.Left)), not(w.plain(is.Right))}), program.Boolean{}
	case program.Not:
		return not(w.plain(is.Of)), program.Boolean{}
	case program.Call:
		given := make([]node, len(is.Given))
		for i, one := range is.Given {
			given[i] = w.plain(one)
		}
		return call{w.file.function(is.Function), given}, is.Function.Gives
	}
	return w.made(is)
}

// plain is a value of which nobody asks what kind it is.
func (w *work) plain(is program.Value) node {
	made, _ := w.value(is)
	return made
}

// made reads the values that are made of several others.
func (w *work) made(is program.Value) (node, program.Type) {
	switch is := is.(type) {
	case program.Fields:
		return w.fields(is)
	case program.FieldOf:
		of, kind := w.value(is.Of)
		return w.field(of, w.set(kind), is.Name)
	case program.With:
		return w.with(is)
	case program.Pick:
		return w.pick(is)
	case program.Items:
		items, of := make(list, len(is.Is)), program.Type(nil)
		for i, one := range is.Is {
			made, kind := w.value(one)
			items[i], of = made, wider(of, kind)
		}
		return items, program.List{Of: of}
	case program.Chain:
		left, one := w.value(is.Left)
		right, other := w.value(is.Right)
		return join{value, left, right}, wider(one, other)
	case program.First:
		of, kind := w.value(is.Of)
		return part{0, of}, item(kind)
	case program.Rest:
		of, kind := w.value(is.Of)
		return one{workRest, of}, kind
	case program.Cut:
		of, kind := w.value(is.Of)
		return two{workFirst, of, w.plain(is.Count)}, kind
	case program.Over:
		return w.over(is)
	case program.Where:
		return w.where(is)
	case program.In:
		held, kind := w.value(is.Item)
		at := w.room()
		in, of := w.value(is.List)
		return let{at, held, w.among(name(at), kind, in, of)}, program.Boolean{}
	}
	w.stop("it uses something in a calculation that the engine doesn't know yet")
	return nil, nil
}

func not(of node) node { return one{workNot, of} }

// item gives what a list holds.
func item(kind program.Type) program.Type {
	if list, ours := inside(kind).(program.List); ours {
		return list.Of
	}
	return nil
}

// set gives the fields of a set, in order.
func (w *work) set(kind program.Type) program.Set {
	set, ours := inside(kind).(program.Set)
	if !ours {
		w.stop("the engine knows only the fields of a set in a calculation yet, and no row")
	}
	return order(set.Names, set.Kinds)
}

// wider gives the kind of the two that says more, since [ ] doesn't say what would be in it.
func wider(one, other program.Type) program.Type {
	if list, ours := one.(program.List); ours && list.Of == nil {
		return other
	}
	if _, missing := one.(program.Missing); missing || one == nil {
		return other
	}
	return one
}

// compare knows only what less, the same number and the same text say. The rest are these with their sides or their answer turned around.
func (w *work) compare(is program.Compare) node {
	if is.Sign == "==" || is.Sign == "!=" {
		made := w.alike(is.Left, is.Right)
		if is.Sign == "!=" {
			return not(made)
		}
		return made
	}
	left, right := w.plain(is.Left), w.plain(is.Right)
	if is.Sign == ">" || is.Sign == "<=" {
		left, right = right, left
	}
	made := two{workLess, left, right}
	if is.Sign == "<=" || is.Sign == ">=" {
		return not(made)
	}
	return made
}

// alike asks whether two values are the same. Beside [ ] that is whether there is nothing in a list.
func (w *work) alike(left, right program.Value) node {
	if empty(left) {
		left, right = right, left
	}
	if empty(right) {
		return not(one{workLong, w.plain(left)})
	}
	first, kind := w.value(left)
	second, other := w.value(right)
	return same(first, second, wider(kind, other))
}

func empty(is program.Value) bool {
	items, ours := is.(program.Items)
	return ours && len(items.Is) == 0
}

// same compares two texts letter by letter. Of every other kind the number says enough, also where it is only held against Nothing.
func same(left, right node, kind program.Type) node {
	if _, ours := inside(kind).(program.Text); ours {
		return two{workSame, left, right}
	}
	return two{workEqual, left, right}
}

// order puts the fields of every set in one order, by their names, so that two sets with the same fields look alike however they were written.
func order(names []string, kinds []program.Type) program.Set {
	places := make([]int, len(names))
	for i := range places {
		places[i] = i
	}
	slices.SortFunc(places, func(a, b int) int { return strings.Compare(names[a], names[b]) })
	set := program.Set{}
	for _, at := range places {
		set.Names, set.Kinds = append(set.Names, names[at]), append(set.Kinds, kinds[at])
	}
	return set
}

func (w *work) field(of node, set program.Set, name string) (node, program.Type) {
	at := slices.Index(set.Names, name)
	if at < 0 {
		w.stop("the engine doesn't find %s", name)
	}
	return part{number(at), of}, set.Kinds[at]
}

func (w *work) fields(is program.Fields) (node, program.Type) {
	pairs := slices.SortedFunc(slices.Values(is.Pairs), func(a, b program.Pair) int { return strings.Compare(a.Name, b.Name) })
	made, set := make(list, len(pairs)), program.Set{}
	for i, pair := range pairs {
		is, kind := w.value(pair.Is)
		made[i] = is
		set.Names, set.Kinds = append(set.Names, pair.Name), append(set.Kinds, kind)
	}
	return made, set
}

func (w *work) with(is program.With) (node, program.Type) {
	of, kind := w.value(is.Of)
	set, at := w.set(kind), w.room()
	made := make(list, len(set.Names))
	for i, field := range set.Names {
		made[i] = part{number(i), name(at)}
		if new := slices.IndexFunc(is.Fields, func(pair program.Pair) bool { return pair.Name == field }); new >= 0 {
			made[i] = w.plain(is.Fields[new].Is)
		}
	}
	return let{at, of, made}, set
}

// pick works on a set, and on a list of them.
func (w *work) pick(is program.Pick) (node, program.Type) {
	of, kind := w.value(is.Of)
	if list, ours := inside(kind).(program.List); ours {
		loop := kept{left: w.room(), item: w.room(), count: w.room(), of: of}
		made, kind := w.picks(name(loop.item), list.Of, is.Fields)
		loop.is = made
		return loop, program.List{Of: kind}
	}
	at := w.room()
	made, kind := w.picks(name(at), kind, is.Fields)
	return let{at, of, made}, kind
}

func (w *work) picks(from name, kind program.Type, fields []program.Picked) (node, program.Type) {
	set := w.set(kind)
	fields = slices.SortedFunc(slices.Values(fields), func(a, b program.Picked) int { return strings.Compare(a.Name, b.Name) })
	made, gives := make(list, len(fields)), program.Set{}
	for i, picked := range fields {
		is, kind := w.field(from, set, picked.Name)
		if len(picked.Open) > 0 {
			at := w.room()
			inner, opened := w.picks(name(at), kind, picked.Open)
			is, kind = let{at, is, inner}, opened
		}
		made[i] = is
		gives.Names, gives.Kinds = append(gives.Names, picked.Name), append(gives.Kinds, kind)
	}
	return made, gives
}

func (w *work) over(is program.Over) (node, program.Type) {
	of, kind := w.value(is.In)
	left := w.room()
	at := w.place(is.Slot, item(kind))
	switch is.How {
	case "sum":
		return sum{left, at, of, w.plain(is.Is)}, program.Number{}
	case "every":
		// It holds for each when there is none for which it doesn't.
		return not(some{left, at, of, not(w.plain(is.Is))}), program.Boolean{}
	}
	made, gives := w.value(is.Is)
	return kept{left: left, item: at, count: w.room(), of: of, is: made}, program.List{Of: gives}
}

// among asks whether a value is in a list.
func (w *work) among(held node, kind program.Type, in node, of program.Type) node {
	left, at := w.room(), w.room()
	return some{left, at, in, same(held, name(at), wider(kind, item(of)))}
}

func (w *work) where(is program.Where) (node, program.Type) {
	of, kind := w.value(is.Of)
	set := w.set(item(kind))
	loop := kept{left: w.room(), item: w.room(), count: w.room(), of: of}
	loop.is = name(loop.item)
	// What the fields are held against is the same for each item, so it is worked out once, in front.
	against := make([]let, len(is.Pairs))
	for i, pair := range is.Pairs {
		to, other := w.value(pair.Is)
		against[i] = let{at: w.room(), is: to}
		held, kind := w.field(name(loop.item), set, pair.Name)
		if pair.In {
			loop.only = append(loop.only, w.among(held, kind, name(against[i].at), other))
		} else {
			loop.only = append(loop.only, same(held, name(against[i].at), wider(kind, other)))
		}
	}
	made := node(loop)
	for _, one := range slices.Backward(against) {
		one.then = made
		made = one
	}
	return made, kind
}
