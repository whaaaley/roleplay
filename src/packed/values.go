package packed

import (
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// value writes the steps that put a value on the stack. It gives what kind of value that is, of which only the shape counts here: the checker has looked at the limits.
func (w *work) value(is program.Value) program.Type {
	switch is := is.(type) {
	case program.FixedNumber:
		w.fixed(is.Is)
		return program.Number{Low: is.Is, High: is.Is}
	case program.FixedText:
		w.put(workText)
		w.put(word(is.Is)...)
		return program.Text{}
	case program.FixedBoolean:
		w.fixed(truth(is.Is))
		return program.Boolean{}
	case program.FixedNothing:
		w.fixed(nothing)
		return program.Missing{}
	case program.FixedChoice:
		w.fixed(int64(slices.Index(is.Of.Values, is.Is)))
		return program.Choice{Of: is.Of}
	case program.Named:
		w.put(workName, w.places[is.Slot])
		return w.kinds[is.Slot]
	case program.Math:
		w.both(is.Left, is.Right)
		w.put(signs[is.Sign])
		return program.Number{}
	case program.Join:
		w.both(is.Left, is.Right)
		w.put(workJoin, letter)
		return program.Text{}
	case program.AsText:
		w.value(is.Of)
		w.put(workDigits)
		return program.Text{}
	case program.Length:
		w.value(is.Of)
		w.put(workLong)
		return program.Number{}
	case program.Start:
		w.both(is.Of, is.Count)
		w.put(workFirst)
		return program.Text{}
	case program.Call:
		return w.call(is)
	case program.Compare:
		w.compare(is)
		return program.Boolean{}
	case program.Both:
		// True is 1 and false is 0, so both hold when their product is 1. No side can go wrong, so the right one is worked out in any case.
		w.both(is.Left, is.Right)
		w.put(workMul)
		return program.Boolean{}
	case program.Either:
		w.value(is.Left)
		w.put(workNot)
		w.value(is.Right)
		w.put(workNot, workMul, workNot)
		return program.Boolean{}
	case program.Not:
		w.value(is.Of)
		w.put(workNot)
		return program.Boolean{}
	}
	return w.made(is)
}

// made writes the values that are made of several others.
func (w *work) made(is program.Value) program.Type {
	switch is := is.(type) {
	case program.Fields:
		return w.fields(is)
	case program.FieldOf:
		set, ours := inside(w.value(is.Of)).(program.Set)
		if !ours {
			w.stop("the engine doesn't know yet where %s stands", is.Name)
		}
		return w.field(set, is.Name)
	case program.With:
		return w.with(is)
	case program.Pick:
		return w.pick(is)
	case program.Items:
		return w.items(is)
	case program.Chain:
		left := w.value(is.Left)
		right := w.value(is.Right)
		w.put(workJoin, value)
		return wider(left, right)
	case program.First:
		kind := w.value(is.Of)
		w.put(workItem, 0)
		return item(kind)
	case program.Rest:
		kind := w.value(is.Of)
		w.put(workRest)
		return kind
	case program.Cut:
		kind := w.value(is.Of)
		w.value(is.Count)
		w.put(workFirst)
		return kind
	case program.Over:
		return w.over(is)
	case program.Where:
		return w.where(is)
	case program.In:
		kind := w.value(is.Item)
		held := w.room()
		w.put(workSet, held)
		w.among(held, kind, func() program.Type { return w.value(is.List) })
		return program.Boolean{}
	}
	w.stop("it uses something in a calculation that the engine doesn't know yet")
	return nil
}

func truth(is bool) int64 {
	if is {
		return 1
	}
	return 0
}

// item gives what a list holds.
func item(kind program.Type) program.Type {
	if list, ours := inside(kind).(program.List); ours {
		return list.Of
	}
	return nil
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

func (w *work) both(left, right program.Value) {
	w.value(left)
	w.value(right)
}

func (w *work) call(is program.Call) program.Type {
	for _, given := range is.Given {
		w.value(given)
	}
	w.file.function(is.Function)
	w.put(workCall, 0)
	w.calls[len(w.code)-1] = is.Function
	return is.Function.Gives
}

// compare knows only what less, the same number and the same text say. The rest are these with their sides or their answer turned around.
func (w *work) compare(is program.Compare) {
	switch is.Sign {
	case "<":
		w.both(is.Left, is.Right)
		w.put(workLess)
	case ">":
		w.both(is.Right, is.Left)
		w.put(workLess)
	case "<=":
		w.both(is.Right, is.Left)
		w.put(workLess, workNot)
	case ">=":
		w.both(is.Left, is.Right)
		w.put(workLess, workNot)
	default:
		if empty(is.Right) || empty(is.Left) {
			of := is.Left
			if empty(is.Left) {
				of = is.Right
			}
			w.value(of)
			w.put(workLong, workNot)
		} else {
			left := w.value(is.Left)
			w.same(wider(left, w.value(is.Right)))
		}
		if is.Sign == "!=" {
			w.put(workNot)
		}
	}
}

func empty(is program.Value) bool {
	items, ours := is.(program.Items)
	return ours && len(items.Is) == 0
}

// same asks whether the two on the stack are the same. Of a kind that is only looked at for Nothing, the number says enough.
func (w *work) same(kind program.Type) {
	if _, ours := inside(kind).(program.Text); ours {
		w.put(workSame)
		return
	}
	w.put(workEqual)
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

// field takes one field of the set on the stack.
func (w *work) field(set program.Set, name string) program.Type {
	sorted := order(set.Names, set.Kinds)
	at := slices.Index(sorted.Names, name)
	if at < 0 {
		w.stop("the engine doesn't find %s", name)
	}
	w.put(workItem, number(at))
	return sorted.Kinds[at]
}

// gather makes a set or a list of so many values on the stack.
func (w *work) gather(many int) {
	w.fixed(int64(many))
	w.put(workList)
}

func (w *work) fields(is program.Fields) program.Type {
	pairs := slices.SortedFunc(slices.Values(is.Pairs), func(a, b program.Pair) int { return strings.Compare(a.Name, b.Name) })
	set := program.Set{}
	for _, pair := range pairs {
		set.Names, set.Kinds = append(set.Names, pair.Name), append(set.Kinds, w.value(pair.Is))
	}
	w.gather(len(pairs))
	return set
}

func (w *work) items(is program.Items) program.Type {
	var of program.Type
	for _, one := range is.Is {
		of = wider(of, w.value(one))
	}
	w.gather(len(is.Is))
	return program.List{Of: of}
}

// held gives the value on the stack a place, and its set in order.
func (w *work) held(of program.Value) (uint32, program.Type) {
	kind := w.value(of)
	at := w.room()
	w.put(workSet, at)
	return at, kind
}

func (w *work) with(is program.With) program.Type {
	at, kind := w.held(is.Of)
	set, ours := inside(kind).(program.Set)
	if !ours {
		w.stop("the engine knows with only on a set of fields here yet")
	}
	set = order(set.Names, set.Kinds)
	for i, name := range set.Names {
		if set := slices.IndexFunc(is.Fields, func(pair program.Pair) bool { return pair.Name == name }); set >= 0 {
			w.value(is.Fields[set].Is)
			continue
		}
		w.put(workName, at, workItem, number(i))
	}
	w.gather(len(set.Names))
	return set
}

// pick works on a set, and on a list of them.
func (w *work) pick(is program.Pick) program.Type {
	at, kind := w.held(is.Of)
	if list, ours := inside(kind).(program.List); ours {
		var made program.Type
		w.each(at, func(one uint32, _ func()) { made = w.picks(one, list.Of, is.Fields) }, true)
		return program.List{Of: made}
	}
	return w.picks(at, kind, is.Fields)
}

func (w *work) picks(at uint32, kind program.Type, fields []program.Picked) program.Type {
	set, ours := inside(kind).(program.Set)
	if !ours {
		w.stop("the engine knows pick only on a set of fields here yet")
	}
	fields = slices.SortedFunc(slices.Values(fields), func(a, b program.Picked) int { return strings.Compare(a.Name, b.Name) })
	made := program.Set{}
	for _, picked := range fields {
		w.put(workName, at)
		kind := w.field(set, picked.Name)
		if len(picked.Open) > 0 {
			inner := w.room()
			w.put(workSet, inner)
			kind = w.picks(inner, kind, picked.Open)
		}
		made.Names, made.Kinds = append(made.Names, picked.Name), append(made.Kinds, kind)
	}
	w.gather(len(fields))
	return made
}

// each goes through the list at a place, which is empty afterwards. does gets the place of the item, and a way to leave it out. With keeps, one value of each item stays on the stack, and they become a list.
func (w *work) each(list uint32, does func(one uint32, leave func()), keeps bool) {
	one, count := w.room(), w.room()
	if keeps {
		w.fixed(0)
		w.put(workSet, count)
	}
	begins := len(w.code)
	w.put(workName, list, workLong)
	end := w.jump(workUnless)
	w.put(workName, list, workItem, 0, workSet, one, workName, list, workRest, workSet, list)
	does(one, func() { w.back(workUnless, begins) })
	if keeps {
		w.put(workName, count)
		w.fixed(1)
		w.put(workAdd, workSet, count)
	}
	w.back(workJump, begins)
	w.here(end)
	if keeps {
		w.put(workName, count, workList)
	}
}

func (w *work) over(is program.Over) program.Type {
	list, kind := w.held(is.In)
	named := func(one uint32) {
		w.places[is.Slot], w.kinds[is.Slot] = one, item(kind)
	}
	switch is.How {
	case "sum":
		w.fixed(0)
		w.each(list, func(one uint32, _ func()) {
			named(one)
			w.value(is.Is)
			w.put(workAdd)
		}, false)
		return program.Number{}
	case "every":
		w.any(list, func(one uint32) {
			named(one)
			w.value(is.Is)
			w.put(workNot)
		})
		w.put(workNot)
		return program.Boolean{}
	}
	var of program.Type
	w.each(list, func(one uint32, _ func()) {
		named(one)
		of = w.value(is.Is)
	}, true)
	return program.List{Of: of}
}

// any asks whether something is true of one item at least, and looks no further once it is.
func (w *work) any(list uint32, holds func(one uint32)) {
	found := w.room()
	w.fixed(0)
	w.put(workSet, found)
	w.each(list, func(one uint32, leave func()) {
		holds(one)
		leave()
		// The list is as good as empty now, so the loop ends by itself.
		w.fixed(1)
		w.put(workSet, found)
		w.fixed(0)
		w.put(workSet, list)
	}, false)
	w.put(workName, found)
}

// among asks whether the value at a place is in a list.
func (w *work) among(held uint32, kind program.Type, list func() program.Type) {
	of := list()
	at := w.room()
	w.put(workSet, at)
	w.any(at, func(one uint32) {
		w.put(workName, held, workName, one)
		w.same(wider(kind, item(of)))
	})
}

func (w *work) where(is program.Where) program.Type {
	list, kind := w.held(is.Of)
	set, ours := inside(item(kind)).(program.Set)
	if !ours {
		w.stop("the engine knows where only on a list of sets of fields here yet")
	}
	// What the fields are held against is the same for each item.
	against := make([]uint32, len(is.Pairs))
	kinds := make([]program.Type, len(is.Pairs))
	for i, pair := range is.Pairs {
		against[i], kinds[i] = w.held(pair.Is)
	}
	w.each(list, func(one uint32, leave func()) {
		for i, pair := range is.Pairs {
			w.put(workName, one)
			kind := w.field(set, pair.Name)
			if pair.In {
				held := w.room()
				w.put(workSet, held)
				w.among(held, kind, func() program.Type {
					w.put(workName, against[i])
					return kinds[i]
				})
			} else {
				w.put(workName, against[i])
				w.same(wider(kind, kinds[i]))
			}
			leave()
		}
		w.put(workName, one)
	}, true)
	return kind
}
