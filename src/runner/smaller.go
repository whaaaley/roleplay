package runner

import (
	"maps"
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

// tried is how many smaller cases are looked at before the smallest so far is taken.
const tried = 1000

// smaller takes away what a case can do without. fails says whether one still shows the same.
func (m *maker) smaller(one example, fails func(example) bool) example {
	left := tried
	// try takes the new case when it still fails.
	try := func(other example, there bool) bool {
		if !there || left == 0 {
			return false
		}
		left--
		if !fails(other) {
			return false
		}
		one = other
		return true
	}
	for again := true; again; {
		again = false
		for _, at := range slices.Backward(sorted(one.store)) {
			again = try(one.without(at)) || again
		}
		for _, at := range sorted(one.store) {
			for _, field := range at.of.Fields {
				for _, is := range m.plainer(field.Kind, one.store.rows[at].fields[field.Name]) {
					if try(m.with(one, at, field.Name, is)) {
						again = true
						break
					}
				}
			}
		}
		for i, given := range m.test.Given {
			for _, is := range m.plainer(given.Kind, one.given[i]) {
				other := one
				other.given = slices.Clone(one.given)
				other.given[i] = is
				if try(other, true) {
					again = true
					break
				}
			}
		}
	}
	return one
}

// needs says whether a given or another row has something to do with this row.
func (e example) needs(at key) bool {
	holds := func(is any) bool { return touches(is, at) }
	if slices.ContainsFunc(e.given, holds) {
		return true
	}
	for _, rows := range []map[key]row{e.store.rows, e.gone} {
		for other, one := range rows {
			if other != at && slices.ContainsFunc(slices.Collect(maps.Values(one.fields)), holds) {
				return true
			}
		}
	}
	return false
}

// touches says whether a value is this row, its id or its secret, or has one of them in it.
func touches(is any, at key) bool {
	switch is := is.(type) {
	case key:
		return is == at
	case row:
		return is.key == at
	case list:
		return slices.ContainsFunc(is.items, func(one any) bool { return touches(one, at) })
	case record:
		return slices.ContainsFunc(slices.Collect(maps.Values(is.fields)), func(one any) bool { return touches(one, at) })
	}
	return false
}

// without leaves a row out, unless something needs it.
func (e example) without(at key) (example, bool) {
	if name := at.of.Secret(); e.needs(at) || name != "" && slices.Contains(e.given, e.store.rows[at].fields[name]) {
		return e, false
	}
	e.store = e.store.copy()
	e.store.drop(e.store.rows[at])
	return e, true
}

// with puts a plainer value into a row, if that still fits.
func (m *maker) with(e example, at key, name string, is any) (example, bool) {
	one := e.store.rows[at]
	one.fields = maps.Clone(one.fields)
	one.fields[name] = is
	e.store = e.store.copy()
	if !fitsIn(e.store, one, m.run.spend) {
		return e, false
	}
	e.store.put(one)
	e.given = slices.Clone(e.given)
	for i, is := range e.given {
		if was, ours := is.(row); ours && was.key == at {
			e.given[i] = one
		}
	}
	return e, true
}

// plainer gives values that are easier to read than this one and fit as well, the plainest first.
func (m *maker) plainer(kind program.Type, is any) []any {
	var all []any
	if optional, ours := kind.(program.Optional); ours {
		if (is == nothing{}) {
			return nil
		}
		return append([]any{nothing{}}, m.plainer(optional.Of, is)...)
	}
	switch is := is.(type) {
	case int64:
		limits := kind.(program.Number)
		for _, one := range []int64{0, 1, limits.Low, limits.High} {
			if one == is {
				break
			}
			if within(limits, one) {
				all = append(all, one)
			}
		}
	case string:
		limits := kind.(program.Text)
		for _, letter := range []string{"a", "b", "c"} {
			one := strings.Repeat(letter, int(max(limits.Low, min(1, limits.High))))
			if one == is {
				break
			}
			all = append(all, one)
		}
	case bool:
		if is {
			all = append(all, false)
		}
	case moment:
		if is != m.now {
			all = append(all, m.now)
		}
	case list:
		of := kind.(program.List)
		if int64(len(is.items)) > of.Low {
			all = append(all, m.run.listed(is.items[:of.Low]), m.run.listed(is.items[:len(is.items)-1]))
		}
		for i, item := range is.items {
			for _, one := range m.plainer(of.Of, item) {
				items := slices.Clone(is.items)
				items[i] = one
				all = append(all, m.run.listed(items))
			}
		}
	case record:
		of := kind.(program.Set)
		for i, name := range of.Names {
			for _, one := range m.plainer(of.Kinds[i], is.fields[name]) {
				other := record{names: is.names, fields: maps.Clone(is.fields)}
				other.fields[name] = one
				all = append(all, other)
			}
		}
	case choice:
		if first := (choice{is.of, is.of.Values[0]}); is != first {
			all = append(all, first)
		}
	}
	return all
}
