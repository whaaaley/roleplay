package runner

import (
	"cmp"
	"fmt"
	"maps"
	"reflect"
	"slices"
	"strings"

	"github.com/whaaaley/roleplay/src/program"
)

type (
	nothing struct{}
	// key is the id of a row.
	key struct {
		of *program.Table
		n  int64
	}
	// row is a copy of one. Nothing in it changes once it is made.
	row struct {
		key
		fields map[string]any
		// before is what was read, when a with stands behind it. named are the fields of that with.
		before *row
		named  []string
		// pick are the fields that were asked for, or nil for all, and opened what was read of the rows these point to.
		pick   []program.Picked
		opened map[string]any
		// bound says that a procedure read it, so only what pick names is known to whoever asked.
		bound  bool
		madeAt moment
	}
	rows   []row
	record struct {
		names  []string
		fields map[string]any
	}
	outcome struct{ is, says string }
	// already is AlreadyDone with the rows that were added. With any, it fits whatever they are.
	already struct {
		added []key
		any   bool
	}
)

// store keeps rows in memory, each table by its number.
type store struct {
	rows map[key]row
	last map[*program.Table]int64
	// size is how many bytes the rows take, about.
	size int
	// drawn is how many secrets there have been.
	drawn secret
	// done is the last request whose write went through, and counted are those that atMost counts.
	done    *done
	counted []counted
	// roles are the rows that a role looks at while a write is asked for its rights, or nil for the ones here. So nobody lets themselves in with the write that needs it.
	roles *store
}

func empty() *store {
	return &store{rows: map[key]row{}, last: map[*program.Table]int64{}}
}

// copySpot is about how many bytes a row or a table takes in one more copy of the store, which shares its fields.
const copySpot = 150

// copies says how many bytes one more copy of the store takes, about.
func (s *store) copies() int { return (len(s.rows)+len(s.last))*copySpot + 100 }

// records says how many bytes it keeps about requests.
func (s *store) records() int {
	bytes := len(s.counted) * countedSize
	if s.done != nil {
		bytes += len(s.done.added)*24 + 50
	}
	return bytes
}

// apart says how many bytes the rows take that another store doesn't share with this one. A changed row has fields of its own.
func (s *store) apart(from *store) int {
	bytes := 0
	for at, one := range s.rows {
		other, there := from.rows[at]
		if !there || reflect.ValueOf(one.fields).Pointer() != reflect.ValueOf(other.fields).Pointer() {
			bytes += size(one)
		}
	}
	return bytes
}

// beside says how many bytes this store takes while another one with most of the same rows is the one that counts.
func (s *store) beside(now *store) int { return s.apart(now) + s.copies() + s.records() }

func (s *store) copy() *store {
	return &store{rows: maps.Clone(s.rows), last: maps.Clone(s.last), size: s.size, drawn: s.drawn, done: s.done, counted: s.counted}
}

// more says how many bytes it takes to put this row in.
func (s *store) more(one row) int {
	if old, there := s.rows[one.key]; there {
		return size(one) - size(old)
	}
	return size(one)
}

func (s *store) put(one row) {
	s.size += s.more(one)
	s.rows[one.key] = one
}

func (s *store) drop(one row) {
	if _, there := s.rows[one.key]; there {
		s.size -= size(s.rows[one.key])
		delete(s.rows, one.key)
	}
}

func (s *store) same(other *store) bool {
	return maps.EqualFunc(s.rows, other.rows, func(a, b row) bool { return same(a, b) })
}

func (s *store) next(table *program.Table) key {
	s.last[table]++
	return key{table, s.last[table]}
}

// all gives the rows of a table in the order they were made.
func (s *store) all(table *program.Table) rows {
	var found rows
	for at, one := range s.rows {
		if at.of == table {
			found = append(found, one)
		}
	}
	slices.SortFunc(found, func(a, b row) int { return int(a.n - b.n) })
	return found
}

func (r row) field(name string) any {
	if name == "id" {
		return r.key
	}
	if name == "madeAt" {
		return r.madeAt
	}
	return r.fields[name]
}

// allowed asks a right for this field of the row. An empty field asks for the row as a whole.
func (s *store) allowed(verb program.Verb, one row, field string, by asker) bool {
	for _, right := range one.of.Rights {
		if right.Verb != verb || field != "" && field != "id" && field != "madeAt" && right.Fields != nil && !slices.Contains(right.Fields, field) {
			continue
		}
		if s.lets(right, one, by) {
			return true
		}
	}
	return false
}

func (s *store) is(who program.Who, one row, by asker) bool {
	if who.Caller != nil {
		return by.passes(who.Caller)
	}
	if who.Holder {
		return by.holds[one.key]
	}
	if who.Role == nil && by.me == nil {
		return false
	}
	at := one
	for _, name := range who.Path[:len(who.Path)-1] {
		to, points := at.field(name).(key)
		if !points {
			return false
		}
		at = s.rows[to]
	}
	last := at.field(who.Path[len(who.Path)-1])
	if who.Role != nil {
		return s.has(who.Role, last, by)
	}
	return last == by.me
}

// has says whether a role gives this person for what goes in. It goes on behind the first one it finds, since rows stand in no order here, and the work has to be the same each time.
func (s *store) has(role *program.Role, given any, by asker) bool {
	if s.roles != nil {
		s = s.roles
	}
	if _, points := given.(key); !points {
		return false
	}
	found := false
	by.spend(len(s.rows))
	for at, one := range s.rows {
		if at.of != role.From || !by.among(role, one) || !fitting(role.Where, one, one, given) {
			continue
		}
		if !slices.ContainsFunc(role.Also, func(also program.Beside) bool { return s.beyond(also, one, given, by) == also.Not }) {
			found = true
		}
	}
	return found
}

// among says whether this is the person, or one of them, that a role takes from the row it has found.
func (a asker) among(role *program.Role, one row) bool {
	if role.Take == "holder" {
		return a.holds[one.key]
	}
	return a.me != nil && one.field(role.Take) == a.me
}

// beyond says whether a row is there that a role asks for beside the one it has found.
func (s *store) beyond(also program.Beside, found row, given any, by asker) bool {
	by.spend(len(s.rows))
	for at, one := range s.rows {
		if at.of == also.Table && fitting(also.Where, one, found, given) {
			return true
		}
	}
	return false
}

// fitting holds the fields of one row against what a role wants of them.
func fitting(where []program.Match, one, found row, given any) bool {
	return !slices.ContainsFunc(where, func(match program.Match) bool {
		is := given
		if match.Other != "" {
			is = found.field(match.Other)
		} else if !match.Given {
			is = asker{}.set(match.Is)
		}
		return one.field(match.Name) != is
	})
}

// readable says whether this person may read all of these fields.
func (s *store) readable(one row, fields []string, by asker) bool {
	for _, field := range append([]string{""}, fields...) {
		if !s.allowed(program.Read, one, field, by) {
			return false
		}
	}
	return true
}

// lets says whether a right lets this person in on this row.
func (s *store) lets(right program.Right, one row, by asker) bool {
	return slices.ContainsFunc(right.Who, func(all []program.Who) bool {
		return s.each(all, one, by)
	})
}

// each says whether somebody is all of these.
func (s *store) each(all []program.Who, one row, by asker) bool {
	return !slices.ContainsFunc(all, func(who program.Who) bool { return !s.is(who, one, by) })
}

// setsTo says whether the row has the values that a right asks for. With a field, only the one of that field counts.
func setsTo(right program.Right, one row, field string, by asker) bool {
	return !slices.ContainsFunc(right.To, func(to program.Pair) bool {
		return (field == "" || field == to.Name) && one.field(to.Name) != by.set(to.Is)
	})
}

// mayAdd wants one line that fits the whole row. Two are never mixed.
func (s *store) mayAdd(one row, by asker) bool {
	return slices.ContainsFunc(one.of.Rights, func(right program.Right) bool {
		return right.Verb == program.Add && setsTo(right, one, "", by) && s.lets(right, one, by)
	})
}

// mayEdit wants a line for this field that lets the person in on the row as it was and as it will be.
func (s *store) mayEdit(one row, field string, by asker) bool {
	return slices.ContainsFunc(one.of.Rights, func(right program.Right) bool {
		return right.Verb == program.Edit && (right.Fields == nil || slices.Contains(right.Fields, field)) &&
			setsTo(right, one, field, by) && s.lets(right, *one.before, by) && s.lets(right, one, by)
	})
}

// mayWrite asks all rights that saving this row needs.
func (s *store) mayWrite(one row, by asker) bool {
	if one.before == nil && !s.mayAdd(one, by) {
		return false
	}
	for _, field := range one.named {
		if !s.mayEdit(one, field, by) {
			return false
		}
	}
	for _, field := range one.of.Fields {
		if to, asks := one.attaches(field.Name); asks {
			if target, there := s.rows[to]; !there || !s.allowed(program.Attach, target, "", by) {
				return false
			}
		}
	}
	return true
}

// attaches gives the row that this field points to from now on, when that one has a say in it.
func (r row) attaches(field string) (key, bool) {
	to, points := r.fields[field].(key)
	return to, points && to.of.Name != "User" && (r.before == nil || r.before.fields[field] != to)
}

// points names a row that this one points to and that isn't there, or gives nothing.
func (s *store) points(one row) string {
	for _, field := range one.of.Fields {
		if to, points := one.fields[field.Name].(key); points {
			if _, there := s.rows[to]; !there {
				return fmt.Sprintf("%s points to %s, which isn't saved", field.Name, shown(to))
			}
		}
	}
	return ""
}

// doubled names a unique that another row has already, or gives nothing. It tells spend how much work it takes.
func (s *store) doubled(one row, spend func(int)) string {
	for _, unique := range one.of.Uniques {
		for at, other := range s.rows {
			spend(1)
			differs := func(name string) bool {
				text, _ := one.field(name).(string)
				spend(1 + len(text)/100)
				return other.field(name) != one.field(name)
			}
			if at.of == one.of && at != one.key && !slices.ContainsFunc(unique, differs) {
				return fmt.Sprintf("there is a %s with the same %s already", one.of.Name, strings.Join(unique, " and "))
			}
		}
	}
	return ""
}

// remove takes rows away with their parts, and empties what could be Nothing. It says why when something needs one of them.
func (s *store) remove(these ...key) string {
	parts := map[key][]key{}
	for at, other := range s.rows {
		for _, field := range at.of.Fields {
			if to, points := other.fields[field.Name].(key); points && field.PartOf {
				parts[to] = append(parts[to], at)
			}
		}
	}
	gone, next := map[key]bool{}, slices.Clone(these)
	for _, one := range these {
		gone[one] = true
	}
	for len(next) > 0 {
		at := next[0]
		next = next[1:]
		for _, part := range parts[at] {
			if !gone[part] {
				gone[part] = true
				next = append(next, part)
			}
		}
	}
	for at := range gone {
		s.drop(s.rows[at])
	}
	// Sorted, so that the same row is named each time.
	left := slices.SortedFunc(maps.Keys(s.rows), func(a, b key) int {
		return cmp.Or(cmp.Compare(a.of.Name, b.of.Name), cmp.Compare(a.n, b.n))
	})
	for _, at := range left {
		now, emptied := s.rows[at], false
		for _, field := range at.of.Fields {
			to, points := now.fields[field.Name].(key)
			if !points || !gone[to] {
				continue
			}
			if _, optional := field.Kind.(program.Optional); !optional {
				return fmt.Sprintf("%s still points to %s", shown(at), shown(to))
			}
			if !emptied {
				now.fields, emptied = maps.Clone(now.fields), true
			}
			now.fields[field.Name] = nothing{}
		}
		if emptied {
			s.put(now)
		}
	}
	return ""
}
