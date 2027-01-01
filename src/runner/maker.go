package runner

import (
	"hash/fnv"
	"maps"
	"math/rand/v2"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/whaaaley/roleplay/src/program"
)

type (
	// example is one made-up case: the rows that are there, and what stands for each given.
	example struct {
		store *store
		given []any
		// gone are rows that aren't stored, though an id or a secret of theirs is handed in.
		gone map[key]row
	}
	// maker makes up cases for a test.
	maker struct {
		run *Runner
		*Hints
	}
	// Hints are what the cases of a test are made from. With the same ones, they are the same cases.
	Hints struct {
		test program.Test
		seed uint64
		now  moment
		// tables are those whose rows can make a difference, with that of the people first.
		tables []*program.Table
		// numbers and texts are those that stand in the test and in all it asks, since they are where something changes. roles are those it asks about.
		numbers []int64
		texts   []string
		roles   []*program.Role
	}
	// making is the case under way. used are the values that stand somewhere in it, so that two of them are often the same.
	making struct {
		*maker
		*rand.Rand
		example
		used  []any
		under map[*program.Table]bool
	}
)

// Hint looks for what the cases of a test about every case are made from.
func Hint(test program.Test) *Hints {
	title := fnv.New64a()
	title.Write([]byte(test.Title))
	m := &Hints{test: test, seed: title.Sum64(), now: clock}
	// near are the tables that the test names, or something it asks, and removed those that can lose rows.
	near, removed := map[*program.Table]bool{}, map[*program.Table]bool{}
	program.Walk([]any{test.Steps, test.Given}, func(at any) bool {
		switch at := at.(type) {
		case program.FixedNumber:
			m.numbers = append(m.numbers, at.Is)
		case program.FixedText:
			m.texts = append(m.texts, at.Is)
		case program.Clock:
			m.now = moment(at.At)
		case *program.Role:
			m.roles = append(m.roles, at)
		case *program.Table:
			near[at] = true
		case program.Delete:
			removed[at.Table] = true
		}
		return true
	})
	spreads(test.Tables, near, removed)
	for i, table := range test.Tables {
		if i == 0 || near[table] {
			m.tables = append(m.tables, table)
		}
	}
	return m
}

// spreads adds the tables that have a say when a row goes: those with parts of it, which go too, and all others that point to one.
func spreads(tables []*program.Table, near, removed map[*program.Table]bool) {
	for more := true; more; {
		more = false
		for _, table := range tables {
			for _, field := range table.Fields {
				if to := points(sure(field.Kind)); to == nil || !removed[to] {
					continue
				}
				near[table] = true
				if field.PartOf && !removed[table] {
					removed[table], more = true, true
				}
			}
		}
	}
}

// made gives the case with this number. lacks is a table of which no row could be made.
func (m *maker) made(at int) (one example, lacks string) {
	c := &making{maker: m, Rand: rand.New(rand.NewPCG(m.seed, uint64(at))), under: map[*program.Table]bool{}}
	// What the case before took is free again.
	r := m.run
	r.store, r.last, r.held, r.pending, r.kept = empty(), request{}, 0, 0, 0
	c.example = example{store: empty(), gone: map[key]row{}}
	for i, table := range m.tables {
		count := c.IntN(4)
		if i == 0 {
			// The first table has the people.
			count = 1 + c.IntN(4)
		}
		for range count {
			c.adds(table, nil)
		}
	}
	c.fills()
	for _, given := range m.test.Given {
		if table := points(given.Kind); table != nil && len(c.store.all(table)) == 0 {
			if _, there := c.adds(table, nil); !there {
				return one, table.Name
			}
		}
		is := c.value(given.Kind)
		c.given = append(c.given, is)
	}
	if c.IntN(3) > 0 {
		c.casts()
	}
	// What was given can have changed since.
	for i, is := range c.given {
		if was, ours := is.(row); ours {
			c.given[i] = c.store.rows[was.key]
		}
	}
	return c.example, ""
}

// points gives the table of a given that is a row or an id, which needs one to be there.
func points(kind program.Type) *program.Table {
	switch kind := kind.(type) {
	case program.Row:
		return kind.Of
	case program.Points:
		return kind.To
	}
	return nil
}

// adds makes a row with these fields and stores it, unless none fits.
func (c *making) adds(table *program.Table, set map[string]any) (row, bool) {
	one, there := c.fresh(table, set)
	if there {
		c.store.put(one)
	}
	return one, there
}

// fresh makes a row that fits its table and the rows that are there.
func (c *making) fresh(table *program.Table, set map[string]any) (row, bool) {
	// A row that needs another one, which needs it in turn, can't be made.
	if c.under[table] {
		return row{}, false
	}
	c.under[table] = true
	defer delete(c.under, table)
	for _, field := range table.Fields {
		if to := points(field.Kind); to != nil && set[field.Name] == nil && len(c.store.all(to)) == 0 {
			if _, there := c.adds(to, nil); !there {
				return row{}, false
			}
		}
	}
	one := row{key: c.store.next(table), madeAt: c.now, fields: map[string]any{}}
	draws := func(name string) {
		if is, there := set[name]; there {
			one.fields[name] = is
		} else {
			one.fields[name] = c.field(*table.Field(name))
		}
	}
	for _, field := range table.Fields {
		draws(field.Name)
	}
	// Whatever doesn't fit is drawn once more, and the rest stays.
	for range 200 {
		c.run.spend(10)
		if rule := untrue(one); rule != nil {
			name := rule.Left
			if rule.Right != "" && c.IntN(2) == 0 {
				name = rule.Right
			}
			draws(name)
			if is, ours := c.beside(rule, one, name); ours && set[name] == nil && c.IntN(2) == 0 {
				one.fields[name] = is
			}
			continue
		}
		if c.store.doubled(one, c.run.spend) == "" {
			return one, true
		}
		for _, unique := range table.Uniques {
			if name := unique[c.IntN(len(unique))]; name != "id" {
				draws(name)
			}
		}
	}
	return row{}, false
}

// field makes up what stands in a field. A row points only to one that is there.
func (c *making) field(field program.Field) any {
	to := points(sure(field.Kind))
	if to == nil {
		return c.value(field.Kind)
	}
	if _, optional := field.Kind.(program.Optional); optional && c.IntN(3) == 0 {
		return nothing{}
	}
	return c.picked(to)
}

// beside gives a value for a field that is the same as what a line of always compares it with, or next to it.
func (c *making) beside(rule *program.Rule, one row, name string) (any, bool) {
	var is any
	switch {
	case rule.Right == "":
		is = asker{}.set(rule.Is)
	case name == rule.Left:
		is = one.fields[rule.Right]
	default:
		is = one.fields[rule.Left]
	}
	kind := one.of.Field(name).Kind
	switch value := is.(type) {
	case int64:
		value += int64(c.IntN(3) - 1)
		number, ours := sure(kind).(program.Number)
		return value, ours && within(number, value)
	case moment:
		return value + moment(c.IntN(3)-1), true
	case string:
		text, ours := sure(kind).(program.Text)
		return value, ours && within(program.Number{Low: text.Low, High: text.High}, int64(utf8.RuneCountInString(value)))
	case nothing:
		return value, sure(kind) != kind
	}
	return is, true
}

// sure takes the Nothing away that a value could be.
func sure(kind program.Type) program.Type {
	if optional, ours := kind.(program.Optional); ours {
		return optional.Of
	}
	return kind
}

func (c *making) fitting(one row) bool { return fitsIn(c.store, one, c.run.spend) }

// fitsIn says whether a row keeps to all that its table says.
func fitsIn(s *store, one row, spend func(int)) bool {
	spend(10)
	return breaks(one) == "" && s.doubled(one, spend) == ""
}

// fills lets some of the fields that could be Nothing point to rows that were made after theirs.
func (c *making) fills() {
	for _, at := range sorted(c.store) {
		for _, field := range at.of.Fields {
			optional, ours := field.Kind.(program.Optional)
			if !ours || points(optional.Of) == nil || len(c.store.all(points(optional.Of))) == 0 || c.IntN(3) > 0 {
				continue
			}
			c.sets(c.store.rows[at], field.Name, c.picked(points(optional.Of)))
		}
	}
}

// sets puts a value into a stored row, if that still fits.
func (c *making) sets(one row, name string, is any) {
	one.fields = maps.Clone(one.fields)
	one.fields[name] = is
	if c.fitting(one) {
		c.store.put(one)
	}
}

// picked gives the id of a row that is there.
func (c *making) picked(table *program.Table) any {
	all := c.store.all(table)
	if len(all) == 0 {
		return nothing{}
	}
	return all[c.IntN(len(all))].key
}

// casts gives somebody a role about one of the rows, or makes it theirs. Both are what rights are about, so they have to come up often.
func (c *making) casts() {
	var people []key
	var about []row
	for _, is := range c.given {
		switch is := is.(type) {
		case row:
			if is.of.Name == "User" {
				people = append(people, is.key)
			}
			about = append(about, is)
		case key:
			if is.of.Name == "User" {
				people = append(people, is)
			}
			if one, there := c.store.rows[is]; there {
				about = append(about, one)
			}
		}
	}
	if len(people) == 0 || len(about) == 0 {
		return
	}
	who, one := people[c.IntN(len(people))], about[c.IntN(len(about))]
	if len(c.roles) == 0 || c.IntN(3) == 0 {
		c.owns(who, one)
		return
	}
	role := c.roles[c.IntN(len(c.roles))]
	var of []key
	if one.of == role.Of {
		of = append(of, one.key)
	}
	for _, field := range one.of.Fields {
		if to, points := one.fields[field.Name].(key); points && to.of == role.Of {
			of = append(of, to)
		}
	}
	if len(of) > 0 {
		c.plays(role, of[c.IntN(len(of))], who)
	}
}

// owns puts somebody into a field of the row that holds a user.
func (c *making) owns(who key, one row) {
	var names []string
	for _, field := range one.of.Fields {
		if to := points(sure(field.Kind)); to != nil && to == who.of {
			names = append(names, field.Name)
		}
	}
	if len(names) > 0 {
		c.sets(c.store.rows[one.key], names[c.IntN(len(names))], who)
	}
}

// plays adds the rows that give somebody a role.
func (c *making) plays(role *program.Role, of, who key) {
	if role.Take == "holder" {
		return
	}
	set := c.matches(role.Where, role.From, row{}, of)
	set[role.Take] = who
	found, there := c.adds(role.From, set)
	if !there {
		return
	}
	for _, match := range role.Where {
		if match.Other != "" {
			c.sets(c.store.rows[found.key], match.Name, found.field(match.Other))
		}
	}
	for _, also := range role.Also {
		if !also.Not {
			c.adds(also.Table, c.matches(also.Where, also.Table, found, of))
		}
	}
}

// matches gives the fields that a role asks for. What it compares with the row it has found is left out as long as there is none.
func (c *making) matches(where []program.Match, table *program.Table, found row, of key) map[string]any {
	set := map[string]any{}
	for _, match := range where {
		switch {
		case table.Field(match.Name) == nil:
		case match.Given:
			set[match.Name] = of
		case match.Other == "":
			set[match.Name] = asker{}.set(match.Is)
		case found.fields != nil:
			set[match.Name] = found.field(match.Other)
		}
	}
	return set
}

// value makes one up that fits this type.
func (c *making) value(kind program.Type) any {
	c.run.spend(5)
	if c.IntN(3) == 0 {
		if is := c.again(kind); is != nil {
			return is
		}
	}
	made := c.new(kind)
	switch made.(type) {
	case int64, string, moment:
		if len(c.used) < remembered {
			c.used = append(c.used, made)
		} else {
			c.used[c.IntN(remembered)] = made
		}
	}
	return made
}

// remembered is how many values of a case can be used in it again.
const remembered = 200

// again gives a value that stands somewhere already, if one fits.
func (c *making) again(kind program.Type) any {
	var all []any
	for _, one := range c.used {
		switch is := one.(type) {
		case int64:
			if number, ours := kind.(program.Number); ours && within(number, is) {
				all = append(all, one)
			}
		case string:
			if text, ours := kind.(program.Text); ours && within(program.Number{Low: text.Low, High: text.High}, int64(utf8.RuneCountInString(is))) {
				all = append(all, one)
			}
		case moment:
			if _, ours := kind.(program.Time); ours {
				all = append(all, one)
			}
		}
	}
	if len(all) == 0 {
		return nil
	}
	return all[c.IntN(len(all))]
}

func within(kind program.Number, is int64) bool {
	return is >= kind.Low && is <= kind.High && (is != 0 || !kind.NotZero)
}

func (c *making) new(kind program.Type) any {
	switch kind := kind.(type) {
	case program.Row:
		return c.store.rows[c.picked(kind.Of).(key)]
	case program.Points:
		// Somebody without a row in User never gets to ask, so an id of theirs is none to look at.
		if kind.To.Name == "User" || c.IntN(8) > 0 && len(c.store.all(kind.To)) > 0 {
			return c.picked(kind.To)
		}
		if one, there := c.fresh(kind.To, nil); there {
			c.gone[one.key] = one
			return one.key
		}
		return c.picked(kind.To)
	case program.Optional:
		if c.IntN(3) == 0 {
			return nothing{}
		}
		return c.value(kind.Of)
	case program.Number:
		return c.number(kind)
	case program.Text:
		return c.text(kind)
	case program.Boolean:
		return c.IntN(2) == 0
	case program.Time:
		return c.now + []moment{0, 1, -1, 86_400_000, -86_400_000}[c.IntN(5)]
	case program.Choice:
		return choice{kind.Of, kind.Of.Values[c.IntN(len(kind.Of.Values))]}
	case program.Secret:
		return c.secret(kind)
	case program.List:
		long := c.long(kind)
		c.run.takes(long, 100)
		made := make([]any, long)
		for i := range made {
			made[i] = c.value(kind.Of)
		}
		return c.run.listed(made)
	case program.Set:
		made := record{names: kind.Names, fields: map[string]any{}}
		for i, name := range kind.Names {
			made.fields[name] = c.value(kind.Kinds[i])
		}
		return made
	}
	return nothing{}
}

// longestList is how many items a list has at most in a case, unless it can't have fewer.
const longestList = 100

// long says how many items a list gets: mostly few, and now and then as many as the program names, or as there can be.
func (c *making) long(kind program.List) int64 {
	if most := min(kind.High, max(kind.Low, longestList)); c.IntN(3) == 0 {
		all := []int64{most, kind.Low + c.Int64N(most-kind.Low+1)}
		for _, one := range c.numbers {
			all = append(all, one-1, one, one+1)
		}
		all = slices.DeleteFunc(all, func(one int64) bool { return one < kind.Low || one > most })
		return all[c.IntN(len(all))]
	}
	return kind.Low + c.Int64N(min(kind.High-kind.Low, 3)+1)
}

// secret draws one for a new row, and as a given it is mostly one that is there.
func (c *making) secret(kind program.Secret) any {
	if !c.under[kind.Of] {
		name := kind.Of.Secret()
		if all := c.store.all(kind.Of); len(all) > 0 && c.IntN(8) > 0 {
			return all[c.IntN(len(all))].fields[name]
		}
		if one, there := c.fresh(kind.Of, nil); there {
			c.gone[one.key] = one
			return one.fields[name]
		}
	}
	c.store.drawn++
	return c.store.drawn
}

// number gives one at the ends, beside one that the program names, or anywhere.
func (c *making) number(kind program.Number) any {
	var all []int64
	switch c.IntN(4) {
	case 0:
		all = []int64{kind.Low, kind.High}
	case 1:
		all = []int64{kind.Low + 1, kind.High - 1, 0, 1, 2, 3}
	case 2:
		for _, one := range c.numbers {
			all = append(all, one-1, one, one+1)
		}
	}
	all = slices.DeleteFunc(all, func(one int64) bool { return !within(kind, one) })
	if len(all) > 0 {
		return all[c.IntN(len(all))]
	}
	for range 10 {
		if one := kind.Low + c.Int64N(kind.High-kind.Low+1); within(kind, one) {
			return one
		}
	}
	return kind.High
}

// widest is how long a text gets in a case, unless the program names a longer one.
const widest = 100

// text gives one that the program names, or one of a length that it names, or a short one.
func (c *making) text(kind program.Text) any {
	fits := func(long int64) bool { return long >= kind.Low && long <= kind.High }
	switch c.IntN(3) {
	case 0:
		all := slices.DeleteFunc(slices.Clone(c.texts), func(one string) bool { return !fits(int64(utf8.RuneCountInString(one))) })
		if len(all) > 0 {
			return all[c.IntN(len(all))]
		}
	case 1:
		lengths := []int64{kind.Low, min(kind.High, max(kind.Low, widest))}
		for _, one := range c.numbers {
			lengths = append(lengths, one-1, one, one+1)
		}
		lengths = slices.DeleteFunc(lengths, func(long int64) bool { return !fits(long) || long > max(kind.Low, 10*widest) })
		return c.letters(lengths[c.IntN(len(lengths))])
	}
	return c.letters(min(kind.High, kind.Low+c.Int64N(4)))
}

func (c *making) letters(long int64) string {
	c.run.takes(long, 1)
	c.run.spend(int(long) / 10)
	return strings.Repeat(string(rune('a'+c.IntN(5))), int(long))
}
