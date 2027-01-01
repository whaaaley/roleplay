package needed

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
)

type (
	// either is known to be true in at least one of its ways, and a way is a list of facts that are all true. A fact is a text such as "me is found.owner".
	either [][]string

	// row is what is known of one. What isn't in fields is as in base.
	row struct {
		base   string
		fields map[string]string
		// held says that its secret came with the request.
		held bool
	}
)

// most is how many ways are looked at. With more, nothing is taken for impossible.
const most = 1000

// of names the value of a field. Two values with one name are the same.
func (w *walk) of(name, field string) string {
	one := w.rows[name]
	if one != nil {
		if is, there := one.fields[field]; there {
			return is
		}
		if one.base != "" {
			return w.of(one.base, field)
		}
	}
	if field == "id" {
		return name
	}
	return name + "." + field
}

// fact says what has to be true for somebody to be this, or nothing when it always is.
func (w *walk) fact(who program.Who, name string) string {
	switch {
	case who.Caller != nil:
		// Each of these people has passed the checks of signedIn before anything else is asked.
		if len(who.Caller.Checks) == 0 || w.procedure.NeedsUser && w.procedure.SignedIn != nil && !slices.ContainsFunc(who.Caller.Checks, func(check string) bool { return !slices.Contains(w.procedure.SignedIn.Checks, check) }) {
			return ""
		}
		return "passes " + who.Caller.Name
	case who.Holder:
		id := w.of(name, "id")
		if one := w.rows[id]; one != nil && one.held {
			return ""
		}
		return "holds " + id
	case who.Role != nil:
		return who.Role.Name + " of " + w.of(name, who.Of)
	}
	for _, field := range who.Path {
		name = w.of(name, field)
	}
	if name == "me" {
		return ""
	}
	return "me is " + name
}

// ways says what has to be true for somebody to be all of these. It gives nothing when nobody can be that here.
func (w *walk) ways(table *program.Table, all []program.Who, name string) either {
	way := []string{}
	for _, who := range all {
		if w.never(table, who) {
			return nil
		}
		if fact := w.fact(who, name); fact != "" {
			way = append(way, fact)
		}
	}
	return either{way}
}

// never says whether this is somebody who sends a secret, and the procedure takes none for this table.
func (w *walk) never(table *program.Table, who program.Who) bool {
	of := who.Holder
	if who.Role != nil && who.Role.Take == "holder" {
		of, table = true, who.Role.From
	}
	return of && !slices.ContainsFunc(w.procedure.Takes, func(one program.Parameter) bool {
		secret, ours := one.Kind.(program.Secret)
		return ours && secret.Of == table
	})
}

// allows says in which ways one of these lines lets somebody in on this row.
func (w *walk) allows(table *program.Table, lines []*program.Right, name string) either {
	var made either
	for _, line := range lines {
		for _, all := range line.Who {
			made = append(made, w.ways(table, all, name)...)
		}
	}
	return made
}

// follows says whether one of the ways is open whenever all that is known is true.
func follows(known []either, ways either) bool {
	count := 1
	for _, one := range known {
		if count *= len(one); count > most {
			return false
		}
	}
	var each func(left []either, facts []string) bool
	each = func(left []either, facts []string) bool {
		if len(left) == 0 {
			return slices.ContainsFunc(ways, func(way []string) bool {
				return !slices.ContainsFunc(way, func(fact string) bool { return !slices.Contains(facts, fact) })
			})
		}
		return !slices.ContainsFunc(left[0], func(way []string) bool { return !each(left[1:], append(slices.Clone(facts), way...)) })
	}
	return each(known, nil)
}

// stays says whether everybody whom a line lets in on the row before is let in by it on the row after.
func (w *walk) stays(table *program.Table, known []either, lines []*program.Right, before, after string) bool {
	return !slices.ContainsFunc(lines, func(line *program.Right) bool {
		return slices.ContainsFunc(line.Who, func(all []program.Who) bool {
			return !follows(append(slices.Clone(known), w.ways(table, all, before)), w.allows(table, []*program.Right{line}, after))
		})
	})
}
