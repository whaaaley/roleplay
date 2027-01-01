package runner

import (
	"slices"

	"github.com/whaaaley/roleplay/src/needed"
	"github.com/whaaaley/roleplay/src/program"
)

// Notes lets the runner write down which rights were asked for, and what came out.
func (r *Runner) Notes(seen *needed.Seen) *Runner {
	r.seen = seen
	return r
}

// notes does the looking for this list alone. It costs the program nothing, since it is no work of its own.
func (r *Runner) notes(look func()) {
	if r.seen == nil || r.asked == nil {
		return
	}
	left := r.left
	defer func() { r.left = left }()
	r.left = 100 * enough
	look()
}

// noted notes who has a right to this on a row, and whether nobody does. With works, a line counts for its people only when it lets the write through.
func (r *Runner) noted(s *store, question needed.Question, one row, works func(*program.Right) bool) bool {
	question.Procedure = r.asked
	yes := false
	for _, right := range about(one.of, question.Verb, question.Field) {
		for at, all := range right.Who {
			if s.each(all, one, r.by) {
				yes = true
				if works == nil || works(right) {
					r.seen.Yes[needed.Name{Right: right, At: at}] = true
				}
			}
		}
	}
	if !yes {
		r.seen.No[question] = true
	}
	return yes
}

// about gives the rights that are about this field.
func about(table *program.Table, verb program.Verb, field string) []*program.Right {
	var made []*program.Right
	for at := range table.Rights {
		if needed.Covers(&table.Rights[at], verb, field) {
			made = append(made, &table.Rights[at])
		}
	}
	return made
}

// reading notes what a read asks about a row that fits its where.
func (r *Runner) reading(at program.Spot, along string, one row, fields []string, where []condition) {
	r.notes(func() {
		if !r.meets(one, where) {
			return
		}
		for _, field := range append([]string{""}, fields...) {
			r.noted(r.store, needed.Question{At: at, Along: along, Verb: program.Read, Table: one.of, Field: needed.Plain(field)}, one, nil)
		}
	})
}

// writing notes what a write asks.
func (r *Runner) writing(s *store, one write) {
	r.notes(func() {
		question := needed.Question{At: one.at, Verb: one.verb, Table: one.row.of}
		if one.verb != program.Edit {
			r.noted(s, question, one.row, func(right *program.Right) bool { return setsTo(*right, one.row, "", r.by) })
		}
		if one.verb == program.Remove {
			return
		}
		if one.verb == program.Add {
			r.adding(s, one.row)
		}
		for _, field := range one.row.named {
			if one.verb == program.Edit {
				question.Field = field
				r.editing(s, question, one.row)
			}
		}
		for _, field := range one.row.of.Fields {
			if to, asks := one.row.attaches(field.Name); asks {
				if target, there := s.rows[to]; there {
					r.noted(s, needed.Question{At: one.at, Along: field.Name, Verb: program.Attach, Table: to.of}, target, nil)
				}
			}
		}
	})
}

func (r *Runner) editing(s *store, question needed.Question, one row) {
	may := s.mayEdit(one, question.Field, r.by)
	before, both := r.noted(s, question, *one.before, func(right *program.Right) bool {
		return setsTo(*right, one, question.Field, r.by) && s.lets(*right, one, r.by)
	}), false
	for _, right := range about(one.of, program.Edit, question.Field) {
		if !s.lets(*right, *one.before, r.by) || !s.lets(*right, one, r.by) {
			continue
		}
		both = true
		for at, to := range right.To {
			if to.Name == question.Field {
				r.sets(right, at, one.field(to.Name) == r.by.set(to.Is), may)
			}
		}
	}
	if before && !both {
		question.Procedure, question.After = r.asked, true
		r.seen.No[question] = true
	}
}

// sets notes that somebody set a value behind to, or that they tried another one and weren't allowed to.
func (r *Runner) sets(right *program.Right, at int, fits, may bool) {
	if fits || !may {
		r.seen.Set[needed.Setting{Right: right, At: at, Other: !fits}] = true
	}
}

func (r *Runner) adding(s *store, one row) {
	may := s.mayAdd(one, r.by)
	var open []*program.Right
	for _, right := range about(one.of, program.Add, "") {
		if !s.lets(*right, one, r.by) {
			continue
		}
		open = append(open, right)
		// A new row takes all values of a line or none, so one of them alone shows nothing.
		whole := setsTo(*right, one, "", r.by)
		for at, to := range right.To {
			if fits := one.field(to.Name) == r.by.set(to.Is); !fits || whole {
				r.sets(right, at, fits, may)
			}
		}
	}
	// takes says whether the row has a value of this line that the other one doesn't give.
	takes := func(right, other *program.Right) bool {
		return slices.ContainsFunc(right.To, func(to program.Pair) bool {
			return one.field(to.Name) == r.by.set(to.Is) && slices.ContainsFunc(other.To, func(also program.Pair) bool { return also.Name == to.Name && also.Is != to.Is })
		})
	}
	for i, right := range open {
		for _, other := range open[i+1:] {
			if !may && takes(right, other) && takes(other, right) {
				r.seen.Mixed[needed.Mix{One: right, Other: other}] = true
			}
		}
	}
}
