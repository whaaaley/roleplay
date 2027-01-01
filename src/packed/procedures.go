package packed

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
)

// procedure writes one: first its lines, as Lean reads them, and then the code for the engine.
type procedure struct {
	// sets counts the fields that all its with set.
	sets int
	*program.Procedure
	of *table
	// rows are the names that hold the row: first as it was read, and then one for each with.
	rows  []row
	saved bool
	// lines and code are written as it goes.
	lines, code []uint32
}

// row is a name with what was set in it, the newest first.
type row struct {
	slot program.Slot
	sets [][2]uint32
}

// What a line begins with.
const (
	lineIf = iota
	lineWith
	lineSave
	lineReturn
)

// What the engine finds in its code.
const (
	codeNotFound = iota
	codeIf
	codeSave
	codeAnswer
)

func (f *file) procedure(from *program.Procedure) []uint32 {
	p := &procedure{Procedure: from}
	short(from.Name, from.Name)
	for _, takes := range from.Takes {
		short(takes.Name, from.Name+": "+takes.Name)
	}
	if from.AtMost != 0 {
		p.stop("the engine doesn't know atMost yet")
	}
	find, slot := p.reads()
	table := f.table(find.Table)
	p.of, p.rows = f.read[table], []row{{slot: slot}}
	id := p.named(find.Where)
	if len(find.Pick) > widest {
		p.stop("it picks %d fields, and the engine takes %d at most", len(find.Pick), widest)
	}
	picks := make([]uint32, len(find.Pick))
	for i, picked := range find.Pick {
		picks[i] = p.field(picked)
	}
	p.code = many(picks, func(field uint32) []uint32 { return []uint32{p.of.read[field]} })
	for _, step := range from.Steps[1:] {
		p.step(step)
	}
	return slices.Concat(
		word(from.Name), word(from.Fails),
		many(from.Takes, func(takes program.Parameter) []uint32 {
			return slices.Concat(word(takes.Name), f.kind(from.Name+": "+takes.Name, takes.Kind))
		}),
		[]uint32{number(table), id, p.only(id)}, each(picks), p.lines, p.code,
	)
}

func (p *procedure) stop(text string, with ...any) {
	stop("%s: "+text, append([]any{p.Name}, with...)...)
}

// reads gives the read that a procedure has to begin with, and the name for its row.
func (p *procedure) reads() (program.Find, program.Slot) {
	if len(p.Steps) > 0 {
		if first, ours := p.Steps[0].(program.Const); ours {
			if find, ours := first.Is.(program.Find); ours && find.How == "read" {
				return find, first.Slot
			}
		}
	}
	p.stop("the engine knows only a procedure that begins with a read yet")
	return program.Find{}, 0
}

// named gives the place of the input that says which row.
func (p *procedure) named(where []program.Pair) uint32 {
	if len(where) != 1 || where[0].Name != "id" {
		p.stop("the engine finds a row only by its id yet")
	}
	return p.input("id", where[0].Is)
}

func (p *procedure) input(field string, value program.Value) uint32 {
	if name, ours := value.(program.Named); ours {
		if at := slices.IndexFunc(p.Takes, func(takes program.Parameter) bool { return takes.Slot == name.Slot }); at >= 0 {
			return number(at)
		}
	}
	p.stop("the engine can set a field only to an input yet, and %s gets something else", field)
	return 0
}

// only gives 0 when it changes nothing, and else one more than the place of the input that names the row. Only the row that was read can be saved, so both are named by the same input.
func (p *procedure) only(id uint32) uint32 {
	if len(p.Only) == 0 {
		return 0
	}
	if len(p.Only) != 1 || p.Only[0].Verb != program.Edit || p.Only[0].Table != p.of.is {
		p.stop("the engine knows only edits of the row that was read yet")
	}
	named := p.named(p.Only[0].Where)
	if named != id {
		p.stop("only: names a row by %s, and the one that was read is found by %s", p.Takes[named].Name, p.Takes[id].Name)
	}
	return named + 1
}

func (p *procedure) field(picked program.Picked) uint32 {
	if len(picked.Open) > 0 {
		p.stop("the engine doesn't open a row behind another one yet")
	}
	if picked.Name == "madeAt" {
		p.stop("the engine doesn't know madeAt yet")
	}
	return number(p.of.field(picked.Name))
}

func (p *procedure) step(step program.Step) {
	if _, ends := step.(program.Return); p.saved && !ends {
		p.stop("the engine knows only a return behind a save yet")
	}
	switch step := step.(type) {
	case program.If:
		p.looks(step)
		p.lines = append(p.lines, lineIf)
		p.code = append(p.code, codeIf)
	case program.Const:
		made, ours := step.Is.(program.With)
		if _, again := step.Is.(program.Find); again {
			p.stop("the engine knows only one read yet")
		}
		if !ours {
			p.stop("the engine doesn't know what %s gets yet", step.Name)
		}
		p.with(step.Slot, made)
	case program.Save:
		p.save(step)
	case program.Return:
		if !p.saved {
			p.lines = append(p.lines, lineReturn)
		}
		p.answer(step.Is)
	default:
		p.stop("the engine knows only read, if, with, save and return yet")
	}
}

// looks wants if (found == Nothing) return NotFound.
func (p *procedure) looks(step program.If) {
	compares, ours := step.Holds.(program.Compare)
	if ours && compares.Sign == "==" && len(step.Steps) == 1 {
		name, first := compares.Left.(program.Named)
		_, second := compares.Right.(program.FixedNothing)
		back, third := step.Steps[0].(program.Return)
		if first && second && third && name.Slot == p.rows[0].slot && back.Is == (program.FixedOutcome{Is: "NotFound"}) {
			return
		}
	}
	p.stop("line %d has an if that the engine doesn't know yet. It knows if (found == Nothing) return NotFound", step.Line)
}

// with makes the next row. A save that has its own with is written the same way, and nothing can name that row.
func (p *procedure) with(slot program.Slot, made program.With) {
	from := p.row(made.Of)
	if p.sets += len(made.Fields); p.sets > widest {
		p.stop("it sets more than %d fields, and the engine takes no more", widest)
	}
	sets := make([][2]uint32, len(made.Fields))
	for i, pair := range made.Fields {
		field := p.field(program.Picked{Name: pair.Name})
		if origin(p.rows[from].sets, field) != 0 {
			p.stop("%s is set twice on the way to one row, and the engine doesn't know that yet", pair.Name)
		}
		if p.of.fields[field].row {
			p.stop("%s points to a row, and the engine can set only texts yet", pair.Name)
		}
		sets[i] = [2]uint32{field, p.input(pair.Name, pair.Is)}
	}
	p.lines = append(append(p.lines, lineWith, number(from)), pairs(sets)...)
	p.rows = append(p.rows, row{slot: slot, sets: slices.Concat(sets, p.rows[from].sets)})
}

func pairs(all [][2]uint32) []uint32 {
	return many(all, func(one [2]uint32) []uint32 { return one[:] })
}

func (p *procedure) row(value program.Value) int {
	name, ours := value.(program.Named)
	at := slices.IndexFunc(p.rows, func(one row) bool { return one.slot == name.Slot })
	if !ours || at < 0 {
		p.stop("the engine knows only the row that was read, and what with makes of it")
	}
	return at
}

// nowhere is the name of a row that has none.
const nowhere program.Slot = -1

func (p *procedure) save(step program.Save) {
	if step.Once || step.Verb != program.Edit {
		p.stop("the engine saves only a row that was read yet")
	}
	at := 0
	if made, ours := step.Row.(program.With); ours {
		p.with(nowhere, made)
		at = len(p.rows) - 1
	} else {
		at = p.row(step.Row)
	}
	p.saved = true
	p.lines = append(p.lines, lineSave, number(at))
	p.code = append(append(p.code, codeSave), many(p.rows[at].sets, func(set [2]uint32) []uint32 {
		return []uint32{p.of.edit[set[0]], set[0], set[1]}
	})...)
}

// answer writes what stands behind a return. A return after a save belongs to the save, so it has no line of its own.
func (p *procedure) answer(value program.Value) {
	switch value := value.(type) {
	case program.FixedOutcome:
		if value.Is != "NotFound" {
			p.stop("the engine doesn't know %s yet", value.Is)
		}
		p.lines = append(p.lines, 0)
		p.code = append(p.code, codeNotFound)
	case program.Pick:
		at := p.row(value.Of)
		fields, origins := make([]uint32, len(value.Fields)), make([][2]uint32, len(value.Fields))
		for i, picked := range value.Fields {
			fields[i] = p.field(picked)
			origins[i] = [2]uint32{fields[i], origin(p.rows[at].sets, fields[i])}
		}
		p.lines = append(append(p.lines, 1, number(at)), each(fields)...)
		p.code = append(append(p.code, codeAnswer), pairs(origins)...)
	default:
		p.stop("the engine answers only with NotFound or with fields of the row yet")
	}
}

// origin says where a field comes from: 0 is the database, and from 1 on it is an input.
func origin(sets [][2]uint32, field uint32) uint32 {
	for _, set := range sets {
		if set[0] == field {
			return set[1] + 1
		}
	}
	return 0
}
