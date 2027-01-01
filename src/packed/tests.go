package packed

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
)

// testsVersion is the number a file of tests begins with.
const testsVersion = 1

// What stands for a value in a test. proofs/Roleplay/Tests.lean has the same numbers.
const (
	valueNothing = iota
	valueText
	valueAsker
	valueField
	valueGiven
)

const (
	holdsEqual = iota
	holdsNot
	holdsBoth
	holdsEither
)

const (
	expectGives = iota
	expectNotFound
	expectRefused
	expectWorked
	expectNotWorked
	expectStored
)

// Tests gives the numbers of all tests about every case, behind those of the program they belong to. One that can't be written down yet stands there with the reason.
func Tests(of []uint32, procedures []*program.Procedure, tests []program.Test) []uint32 {
	var every []program.Test
	for _, test := range tests {
		if test.Given != nil {
			every = append(every, test)
		}
	}
	return slices.Concat([]uint32{testsVersion}, each(of), many(every, func(test program.Test) []uint32 { return trial(procedures, test) }))
}

func trial(procedures []*program.Procedure, test program.Test) (numbers []uint32) {
	defer func() {
		if found := recover(); found != nil {
			says, ours := found.(unknown)
			if !ours {
				panic(found)
			}
			numbers = slices.Concat([]uint32{1}, word(test.Title), word(string(says)))
		}
	}()
	made := &every{given: test.Given, answer: nowhere, row: nowhere, asker: nowhere}
	made.steps(test.Steps, nil)
	if made.asks == nil {
		stop("nobody asks for anything in it")
	}
	asked := number(slices.Index(procedures, made.asks))
	return slices.Concat([]uint32{0}, word(test.Title), []uint32{asked}, many(made.inputs, func(one []uint32) []uint32 { return one }),
		many(made.expects, func(one []uint32) []uint32 { return one }))
}

// every is a test about every case, as far as it is written.
type every struct {
	given []program.Parameter
	asks  *program.Procedure
	table *program.Table
	// answer, row and asker are the names of the answer, of the row that is asked for and of who asks.
	answer, row, asker program.Slot
	inputs, expects    [][]uint32
	// line is the one that is being written.
	line int
}

func (e *every) stop(text string) { stop("line %d %s", e.line, text) }

// steps goes through the lines. under are the conditions of all if around them.
func (e *every) steps(steps []program.Step, under [][]uint32) {
	for _, step := range steps {
		switch step := step.(type) {
		case program.Const:
			e.line = step.At.From
			ask, ours := step.Is.(program.Ask)
			if !ours {
				e.stop("has a name for something other than an answer, and the proofs don't know that yet")
			}
			e.ask(step.Slot, ask, under)
		case program.If:
			e.line = step.Line
			e.steps(step.Steps, append(under[:len(under):len(under)], e.holds(step.Holds)))
		case program.Expect:
			e.line = step.Line
			if e.asks == nil {
				e.stop("expects something before anybody asks, and the proofs don't know that yet")
			}
			e.expect(step.Holds, under)
		default:
			stop("it has a line that the proofs don't know yet")
		}
	}
}

func (e *every) ask(slot program.Slot, ask program.Ask, under [][]uint32) {
	if e.asks != nil {
		e.stop("asks a second time, and the proofs know only one request yet")
	}
	if len(under) > 0 || ask.After != nil {
		e.stop("asks in a way that the proofs don't know yet")
	}
	id := e.starts(ask.Procedure)
	row, ours := ask.Given[id].(program.FieldOf)
	if e.row = e.names(row.Of); !ours || row.Name != "id" || e.row == nowhere {
		e.stop("asks for a row that no given names, and the proofs don't know that yet")
	}
	who := ask.Who
	if of, ours := who.(program.FieldOf); ours && of.Name == "id" {
		who = of.Of
	}
	if e.asker = e.names(who); e.asker == nowhere {
		e.stop("is asked by somebody whom no given names, and the proofs don't know that yet")
	}
	if e.asker == e.row {
		e.stop("lets somebody ask for their own row, and the proofs don't know that yet")
	}
	e.asks, e.answer = ask.Procedure, slot
	for _, value := range ask.Given {
		e.inputs = append(e.inputs, e.value(value))
	}
}

// starts gives the place of the input that says which row a procedure reads, and notes its table.
func (e *every) starts(of *program.Procedure) uint32 {
	p := &procedure{Procedure: of}
	find, _ := p.reads()
	e.table = find.Table
	return p.named(find.Where)
}

// names gives the slot of a row that given names, or nowhere.
func (e *every) names(value program.Value) program.Slot {
	name, ours := value.(program.Named)
	if !ours || !slices.ContainsFunc(e.given, func(one program.Parameter) bool {
		_, row := one.Kind.(program.Row)
		return row && one.Slot == name.Slot
	}) {
		return nowhere
	}
	return name.Slot
}

func (e *every) value(value program.Value) []uint32 {
	switch value := value.(type) {
	case program.FixedNothing:
		return []uint32{valueNothing}
	case program.FixedText:
		return append([]uint32{valueText}, word(value.Is)...)
	case program.FieldOf:
		return e.fieldOf(value)
	case program.Named:
		place := 0
		for _, one := range e.given {
			if _, row := one.Kind.(program.Row); row {
				continue
			}
			if one.Slot == value.Slot {
				return []uint32{valueGiven, number(place)}
			}
			place++
		}
	}
	e.stop("has a value that the proofs don't know yet")
	return nil
}

func (e *every) fieldOf(value program.FieldOf) []uint32 {
	of := e.names(value.Of)
	switch {
	case of == nowhere:
		e.stop("looks at a field of something that no given names, and the proofs don't know that yet")
	case of == e.asker && value.Name != "id":
		e.stop("looks at a field of who asks other than the id, and the proofs don't know that yet")
	case of == e.asker:
		return []uint32{valueAsker}
	case of != e.row:
		e.stop("looks at a row that isn't the one asked for, and the proofs don't know that yet")
	case value.Name != "id" && e.table.Field(value.Name) == nil:
		e.stop("looks at " + value.Name + ", and the proofs don't know that yet")
	}
	return append([]uint32{valueField}, word(value.Name)...)
}

func (e *every) holds(value program.Value) []uint32 {
	if e.asks == nil {
		e.stop("has an if before anybody asks, and the proofs don't know that yet")
	}
	switch value := value.(type) {
	case program.Both:
		return slices.Concat([]uint32{holdsBoth}, e.holds(value.Left), e.holds(value.Right))
	case program.Either:
		return slices.Concat([]uint32{holdsEither}, e.holds(value.Left), e.holds(value.Right))
	case program.Not:
		return append([]uint32{holdsNot}, e.holds(value.Of)...)
	case program.Compare:
		if value.Sign == "==" || value.Sign == "!=" {
			equal := slices.Concat([]uint32{holdsEqual}, e.value(value.Left), e.value(value.Right))
			if value.Sign == "!=" {
				return append([]uint32{holdsNot}, equal...)
			}
			return equal
		}
	}
	e.stop("has a condition that the proofs don't know yet")
	return nil
}

// expect writes one behind its conditions, and two that are joined by && as two.
func (e *every) expect(value program.Value, under [][]uint32) {
	if both, ours := value.(program.Both); ours {
		e.expect(both.Left, under)
		e.expect(both.Right, under)
		return
	}
	compares, ours := value.(program.Compare)
	if !ours {
		e.stop("has an expect that the proofs don't know yet")
	}
	says := e.about(compares.Sign, compares.Left, compares.Right)
	if says == nil {
		says = e.about(compares.Sign, compares.Right, compares.Left)
	}
	if says == nil {
		e.stop("has an expect that the proofs don't know yet")
	}
	e.expects = append(e.expects, append(many(under, func(one []uint32) []uint32 { return one }), says...))
}

// about writes what one side, the answer or the stored row, is held against, or gives nil.
func (e *every) about(sign string, left, right program.Value) []uint32 {
	if name, ours := left.(program.Named); ours && name.Slot == e.answer {
		return e.answers(sign, right)
	}
	find, ours := left.(program.Find)
	if !ours || sign != "==" || find.How != "read" || find.Table != e.table || len(find.Pick) > 0 || len(find.Where) != 1 || find.Where[0].Name != "id" {
		return nil
	}
	if row, ours := find.Where[0].Is.(program.FieldOf); !ours || row.Name != "id" || e.names(row.Of) != e.row {
		return nil
	}
	var sets []program.Pair
	if with, ours := right.(program.With); ours {
		right, sets = with.Of, with.Fields
	}
	if e.names(right) != e.row {
		return nil
	}
	return append([]uint32{expectStored}, e.pairs(sets)...)
}

func (e *every) answers(sign string, want program.Value) []uint32 {
	switch want := want.(type) {
	case program.Fields:
		if sign == "==" {
			return append([]uint32{expectGives}, e.pairs(want.Pairs)...)
		}
	case program.FixedOutcome:
		if want.Says != "" {
			// What a procedure is refused with isn't in the statement, so it would say less than the test.
			e.stop("names the text of a Refused, and the proofs don't know that yet")
		}
		switch sign + want.Is {
		case "==NotFound":
			return []uint32{expectNotFound}
		case "==Refused":
			return []uint32{expectRefused}
		case "==Worked":
			return []uint32{expectWorked}
		case "!=Worked":
			return []uint32{expectNotWorked}
		}
	}
	return nil
}

func (e *every) pairs(all []program.Pair) []uint32 {
	return many(all, func(one program.Pair) []uint32 { return append(word(one.Name), e.value(one.Is)...) })
}
