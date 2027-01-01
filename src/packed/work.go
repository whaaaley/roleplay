package packed

import (
	"math"

	"github.com/whaaaley/roleplay/src/program"
)

// What one step of a calculation is. docs/file.md and engine.wat have the same list.
const (
	workFixed = iota
	workName
	workSet
	workJump
	workUnless
	workText
	workCall
	workBack
	workList
	workNot
	workLong
	workItem
	workRest
	workDigits
	workAdd
	workSub
	workMul
	workDiv
	workMod
	workEqual
	workLess
	workFirst
	workSame
	workJoin
)

// nothing is the number that stands for Nothing. No number of the language gets that far.
const nothing = math.MinInt64

// letter and value are how many numbers of 32 bits one item takes in a text and in a list.
const (
	letter = 1
	value  = 2
)

// signs are the steps for + - * / and %.
var signs = map[byte]uint32{'+': workAdd, '-': workSub, '*': workMul, '/': workDiv, '%': workMod}

// work writes the steps of one function, or of a procedure that touches no table.
type work struct {
	file *file
	name string
	// places says where each name stands, and kinds what it holds.
	places map[program.Slot]uint32
	kinds  map[program.Slot]program.Type
	// names is how many places there are, also those that only a loop needs.
	names uint32
	lines []line
	code  []uint32
	// calls are the places in code where the byte has to go at which a function begins, each with its place among the functions.
	calls map[int]uint32
}

// worked writes the steps of something that takes these and does those.
func (f *file) worked(name string, takes []program.Parameter, steps []program.Step) *work {
	w := &work{file: f, name: name, places: map[program.Slot]uint32{}, kinds: map[program.Slot]program.Type{}, calls: map[int]uint32{}}
	for _, one := range takes {
		w.place(one.Slot, one.Kind)
	}
	w.lines = w.read(steps)
	// How many names there are is known only now, and it stands in front.
	w.put(number(len(takes)), w.names)
	for _, line := range w.lines {
		line.steps(w)
	}
	return w
}

func (w *work) stop(text string, with ...any) {
	stop("%s: "+text, append([]any{w.name}, with...)...)
}

func (w *work) put(numbers ...uint32) { w.code = append(w.code, numbers...) }

// room makes a place for a value that no name of the program holds.
func (w *work) room() uint32 {
	w.names++
	return w.names - 1
}

func (w *work) place(slot program.Slot, kind program.Type) uint32 {
	at, there := w.places[slot]
	if !there {
		at = w.room()
		w.places[slot] = at
	}
	w.kinds[slot] = kind
	return at
}

func (w *work) fixed(is int64) {
	w.put(workFixed)
	w.put(wide(is)...)
}

// jump writes a step that goes somewhere else, and gives the place for how far.
func (w *work) jump(how uint32) int {
	w.put(how, 0)
	return len(w.code) - 1
}

// here makes that step go to where the code ends now.
func (w *work) here(jump int) { w.code[jump] = number(4 * (len(w.code) - jump - 1)) }

// back goes to a place before.
func (w *work) back(how uint32, to int) {
	at := w.jump(how)
	w.code[at] = number(4 * (to - at - 1))
}

// read makes the lines of a function out of its steps.
func (w *work) read(steps []program.Step) []line {
	lines := make([]line, len(steps))
	for i, step := range steps {
		switch step := step.(type) {
		case program.Const:
			is, kind := w.value(step.Is)
			lines[i] = sets{w.place(step.Slot, kind), is}
		case program.If:
			holds, _ := w.value(step.Holds)
			lines[i] = ifs{holds, w.read(step.Steps)}
		case program.Return:
			is, _ := w.value(step.Is)
			lines[i] = gives{is}
		default:
			w.stop("the engine knows only const, if and return there yet")
		}
	}
	return lines
}
