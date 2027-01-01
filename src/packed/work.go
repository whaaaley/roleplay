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
	code  []uint32
	// calls are the places in code where the place of a function has to go.
	calls map[int]*program.Function
	// backs are the places where the number of names has to go, which is known only at the end.
	backs []int
	gives program.Type
}

// worked writes the steps of something that takes these and does those.
func (f *file) worked(name string, takes []program.Parameter, steps []program.Step) *work {
	w := &work{file: f, name: name, places: map[program.Slot]uint32{}, kinds: map[program.Slot]program.Type{}, calls: map[int]*program.Function{}}
	for _, one := range takes {
		w.place(one.Slot, one.Kind)
	}
	w.steps(steps)
	for _, at := range w.backs {
		w.code[at] = w.names
	}
	w.code = append([]uint32{number(len(takes)), w.names}, w.code...)
	// The two numbers in front move all calls.
	moved := map[int]*program.Function{}
	for at, function := range w.calls {
		moved[at+2] = function
	}
	w.calls = moved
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

func (w *work) steps(steps []program.Step) {
	for _, step := range steps {
		switch step := step.(type) {
		case program.Const:
			kind := w.value(step.Is)
			w.put(workSet, w.place(step.Slot, kind))
		case program.If:
			w.value(step.Holds)
			past := w.jump(workUnless)
			w.steps(step.Steps)
			w.here(past)
		case program.Return:
			w.gives = w.value(step.Is)
			w.put(workBack, 0)
			w.backs = append(w.backs, len(w.code)-1)
		default:
			w.stop("the engine knows only const, if and return there yet")
		}
	}
}
