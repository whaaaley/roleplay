// Package program says how a checked program looks: each name, type and limit is known, and nothing says how it will be run.
package program

// Most is the largest number, and -Most the smallest. JavaScript holds each whole number exactly up to there.
const Most = 9007199254740991

// Longest is how many characters a text can have at most.
const Longest = 1000000

// Type is what is known about a value before the program runs.
type Type interface{ isType() }

type (
	// Number is a whole number from Low to High.
	Number struct {
		Low, High int64
		// NotZero says that it isn't zero, though that lies between the two.
		NotZero bool
	}
	// Text has from Low to High characters.
	Text struct{ Low, High int64 }
	// Span is a list of numbers one after the other, such as 1 to 10. It exists only in the REPL.
	Span struct {
		Of        Number
		Low, High int64
	}
)

// Zero says whether it can be zero.
func (n Number) Zero() bool { return n.Low <= 0 && n.High >= 0 && !n.NotZero }

func (Number) isType() {}
func (Text) isType()   {}
func (Span) isType()   {}

// Value is something that gets worked out.
type Value interface{ isValue() }

// Slot is one name of the program. Two names never share one, also when they are written alike.
type Slot int

type (
	FixedNumber struct{ Is int64 }
	FixedText   struct{ Is string }
	Named       struct{ Slot Slot }
	// Math works out two numbers. Sign is + - * / or %.
	Math struct {
		Sign        byte
		Left, Right Value
	}
	// Join puts one text behind the other.
	Join struct{ Left, Right Value }
	// AsText writes a number in digits.
	AsText struct{ Of Value }
	// Range goes from one number to another, both with it.
	Range struct{ From, To Value }
)

func (FixedNumber) isValue() {}
func (FixedText) isValue()   {}
func (Named) isValue()       {}
func (Math) isValue()        {}
func (Join) isValue()        {}
func (AsText) isValue()      {}
func (Range) isValue()       {}

// Lines says on which lines of its file something stands. When brackets go on, there are several.
type Lines struct{ From, To int }

// Step is something the program does.
type Step interface{ isStep() }

type (
	Const struct {
		Slot Slot
		Is   Value
		// Name is how it is written, and At where.
		Name string
		At   Lines
	}
	// For does its steps once for each number of the range.
	For struct {
		Slot  Slot
		In    Value
		Steps []Step
		Line  int
	}
	// Print shows a value. It exists only in the REPL.
	Print struct{ Of Value }
)

func (Const) isStep() {}
func (For) isStep()   {}
func (Print) isStep() {}
