package program

// Function works something out from what it is given, and does nothing else.
type Function struct {
	Name  string
	Takes []Parameter
	Steps []Step
	Gives Type
	// First and Last are the slots between which all of its names lie, so that each call can have its own.
	First, Last Slot
	Uses        Uses
	// Size is about how many bytes it takes.
	Size int
}

// Uses are the tables and functions that something was checked against.
type Uses map[any]bool

type (
	Call struct {
		Function *Function
		Given    []Value
	}
	// Length counts the letters of a text.
	Length struct{ Of Value }
	// Start gives the first letters of a text, or all when there are fewer.
	Start struct{ Of, Count Value }
)

func (Call) isValue()   {}
func (Length) isValue() {}
func (Start) isValue()  {}
