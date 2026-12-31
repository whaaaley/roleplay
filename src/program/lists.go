package program

// List is a list of values that is here already. Of is nil for [ ], as long as nothing says what would be in it.
type List struct {
	Of        Type
	Low, High int64
}

func (List) isType() {}

type (
	// Items puts values into a list.
	Items struct{ Is []Value }
	// Chain puts one list behind the other.
	Chain struct{ Left, Right Value }
	// Over works something out for each item. How is sum, each or every.
	Over struct {
		How  string
		Slot Slot
		In   Value
		Is   Value
	}
	First struct{ Of Value }
	Rest  struct{ Of Value }
	// Cut keeps only the first ones.
	Cut struct{ Of, Count Value }
	// Where keeps the items whose fields are like this.
	Where struct {
		Of    Value
		Pairs []Pair
	}
	// In asks whether something is in a list.
	In struct {
		Item, List Value
		// Tests is as in Compare.
		Tests []int
		// Weighs says that the item is a condition about a function.
		Weighs bool
	}
)

func (Items) isValue() {}
func (Chain) isValue() {}
func (Over) isValue()  {}
func (First) isValue() {}
func (Rest) isValue()  {}
func (Cut) isValue()   {}
func (Where) isValue() {}
func (In) isValue()    {}
