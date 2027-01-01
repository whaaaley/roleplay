package program

type (
	// Clock sets the time of a test, in milliseconds since 1970.
	Clock struct{ At int64 }

	// Enum is a list of the values something can have.
	Enum struct {
		Name   string
		Values []string
		Size   int
	}
	// Choice is the type of one of these.
	Choice struct{ Of *Enum }
	// Time is a moment.
	Time struct{}
	// Place is where a list goes on.
	Place struct{ Of *Table }

	// FixedChoice is written as TeamRole.reader.
	FixedChoice struct {
		Of *Enum
		Is string
	}
)

func (Clock) isStep()        {}
func (Choice) isType()       {}
func (Time) isType()         {}
func (Place) isType()        {}
func (FixedChoice) isValue() {}

// Caller is a list of checks on who is asking. All have to hold.
type Caller struct {
	Name   string
	Checks []string
	Size   int
}

// visitors are the checks that somebody without an account passes, by their contracts.
var visitors = map[string]bool{"noToken": true, "sameSite": true, "tokenLimit": true}

// Visitor says whether somebody without an account passes this check.
func Visitor(check string) bool { return visitors[check] }

// Open says whether somebody without an account passes all checks.
func (c *Caller) Open() bool {
	for _, check := range c.Checks {
		if !Visitor(check) {
			return false
		}
	}
	return true
}

// Given sets that a check doesn't pass for somebody. It stands in a test.
type Given struct {
	Check string
	Who   Value
}

// Several steps stand on one line.
type Several struct {
	Steps []Step
	At    Lines
}

func (Given) isStep()   {}
func (Several) isStep() {}
