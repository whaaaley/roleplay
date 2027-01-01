package program

// Table is one kind of rows, with who may do what to them.
type Table struct {
	Name    string
	Fields  []Field
	Rights  []Right
	Uniques [][]string
	// Always is what is true for each row.
	Always []Rule
	// Size is about how many bytes it takes.
	Size int
}

// Field gives a field of the table, or nil.
func (t *Table) Field(name string) *Field {
	for i := range t.Fields {
		if t.Fields[i].Name == name {
			return &t.Fields[i]
		}
	}
	return nil
}

// Secret gives the name of the field that holds its secret, or nothing.
func (t *Table) Secret() string {
	for _, field := range t.Fields {
		if _, ours := field.Kind.(Secret); ours {
			return field.Name
		}
	}
	return ""
}

// Names gives the names of all fields.
func (t *Table) Names() []string {
	var names []string
	for _, field := range t.Fields {
		names = append(names, field.Name)
	}
	return names
}

type Field struct {
	Name string
	Kind Type
	// PartOf says that the row goes with the one this field points to.
	PartOf bool
	// Private says that it goes out only where a return names it.
	Private bool
}

// Rule is one line under always: a field compared with another one, or with a fixed value.
type Rule struct {
	// Unless are fields of which one that is Nothing makes it true.
	Unless     []string
	Sign, Left string
	// Right is empty when the field is compared with Is.
	Right string
	Is    Value
	Says  string
}

type Verb string

const (
	Read   Verb = "read"
	Add    Verb = "add"
	Edit   Verb = "edit"
	Remove Verb = "remove"
	Attach Verb = "attach"
)

// Spot is where something stands in its file.
type Spot struct{ Line, Column int }

// Right is one line under can. Without Fields it is about all of them.
type Right struct {
	Verb   Verb
	Fields []string
	// To says to which value a field may be set. One that isn't in here can get any.
	To []Pair
	// Who holds what is joined by or, and inside of that by and.
	Who  [][]Who
	Line int
}

// Who is a caller, a field that holds a user, a role, or whoever sent the secret.
type Who struct {
	Caller *Caller
	// Path is the field that holds the user, or the one that goes into the role. With two names, the first leads to another row, and the second is a field of that one.
	Path []string
	Role *Role
	// Holder is whoever sent the secret of the row.
	Holder bool
}

// Pair is a field with a value.
type Pair struct {
	Name string
	Is   Value
	// In says that Is is a list, and that the field is one of its items.
	In bool
}

// Side is one side of a comparison.
type Side int

const (
	NoSide Side = iota
	LeftSide
	RightSide
)

type (
	Boolean struct{}
	// Missing is the type of Nothing.
	Missing  struct{}
	Optional struct{ Of Type }
	// Secret is the text that lets its holder in on a row of this table.
	Secret struct{ Of *Table }
	// Points is the id of a row.
	Points struct{ To *Table }
	// Row is a whole row, of which only the fields in Known were asked for.
	Row struct {
		Of    *Table
		Known []string
		// Opened are the fields behind which another row was opened, each with the type of what was read of it.
		Opened []Field
		// New says that it was made here, so it can be saved as it is. Set says that a with stands behind it.
		New, Set bool
		// Listed says that it comes from a list, which may be old, so it can't be written.
		Listed bool
	}
	// Rows is a list from the database.
	Rows struct {
		Of        Row
		Low, High int64
	}
	// Set is several fields with their values.
	Set struct {
		Names []string
		Kinds []Type
	}
	// Answer is what a procedure gave. Gives is nil when it gives no fields.
	Answer struct{ Gives Type }
	// Outcome is one of the fixed answers, such as Done.
	Outcome struct{}
)

func (Boolean) isType()  {}
func (Missing) isType()  {}
func (Optional) isType() {}
func (Points) isType()   {}
func (Secret) isType()   {}
func (Row) isType()      {}
func (Rows) isType()     {}
func (Set) isType()      {}
func (Answer) isType()   {}
func (Outcome) isType()  {}

type (
	FixedBoolean struct{ Is bool }
	FixedNothing struct{}
	// Already is AlreadyDone. With Rows, it is held against the rows that were added.
	Already struct{ Rows []Value }
	// Again is the last request once more, with the same number.
	Again struct{ Number int }
	// FixedOutcome is Done, NotFound, Refused, SignedOut or Worked. Says is the text behind Refused.
	FixedOutcome struct{ Is, Says string }
	Me           struct{}
	NewSecret    struct{}
	Now          struct{}
	FieldOf      struct {
		Of   Value
		Name string
	}
	Compare struct {
		Sign        string
		Left, Right Value
		// Tests are the requests whose answer is held against something known before. 0 stands for a function, and Stored for rows that were read after a request.
		Tests []int
		// Weighs is the side that is a condition about a function, when only one is.
		Weighs Side
	}
	Both   struct{ Left, Right Value }
	Either struct{ Left, Right Value }
	Not    struct{ Of Value }
	New    struct {
		Table  *Table
		Fields []Pair
	}
	With struct {
		Of     Value
		Fields []Pair
	}
	Pick struct {
		Of     Value
		Fields []Picked
	}
	// Picked is a field that was asked for. With Open, it points to a row, and these are wanted of that one.
	Picked struct {
		Name string
		Open []Picked
	}
	Fields struct{ Pairs []Pair }
	// Find asks the database. How is read, list or count.
	Find struct {
		How    string
		Table  *Table
		Where  []Pair
		Pick   []Picked
		Newest bool
		// Limit is nil in a test, which can look at all rows.
		Limit Value
		// Paged says that it gives its rows and where it goes on.
		Paged bool
		// Free says that no right is asked, as in a test.
		Free bool
		At   Spot
	}
	// Ask lets somebody ask a procedure. Who is nil for a visitor.
	Ask struct {
		Who       Value
		Procedure *Procedure
		Given     []Value
		// After is where a list goes on, or nil.
		After Value
		// Number says which request of its test this is.
		Number int
	}
)

func (FixedBoolean) isValue() {}
func (FixedNothing) isValue() {}
func (FixedOutcome) isValue() {}
func (Already) isValue()      {}
func (Again) isValue()        {}
func (Me) isValue()           {}
func (NewSecret) isValue()    {}
func (Now) isValue()          {}
func (FieldOf) isValue()      {}
func (Compare) isValue()      {}
func (Both) isValue()         {}
func (Either) isValue()       {}
func (Not) isValue()          {}
func (New) isValue()          {}
func (With) isValue()         {}
func (Pick) isValue()         {}
func (Fields) isValue()       {}
func (Find) isValue()         {}
func (Ask) isValue()          {}

type (
	If struct {
		Holds Value
		Steps []Step
		Line  int
		// At has the lines of the condition. Must says that it has to hold, in a test with rows of its own.
		At   Lines
		Must bool
	}
	Return struct {
		Is Value
		At Spot
	}
	// Save stores a row. Free says that no right is asked.
	Save struct {
		Row   Value
		Table *Table
		Free  bool
		// Once says that nothing happens when one with the same unique fields is there.
		Once bool
		// Verb is add for a new row, and else edit.
		Verb Verb
		At   Spot
	}
	// Together is several writes, of which all happen or none.
	Together struct{ Steps []Step }
	Delete   struct {
		Row   Value
		Table *Table
		Free  bool
		At    Spot
	}
	Test struct {
		Title string
		Steps []Step
		// Given are the rows and values that a test about every case goes through, or nil in one with rows of its own.
		Given []Parameter
		// Tables are all there are in the program, and Called says how this file calls a table or an enum. Names are those that stand in the test. All three are only there with Given.
		Tables []*Table
		Called map[any]string
		Names  map[string]bool
		// Needs are the requests of which an expect has to be about, or 0 when nobody asks, so it is about a function.
		Needs []int
	}
	Expect struct {
		Holds Value
		Line  int
		At    Lines
	}
	// Someone lets each of these people ask the same, each from the same start.
	Someone struct {
		Procedure *Procedure
		Given     []Value
		// After is where the page begins, or nil.
		After Value
		Each  []Expected
		// Then are the lines below it, about each who got Worked.
		Then []Step
	}
)

// Expected is one line below expect someone asks.
type Expected struct {
	Name string
	Who  Value
	Is   FixedOutcome
	Line int
}

func (If) isStep()       {}
func (Return) isStep()   {}
func (Save) isStep()     {}
func (Together) isStep() {}
func (Delete) isStep()   {}
func (Test) isStep()     {}
func (Expect) isStep()   {}
func (Someone) isStep()  {}

// Procedure is something people can ask for.
type Procedure struct {
	Name  string
	Takes []Parameter
	Fails string
	Only  []Promise
	// AtMost is how often one person may do this, or 0 for as often as they like, and Each in how many milliseconds.
	AtMost, Each int64
	// Who has to ask, in one that touches no table, or nil. SignedIn is who has an id.
	Who, SignedIn *Caller
	// NeedsUser says that nobody gets anywhere in it without being signed in.
	NeedsUser bool
	// Known says that nobody gets anywhere in it without being signed in or sending a secret.
	Known bool
	Uses  Uses
	Steps []Step
	Gives Type
	// Done says that it gives Done when all goes well, and no fields.
	Done bool
	// Pages is the table whose rows it lists, so that one can go on behind them, or nil.
	Pages *Table
	// Size is about how many bytes it takes.
	Size int
}

type Parameter struct {
	Name string
	Slot Slot
	// Kind is a Row only behind given, where the name of a table means a whole one.
	Kind Type
}

// Stored stands among the requests that an expect tests for the rows they left.
const Stored = -1

// Promise is one line under only.
type Promise struct {
	Verb  Verb
	Table *Table
	Where []Pair
	Most  int64
}

// Plays asks whether somebody has a role. It stands only in a test.
type Plays struct {
	Who  Value
	Role *Role
	Of   Value
	// Tests is as in Compare.
	Tests []int
}

func (Plays) isValue() {}

// Role is a lookup: the id of a row goes in, and people come out.
type Role struct {
	Name string
	// Of is the table whose id goes in, and From the one that is looked in.
	Of, From *Table
	Where    []Match
	// Also are further tables, in each of which a row has to be, or with Not must not be.
	Also []Beside
	// Take is the field that holds the people, or the secret, for whoever sent it.
	Take string
	Size int
}

// Holder says that the role is about whoever sent the secret of the row.
func (r *Role) Holder() bool { return r.Take == r.From.Secret() }

// Match compares a field of a row with what went into the role, with another field of the row in From, or with a fixed value.
type Match struct {
	Name string
	// Given says that it is held against what went in, and Other names a field of the row in From.
	Given bool
	Other string
	Is    Value
}

// Beside is a condition of a role about another table.
type Beside struct {
	Table *Table
	Where []Match
	Not   bool
}
