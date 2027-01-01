// Package checker refuses what the language doesn't allow, and turns the rest into a program.
package checker

import (
	"fmt"
	"maps"
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// fixedWords are values, so nothing else can have their name.
var fixedWords = []string{"true", "false", "Nothing", "Done", "NotFound", "Refused", "SignedOut", "AlreadyDone", "Worked", "me", "now"}

// Checker keeps the names of what it has checked, so that a REPL can hand it one entry after the other.
type Checker struct {
	repl  bool
	words map[string]bool
	names map[string]name
	slots program.Slot
	// visits counts the values that were checked, for the tests.
	visits int
	declared
}

// declared are the things that later lines can name, beside values.
type declared struct {
	tables     map[string]*program.Table
	enums      map[string]*program.Enum
	callers    map[string]*program.Caller
	checks     map[string]bool
	procedures map[string]*program.Procedure
	functions  map[string]*program.Function
	roles      map[string]*program.Role
}

func (k declared) clone() declared {
	return declared{maps.Clone(k.tables), maps.Clone(k.enums), maps.Clone(k.callers), maps.Clone(k.checks), maps.Clone(k.procedures), maps.Clone(k.functions), maps.Clone(k.roles)}
}

type name struct {
	slot program.Slot
	kind program.Type
	// entry counts what was handed over, so that a later entry can use a name anew.
	entry int
	lower lower
	from  origin
	// judged says that a condition stands in its value.
	judged bool
	mark   mark
}

// New makes a checker that knows these words. Only for a REPL it lets print and a list such as 1 to 10 through.
func New(table []tree.Row, repl bool) *Checker {
	signedIn := &program.Caller{Name: "signedIn", Checks: []string{"knownUser"}}
	c := &Checker{repl: repl, words: map[string]bool{}, names: map[string]name{}, declared: declared{
		// Until somebody types their own, everybody has a name, and is signed in with an account.
		tables:     map[string]*program.Table{"User": everybody(signedIn)},
		enums:      map[string]*program.Enum{},
		callers:    map[string]*program.Caller{"signedIn": signedIn},
		checks:     map[string]bool{"knownUser": true},
		procedures: map[string]*program.Procedure{},
		functions:  map[string]*program.Function{},
		roles:      map[string]*program.Role{},
	}}
	for _, row := range table {
		c.words[row.Word] = true
	}
	for _, word := range []string{"text", "number", "boolean", "time", "file", "secret", "me", "now", "newSecret", "true", "false", "again", "visitor", "holder", "sum", "every", "first", "rest", "length", "start", "asText", "rows", "next", "after", "steps", "someone"} {
		c.words[word] = true
	}
	return c
}

// everybody is a table User with a name, that this caller may read.
func everybody(caller *program.Caller) *program.Table {
	return &program.Table{Name: "User", Fields: []program.Field{{Name: "name", Kind: program.Text{Low: 1, High: 60}}}, Rights: []program.Right{{Verb: program.Read, Who: [][]program.Who{{{Caller: caller}}}}}}
}

// scope is what one entry sees. Names made in a block are gone below it.
type scope struct {
	*Checker
	names map[string]name
	entry int
	// These stand in front of those the Checker keeps, until the entry has run.
	declared
	fresh map[string]bool
	// waiting is what of a file is still to be read, or nil in a REPL, and root the outermost scope of the entry or file.
	waiting *waiting
	root    *scope
	// uses is where the procedure or function that is checked notes what it depends on.
	uses program.Uses
	// checked has the type of each value of the entry that was checked.
	checked map[*tree.Node]program.Type
	// marks says which of them are private, or have something private in them.
	marks map[*tree.Node]mark
	// building is the function these lines belong to, or nil.
	building *building
	// touches says that the procedure looks at a table or writes to one.
	touches *bool
	// inside is the procedure these lines belong to, or nil.
	inside *program.Procedure
	// tabled says that a someone asks stands above, so nobody else asks in this test.
	tabled bool
	// trial is what is known of the test these lines belong to, or nil. over says that somebody has asked in it, so its
	// rows stand.
	trial *trial
	over  bool
	// written says that a write has already stood on this way, and planned that these lines stand in a together.
	written, planned bool
	// dead says that in the case of a function that is looked at nobody gets here.
	dead bool
}

func fail(node *tree.Node, says string, with ...any) {
	panic(&tree.Mistake{Place: node.Place, Says: fmt.Sprintf(says, with...)})
}

// caught turns what fail has thrown into a mistake.
func caught(then func(*tree.Mistake)) {
	is := recover()
	if is == nil {
		return
	}
	found, ours := is.(*tree.Mistake)
	if !ours {
		panic(is)
	}
	then(found)
}

// scope begins an entry or a file.
func (c *Checker) scope() *scope {
	s := &scope{Checker: c, names: maps.Clone(c.names), entry: int(c.slots) + 1, declared: c.declared.clone(), fresh: map[string]bool{}, checked: map[*tree.Node]program.Type{}, marks: map[*tree.Node]mark{}}
	s.root = s
	return s
}

// Check turns lines into steps. Later lines know the names of these only after keep is called.
func (c *Checker) Check(lines []*tree.Node) (steps []program.Step, keep func(), mistake *tree.Mistake) {
	defer caught(func(found *tree.Mistake) { steps, keep, mistake = nil, nil, found })
	s := c.scope()
	steps = s.steps(lines, true)
	if len(lines) > 0 && s.takes() > fullest {
		fail(lines[0], "the names, tables and procedures here take %d MB, and more doesn't fit in", fullest/1_000_000)
	}
	return steps, func() { c.names, c.declared = s.names, s.declared }, nil
}

// fullest is how many bytes all names, tables and procedures take at most, about.
const fullest = 10_000_000

func (s *scope) takes() int {
	all := 0
	for word := range s.names {
		all += 100 + len(word)
	}
	for _, one := range s.tables {
		all += one.Size
	}
	for _, one := range s.enums {
		all += one.Size
	}
	for _, one := range s.callers {
		all += one.Size
	}
	for word := range s.checks {
		all += 100 + len(word)
	}
	for _, one := range s.procedures {
		all += one.Size
	}
	for _, one := range s.functions {
		all += one.Size
	}
	return all
}

// weight is about how many bytes these lines take.
func weight(node *tree.Node) int {
	if node == nil {
		return 0
	}
	all := 200 + len(node.Word) + weight(node.Of)
	for _, part := range slices.Concat(node.Parts, node.Block) {
		all += weight(part)
	}
	return all
}

// Live gives the names and tables that a later line can still reach.
func (c *Checker) Live() (map[program.Slot]bool, map[*program.Table]bool) {
	slots, tables := map[program.Slot]bool{}, map[*program.Table]bool{}
	for _, one := range c.names {
		slots[one.slot] = true
	}
	for _, table := range c.tables {
		tables[table] = true
	}
	return slots, tables
}

// block gives a scope for the lines further in. What they name is gone below them.
func (s *scope) block() *scope {
	inner := *s
	inner.names = maps.Clone(s.names)
	return &inner
}

func (s *scope) steps(lines []*tree.Node, top bool) []program.Step {
	steps := make([]program.Step, 0, len(lines))
	for i, line := range lines {
		if s.dead {
			break
		}
		step := s.step(line, top)
		if _, back := step.(program.Return); back && i < len(lines)-1 {
			fail(lines[i+1], "nothing can stand behind a return")
		}
		if step != nil {
			steps = append(steps, step)
		}
	}
	return steps
}

func (s *scope) step(line *tree.Node, top bool) program.Step {
	asks := line.Kind == tree.Phrase && slices.Contains([]string{"read", "list", "count", "new"}, line.Word)
	if line.Kind != tree.Phrase || line.Of != nil || asks {
		if top && s.repl && line.Kind != tree.Label {
			// A value alone on a line is shown, as in every REPL.
			value, _ := s.value(line)
			return program.Print{Of: value}
		}
		if line.Kind == tree.Label && slices.Contains([]string{"who", "fails", "atMost", "only"}, line.Word) {
			fail(line, "%s: stands only in a procedure, above its first step", line.Word)
		}
		fail(line, "this line does nothing. A step begins with a word such as const, for or print")
	}
	if s.trial != nil && line.Word != "given" {
		s.trial.begun = true
	}
	if top && s.inside == nil {
		switch line.Word {
		case "table":
			s.tableOf(line)
			return nil
		case "enum":
			s.enum(line)
			return nil
		case "role":
			fail(line, "a role works only in a file so far, since the tables it is about need each other")
		case "caller":
			s.caller(line)
			return nil
		case "use":
			s.use(line)
			return nil
		case "procedure":
			s.procedure(line)
			return nil
		case "function":
			s.function(line)
			return nil
		case "test":
			return s.test(line)
		}
	}
	if s.building != nil && line.Word != "const" && line.Word != "if" && line.Word != "return" {
		fail(line, "a function has only const, if and return")
	}
	if s.planned && !slices.Contains([]string{"save", "saveOnce", "remove", "for"}, line.Word) {
		fail(line, "a together holds only save, saveOnce, remove and a for over them. All else stands above it")
	}
	switch line.Word {
	case "if":
		return s.condition(line)
	case "return":
		return s.back(line)
	case "save", "saveOnce", "remove":
		return s.write(line)
	case "together":
		return s.together(line)
	case "expect":
		return s.expect(line)
	case "given":
		return s.givens(line)
	case "const":
		return s.constant(line)
	case "for":
		return s.loop(line)
	case "print":
		if s.trial != nil {
			fail(line, "a test has no print")
		}
		value, _ := s.value(line.Parts[0])
		return program.Print{Of: value}
	}
	switch line.Word {
	case "can", "always":
		fail(line, "%s stands only in a table", line.Word)
	case "table", "enum", "role", "caller", "use", "from", "procedure", "function", "test", "query", "change":
		fail(line, "%s stands only at the top of a file, and not inside of something", line.Word)
	}
	fail(line, "%s doesn't work yet", line.Word)
	return nil
}

// lines says where a line stands, without its block.
func lines(line *tree.Node) program.Lines { return program.Lines{From: line.Place.Line, To: line.Last} }

func (s *scope) constant(line *tree.Node) program.Step {
	is := line.Parts[0]
	if is.Kind != tree.Symbol || is.Word != "=" {
		fail(is, "behind const stands a name, = and a value")
	}
	value, kind := s.value(is.Parts[1])
	if unknown(kind) {
		fail(is.Parts[1], "nothing says what would be in this list")
	}
	from, origin, judged := s.lower(is.Parts[1]), s.from(is.Parts[1]), s.judged(is.Parts[1])
	slot := s.make(is.Parts[0], kind)
	one := s.names[is.Parts[0].Word]
	one.lower, one.from, one.judged, one.mark = from, origin, judged, s.marks[is.Parts[1]]
	s.names[is.Parts[0].Word] = one
	return program.Const{Slot: slot, Is: value, Name: is.Parts[0].Word, At: lines(line)}
}

// make gives a new name its slot.
func (s *scope) make(node *tree.Node, kind program.Type) program.Slot {
	if node.Kind != tree.Name {
		fail(node, "a name has to stand here")
	}
	if s.words[node.Word] {
		fail(node, "%s is a word of the language, so it can't be a name", node.Word)
	}
	if node.Word[0] < 'a' {
		fail(node, "a name begins with a small letter")
	}
	if old, there := s.names[node.Word]; there && old.entry == s.entry {
		fail(node, "%s has a value already, and nothing gets a new one", node.Word)
	}
	s.slots++
	s.dropPaths(node.Word)
	s.names[node.Word] = name{slot: s.slots, kind: kind, entry: s.entry}
	return s.slots
}

func (s *scope) loop(line *tree.Node) program.Step {
	if s.trial != nil {
		fail(line, "a test has no for")
	}
	head := line.Parts[0]
	if len(head.Parts) != 1 || head.Parts[0].Kind != tree.Symbol || head.Parts[0].Word != "of" {
		fail(head, "behind for stands what it goes over, such as (n of 1 to 5)")
	}
	list, inside, slot, _, _ := s.going(head.Parts[0], "for")
	steps := inside.steps(line.Block, false)
	if s.inside != nil && !s.planned && inside.written != s.written {
		fail(line, "writes in a for stand in a together, so that all of them happen or none")
	}
	return program.For{Slot: slot, In: list, Steps: steps, Line: line.Place.Line}
}
