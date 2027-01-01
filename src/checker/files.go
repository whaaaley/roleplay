package checker

import (
	"maps"
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// order is how the things of a program are read, whatever order they stand in.
var order = []string{"from", "use", "enum", "caller", "table", "role", "function", "procedure", "test"}

// Source is one file of a program. Its name has no folder and no ending.
type Source struct {
	Name  string
	Lines []*tree.Node
}

// wider is what all files of a program know together.
type wider struct {
	files []*scope
	// tables are those whose fields aren't known yet, and homes says in which file each table stands.
	tables map[*program.Table]*tree.Node
	homes  map[*program.Table]*scope
	// open are the names of the functions and callers that are being read right now.
	open []string
	// tools says for a word which tool does its work.
	tools map[string]string
	// signedIn is the caller of that name, or nil, and asked are the procedures that a test asks.
	signedIn *program.Caller
	asked    map[*program.Procedure]bool
}

// waiting is what is known of one file while its program is read.
type waiting struct {
	*wider
	name  string
	lines map[string][]*tree.Node
	// has says of each name that the file makes which word stands before it.
	has map[string]string
	// functions and callers are those that nobody has used so far.
	functions, callers map[string]*tree.Node
	taken              map[string]*taken
}

// taken is a name that comes from another file.
type taken struct {
	from *scope
	word string
	node *tree.Node
	used bool
}

// Made is what a file holds once it is checked. Each test is a step of its own.
type Made struct {
	Tests      []program.Step
	Tables     []*program.Table
	Procedures []*program.Procedure
	Functions  []*program.Function
}

// Files checks a program and gives what each file holds.
func (c *Checker) Files(sources []Source) (files []Made, mistake *tree.Mistake) {
	defer caught(func(found *tree.Mistake) { files, mistake = nil, found })
	all := &wider{tables: map[*program.Table]*tree.Node{}, homes: map[*program.Table]*scope{}, tools: map[string]string{}, asked: map[*program.Procedure]bool{}}
	checks := map[string]bool{}
	for _, source := range sources {
		s := c.scope()
		s.checks = checks
		s.waiting = &waiting{wider: all, name: source.Name, lines: map[string][]*tree.Node{}, has: map[string]string{}, functions: map[string]*tree.Node{}, callers: map[string]*tree.Node{}, taken: map[string]*taken{}}
		s.at(func() { s.sorts(source.Lines) })
		all.files = append(all.files, s)
	}
	all.apart()
	for _, word := range order {
		for _, s := range all.files {
			s.at(func() { s.each(word) })
		}
		all.shares(word)
	}
	for _, s := range all.files {
		s.at(s.finished)
		var made Made
		for _, line := range s.waiting.lines["table"] {
			made.Tables = append(made.Tables, s.tables[line.Parts[0].Word])
		}
		for _, line := range s.waiting.lines["function"] {
			made.Functions = append(made.Functions, s.functions[line.Parts[0].Of.Word])
		}
		for _, line := range s.waiting.lines["procedure"] {
			made.Procedures = append(made.Procedures, s.procedures[line.Parts[0].Of.Word])
		}
		s.at(func() {
			for _, line := range s.waiting.lines["test"] {
				made.Tests = append(made.Tests, s.test(line))
			}
		})
		files = append(files, made)
	}
	for _, s := range all.files {
		s.at(s.covered)
	}
	return files, nil
}

// at runs a part of the work on this file, so that a mistake in it is known to stand here.
func (s *scope) at(work func()) {
	defer func() {
		is := recover()
		if is == nil {
			return
		}
		if found, ours := is.(*tree.Mistake); ours && found.File == "" {
			found.File = s.waiting.name
		}
		panic(is)
	}()
	work()
}

// sorts puts the lines of a file in order, and notes the names it makes.
func (s *scope) sorts(lines []*tree.Node) {
	for i, line := range lines {
		if line.Kind != tree.Phrase || line.Of != nil || !slices.Contains(order, line.Word) {
			fail(line, "a file has only from, use, enum, caller, table, role, function, procedure and test so far, and this is none of them")
		}
		if line.Word == "from" && i > 0 && lines[i-1].Word != "from" {
			fail(line, "what a file takes from others stands at its top")
		}
		s.waiting.lines[line.Word] = append(s.waiting.lines[line.Word], line)
		if name := heading(line); name != nil && s.waiting.has[name.Word] == "" {
			s.waiting.has[name.Word] = line.Word
		}
	}
}

// heading gives the name that a line makes, or nil.
func heading(line *tree.Node) *tree.Node {
	if !slices.Contains([]string{"enum", "caller", "table", "role", "function", "procedure"}, line.Word) {
		return nil
	}
	name := line.Parts[0]
	if line.Word != "table" {
		name = name.Of
	}
	if name == nil || name.Kind != tree.Name {
		return nil
	}
	return name
}

// apart refuses a name that two files make.
func (w *wider) apart() {
	homes := map[string]*scope{}
	for _, s := range w.files {
		for _, word := range order {
			for _, line := range s.waiting.lines[word] {
				name := heading(line)
				if name == nil {
					continue
				}
				if other := homes[name.Word]; other != nil && other != s {
					s.at(func() {
						fail(name, "%s has something called %s already, and a name stands once in the whole program", other.waiting.name, name.Word)
					})
				}
				homes[name.Word] = s
			}
		}
	}
}

// each reads all lines of one word, but for the tests.
func (s *scope) each(word string) {
	lines := s.waiting.lines[word]
	switch word {
	case "from":
		s.takesFrom(lines)
	case "caller":
		for _, line := range lines {
			name := heading(line)
			if name == nil || name.Word == "anyone" {
				s.caller(line)
			}
			if s.waiting.callers[name.Word] != nil {
				fail(name, "something is called %s already", name.Word)
			}
			s.waiting.callers[name.Word] = line
		}
	case "table":
		// All names are known first, so that tables can point to each other.
		for _, line := range lines {
			table := s.titled(line)
			s.waiting.tables[table], s.waiting.homes[table] = line, s
		}
	case "role":
		for _, line := range lines {
			s.role(line)
		}
	case "function":
		for _, line := range lines {
			s.waiting.functions[s.title(line.Parts[0], "function").Word] = line
		}
	case "procedure":
		for _, line := range lines {
			s.procedure(line)
		}
	case "test":
	default:
		for _, line := range lines {
			s.step(line, true)
		}
	}
}

// shares ends the work on one word in all files. What others take is handed on.
func (w *wider) shares(word string) {
	each := func(work func(s *scope)) {
		for _, s := range w.files {
			s.at(func() { work(s) })
		}
	}
	switch word {
	case "enum":
		each(func(s *scope) { hands(s, func(s *scope) map[string]*program.Enum { return s.enums }) })
	case "caller":
		each(func(s *scope) {
			for _, line := range s.waiting.lines["caller"] {
				if s.waiting.callers[line.Parts[0].Of.Word] == line {
					s.asker(line.Parts[0].Of.Word)
				}
			}
		})
		each(func(s *scope) { s.needed(s.waiting.lines["use"]) })
		w.people()
	case "table":
		w.people()
		each(func(s *scope) { hands(s, func(s *scope) map[string]*program.Table { return s.tables }) })
		each(func(s *scope) {
			for _, line := range s.waiting.lines["table"] {
				s.settle(s.tables[line.Parts[0].Word])
			}
		})
	case "role":
		each(func(s *scope) { hands(s, func(s *scope) map[string]*program.Role { return s.roles }) })
		each(func(s *scope) {
			for _, line := range s.waiting.lines["table"] {
				table := s.tables[line.Parts[0].Word]
				s.always(line, table)
				s.rights(line, table)
			}
		})
	case "function":
		each(func(s *scope) {
			for _, line := range s.waiting.lines["function"] {
				s.early(line.Parts[0].Of)
			}
		})
	}
}

// people makes the table User known in every file, since the language itself knows it.
func (w *wider) people() {
	var made *program.Table
	for _, s := range w.files {
		if s.waiting.has["User"] == "table" || made == nil && s.waiting.has["signedIn"] == "caller" {
			made = s.tables["User"]
		}
	}
	for _, s := range w.files {
		if made != nil {
			s.tables["User"] = made
		}
	}
}

// hands puts what this file takes beside what it has made itself.
func hands[T any](s *scope, in func(*scope) map[string]*T) {
	for word, one := range s.waiting.taken {
		if made := in(one.from)[one.word]; made != nil && one.from.waiting.has[one.word] != "" {
			in(s)[word] = made
		}
	}
}

// takesFrom reads the lines on top of a file, such as from teams take { Team, Rank: TeamRole }.
func (s *scope) takesFrom(lines []*tree.Node) {
	var seen []*scope
	for _, line := range lines {
		name := line.Parts[0]
		at := slices.IndexFunc(s.waiting.files, func(one *scope) bool { return name.Kind == tree.Name && one.waiting.name == name.Word })
		if at < 0 {
			fail(name, "no file is called so. Its name has no folder and no ending here, such as from teams")
		}
		from := s.waiting.files[at]
		if from.waiting == s.waiting {
			fail(name, "this is the file itself, and what stands in it needs no line")
		}
		if slices.Contains(seen, from) {
			fail(name, "one line says all that comes from %s", name.Word)
		}
		seen = append(seen, from)
		if len(line.Parts[1].Parts) == 0 {
			fail(line.Parts[1], "at least one name has to stand here")
		}
		for _, part := range line.Parts[1].Parts {
			s.takesOne(part, from)
		}
	}
}

func (s *scope) takesOne(part *tree.Node, from *scope) {
	of := part
	if part.Kind == tree.Label && part.Of == nil {
		of = part.Parts[0]
	}
	if of.Kind != tree.Name || part.Kind != tree.Name && part.Kind != tree.Label {
		fail(part, "a name has to stand here, or two such as Group: Team")
	}
	if of.Word == "User" {
		fail(of, "User is known everywhere, so no line takes it")
	}
	kind := from.waiting.has[of.Word]
	if kind == "" {
		fail(of, "%s has nothing called %s", from.waiting.name, of.Word)
	}
	if kind == "procedure" {
		fail(of, "%s is a procedure, and only tables, roles, enums, callers and functions can be taken", of.Word)
	}
	for _, one := range s.waiting.taken {
		if one.from == from && one.word == of.Word {
			fail(of, "%s is taken already", of.Word)
		}
	}
	if s.waiting.has[part.Word] != "" || s.waiting.taken[part.Word] != nil || s.words[part.Word] || part.Word == "anyone" || part.Word == "User" {
		fail(part, "%s means something else here already, so it can't be the name of what is taken", part.Word)
	}
	if capital := kind == "table" || kind == "enum"; capital != (part.Word[0] < 'a') {
		fail(part, "a table and an enum begin with a capital, and all else with a small letter, under a new name too")
	}
	s.waiting.taken[part.Word], s.fresh[part.Word] = &taken{from: from, word: of.Word, node: part}, true
}

// home gives the file in which this name was made, with its name there, and notes that it is used.
func (s *scope) home(word string) (*scope, string) {
	if s.waiting != nil {
		if one := s.waiting.taken[word]; one != nil {
			one.used = true
			return one.from, one.word
		}
	}
	return s, word
}

// elsewhere says how to get at a name that only another file has.
func (s *scope) elsewhere(word string) string {
	if s.waiting != nil {
		for _, other := range s.waiting.files {
			if kind := other.waiting.has[word]; other.waiting != s.waiting && kind != "" && kind != "procedure" {
				return ". A line on top gets it from another file: from " + other.waiting.name + " take { " + word + " }"
			}
		}
	}
	return ""
}

// own refuses a write to a table of another file.
func (s *scope) own(node *tree.Node, table *program.Table) {
	if s.waiting == nil || s.inside == nil {
		return
	}
	if home := s.waiting.homes[table]; home != nil && home.waiting != s.waiting {
		fail(node, "%s stands in %s, and only procedures in that file write to it", table.Name, home.waiting.name)
	}
}

// finished looks at what a file has beside its tests.
func (s *scope) finished() {
	has := slices.Collect(maps.Values(s.waiting.has))
	if tests := s.waiting.lines["test"]; len(tests) > 0 && !slices.Contains(has, "procedure") && !slices.Contains(has, "function") {
		fail(tests[0], "a test stands in the file of what it tests, and this one has no procedure and no function")
	}
}

// covered refuses a procedure that no test asks, and a name that is taken for nothing.
func (s *scope) covered() {
	for _, line := range s.waiting.lines["procedure"] {
		if name := line.Parts[0].Of; !s.waiting.asked[s.procedures[name.Word]] {
			fail(name, "no test in this file asks %s", name.Word)
		}
	}
	for _, line := range s.waiting.lines["from"] {
		for _, part := range line.Parts[1].Parts {
			if !s.waiting.taken[part.Word].used {
				fail(part, "%s isn't used in this file, so it isn't taken either", part.Word)
			}
		}
	}
}

// settle reads the fields of a table that stands in a file, unless they are known.
func (s *scope) settle(table *program.Table) {
	if s.waiting == nil || s.waiting.tables[table] == nil {
		return
	}
	line, home := s.waiting.tables[table], s.waiting.homes[table]
	delete(s.waiting.tables, table)
	home.at(func() { home.columns(line, table) })
}

// early reads a function of a file that stands further down or in another one.
func (s *scope) early(name *tree.Node) {
	if s.waiting == nil {
		return
	}
	home, word := s.home(name.Word)
	if line := home.waiting.functions[word]; line != nil {
		s.opens(name, word, "functions can't use each other in a circle, and %s is in one", func() {
			home.at(func() { home.root.function(line) })
		})
		delete(home.waiting.functions, word)
	}
	if home.waiting != s.waiting && home.functions[word] != nil {
		s.functions[name.Word] = home.functions[word]
	}
}

// opens refuses to begin with something that is being read already.
func (s *scope) opens(node *tree.Node, word, circle string, read func()) {
	if slices.Contains(s.waiting.open, word) {
		fail(node, circle, word)
	}
	s.waiting.open = append(s.waiting.open, word)
	read()
	s.waiting.open = s.waiting.open[:len(s.waiting.open)-1]
}

// foreign refuses to ask a procedure of another file.
func (s *scope) foreign(name *tree.Node) {
	if s.waiting == nil {
		return
	}
	for _, other := range s.waiting.files {
		if other.waiting.has[name.Word] == "procedure" {
			fail(name, "%s stands in %s, and only a test in that file asks it", name.Word, other.waiting.name)
		}
	}
}
