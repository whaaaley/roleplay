package checker

import (
	"slices"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// order is how the things of a file are read, whatever order they stand in.
var order = []string{"use", "enum", "caller", "table", "function", "procedure", "test"}

// waiting holds what stands in a file and hasn't been read yet, by its name.
type waiting struct {
	// tables are those whose fields aren't known yet, and functions those nobody has used so far.
	tables, functions map[string]*tree.Node
	// open are the names of those that are being read right now.
	open []string
	// tools says for a word which tool does its work.
	tools map[string]string
}

// File checks a whole file and gives its tests, each a step of its own.
func (c *Checker) File(lines []*tree.Node) (tests []program.Step, mistake *tree.Mistake) {
	s := c.scope()
	defer caught(func(found *tree.Mistake) { tests, mistake = nil, found })
	s.waiting = &waiting{tables: map[string]*tree.Node{}, functions: map[string]*tree.Node{}, tools: map[string]string{}}
	s.checks = map[string]bool{}
	s.root = s
	for _, line := range lines {
		if line.Kind != tree.Phrase || line.Of != nil || !slices.Contains(order, line.Word) {
			fail(line, "a file has only use, enum, caller, table, function, procedure and test so far, and this is none of them")
		}
	}
	for _, word := range order {
		of := slices.DeleteFunc(slices.Clone(lines), func(line *tree.Node) bool { return line.Word != word })
		tests = append(tests, s.each(word, of)...)
		if word == "caller" {
			s.needed(slices.DeleteFunc(slices.Clone(lines), func(line *tree.Node) bool { return line.Word != "use" }))
		}
	}
	c.names, c.declared = s.names, s.declared
	return tests, nil
}

// each reads all lines of one word.
func (s *scope) each(word string, lines []*tree.Node) (steps []program.Step) {
	switch word {
	case "table":
		// All names are known first, so that tables can point to each other.
		var made []*program.Table
		for _, line := range lines {
			made = append(made, s.titled(line))
			s.waiting.tables[line.Parts[0].Word] = line
		}
		for _, table := range made {
			s.settle(table)
		}
		for i, line := range lines {
			s.always(line, made[i])
			s.rights(line, made[i])
		}
	case "function":
		for _, line := range lines {
			s.waiting.functions[s.title(line.Parts[0], "function").Word] = line
		}
		for _, line := range lines {
			// It can be known already, since another one has used it.
			if s.functions[line.Parts[0].Of.Word] == nil {
				s.early(line.Parts[0].Of)
			}
			delete(s.waiting.functions, line.Parts[0].Of.Word)
		}
	default:
		for _, line := range lines {
			if step := s.step(line, true); step != nil {
				steps = append(steps, step)
			}
		}
	}
	return steps
}

// settle reads the fields of a table that stands in the same file, unless they are known.
func (s *scope) settle(table *program.Table) {
	if s.waiting == nil || s.waiting.tables[table.Name] == nil {
		return
	}
	line := s.waiting.tables[table.Name]
	delete(s.waiting.tables, table.Name)
	s.root.columns(line, table)
}

// early reads a function of the same file that stands further down.
func (s *scope) early(name *tree.Node) {
	if s.waiting == nil || s.waiting.functions[name.Word] == nil {
		return
	}
	if slices.Contains(s.waiting.open, name.Word) {
		fail(name, "functions can't use each other in a circle, and %s is in one", name.Word)
	}
	s.waiting.open = append(s.waiting.open, name.Word)
	s.root.function(s.waiting.functions[name.Word])
	s.waiting.open = s.waiting.open[:len(s.waiting.open)-1]
}
