package checker

import (
	"maps"
	"slices"
	"time"

	"github.com/whaaaley/roleplay/src/program"
	"github.com/whaaaley/roleplay/src/tree"
)

// tools are the words of the language that a tool can do the work of.
var tools = []string{"read", "list", "count", "save", "saveOnce", "remove", "together", "stream", "cache", "address", "copyFiles", "log"}

// named reads the name and the values of an enum or a caller.
func (s *scope) named(head *tree.Node, what string) []string {
	if head.Kind != tree.Brackets || head.Word != "{" || head.Of == nil || head.Of.Kind != tree.Name || len(head.Parts) == 0 {
		fail(head, "behind %s stand its name and what is in it, such as %s { … }", what, what)
	}
	var words []string
	for _, part := range head.Parts {
		if part.Kind != tree.Name {
			fail(part, "a name has to stand here")
		}
		if slices.Contains(words, part.Word) {
			fail(part, "%s stands here twice", part.Word)
		}
		words = append(words, part.Word)
	}
	return words
}

func (s *scope) enum(line *tree.Node) {
	head := line.Parts[0]
	made := &program.Enum{Values: s.named(head, "enum"), Size: weight(line)}
	made.Name = head.Of.Word
	if made.Name[0] > 'Z' {
		fail(head.Of, "the name of an enum begins with a capital")
	}
	if s.tables[made.Name] != nil || s.fresh[made.Name] {
		fail(head.Of, "something is called %s already", made.Name)
	}
	for i, value := range made.Values {
		if value[0] < 'a' {
			fail(head.Parts[i], "a value of an enum begins with a small letter")
		}
	}
	if old := s.enums[made.Name]; old != nil {
		for _, table := range s.tables {
			for _, field := range table.Fields {
				if holds(field.Kind, old) {
					fail(head.Of, "%s has a field %s of this kind, so it can't be made anew", table.Name, field.Name)
				}
			}
		}
		s.forget(old)
		maps.DeleteFunc(s.names, func(_ string, one name) bool { return holds(one.kind, old) })
	}
	s.enums[made.Name], s.fresh[made.Name] = made, true
}

func (s *scope) caller(line *tree.Node) {
	head := line.Parts[0]
	made := &program.Caller{Size: weight(line)}
	for i, word := range s.named(head, "caller") {
		checks := []string{word}
		if other := s.calls(head.Parts[i], word); other != nil && word != "anyone" {
			checks = other.Checks
		} else if s.callers[word] != nil {
			fail(head.Parts[i], "nothing says yet what %s is. A line such as caller %s { knownUser } above this one does", word, word)
		} else if !s.checks[word] {
			fail(head.Parts[i], "no tool does the work of the check %s. A line such as use login for %s says which one does", word, word)
		}
		for _, check := range checks {
			if !slices.Contains(made.Checks, check) {
				made.Checks = append(made.Checks, check)
			}
		}
	}
	made.Name = head.Of.Word
	if made.Name == "anyone" || made.Name[0] < 'a' || s.words[made.Name] || s.checks[made.Name] {
		fail(head.Of, "%s can't be the name of a caller", made.Name)
	}
	if s.fresh[made.Name] {
		fail(head.Of, "something is called %s already", made.Name)
	}
	if old := s.callers[made.Name]; old != nil {
		s.renewed(head.Of, old)
	}
	s.callers[made.Name], s.fresh[made.Name] = made, true
	if made.Name == "signedIn" && s.waiting != nil {
		s.waiting.signedIn = made
	}
	if old := s.tables["User"]; made.Name == "signedIn" && old.Size == 0 {
		// The table User that is there from the start asks for the new one.
		s.tables["User"] = everybody(made)
		s.replace(head.Of, old)
	}
}

// renewed refuses a new caller while a table asks for the old one.
func (s *scope) renewed(node *tree.Node, old *program.Caller) {
	for _, table := range s.tables {
		for _, right := range table.Rights {
			for _, who := range slices.Concat(right.Who...) {
				if who.Caller == old && table.Size > 0 {
					fail(node, "%s asks for %s, so it can't be made anew", table.Name, old.Name)
				}
			}
		}
	}
	s.forget(old)
}

func (s *scope) use(line *tree.Node) {
	if line.Parts[0].Kind != tree.Name {
		fail(line.Parts[0], "the name of a tool has to stand here")
	}
	for _, part := range line.Parts[1:] {
		if part.Kind != tree.Name || part.Word[0] < 'a' {
			fail(part, "behind for stands what the tool does, such as read or a check")
		}
		if s.waiting != nil {
			if other := s.waiting.tools[part.Word]; other != "" {
				fail(part, "%s does the work of %s already", other, part.Word)
			}
			s.waiting.tools[part.Word] = line.Parts[0].Word
		}
		if slices.Contains(tools, part.Word) {
			continue
		}
		if s.words[part.Word] || s.callers[part.Word] != nil {
			fail(part, "no tool can do the work of %s", part.Word)
		}
		s.checks[part.Word] = true
	}
}

// tooled refuses a word in a file where no tool does its work. In the REPL all of them live in memory.
func (s *scope) tooled(node *tree.Node, word string) {
	if s.waiting != nil && s.inside != nil && s.waiting.tools[word] == "" {
		fail(node, "no tool does the work of %s. A line such as use memory for %s says which one does", word, word)
	}
}

// needed refuses a tool for a check that no caller is made of, since that is most likely a slip of the pen.
func (s *scope) needed(lines []*tree.Node) {
	for _, line := range lines {
		for _, part := range line.Parts[1:] {
			if !s.checks[part.Word] {
				continue
			}
			if !s.made(part.Word) {
				fail(part, "no caller is made of the check %s, so it needs no tool", part.Word)
			}
		}
	}
}

// givens reads !fullAccount(dan) and more of its kind.
func (s *scope) givens(line *tree.Node) program.Step {
	if s.trial == nil {
		fail(line, "given stands only in a test")
	}
	if s.over {
		fail(line, "somebody has asked already, so nothing is given any more")
	}
	made := program.Several{At: lines(line)}
	if s.trial.every && s.trial.begun {
		fail(line, "in a test about every case, each given stands on top")
	}
	if typed(line) {
		for _, part := range line.Parts {
			s.any(part)
		}
		return nil
	}
	for _, part := range line.Parts {
		if part.Kind == tree.Symbol && part.Word == "=" && part.Parts[0].Kind == tree.Name && part.Parts[0].Word == "now" {
			made.Steps = append(made.Steps, s.clock(part.Parts[1]))
			continue
		}
		if part.Kind != tree.Symbol || part.Word != "!" || part.Parts[0].Kind != tree.Brackets || part.Parts[0].Word != "(" || part.Parts[0].Of == nil || len(part.Parts[0].Parts) != 1 {
			fail(part, "only a check that doesn't pass works here so far, such as !fullAccount(dan)")
		}
		check := part.Parts[0]
		if !s.checks[check.Of.Word] {
			fail(check.Of, "%s is no check with a tool behind it", check.Of.Word)
		}
		who := s.person(check.Parts[0])
		if who == nil {
			fail(check.Parts[0], "what a visitor passes stands in the contract of the check")
		}
		made.Steps = append(made.Steps, program.Given{Check: check.Of.Word, Who: who})
	}
	return made
}

// any reads article: Bookmark, which stands for every row, person or value of this type.
func (s *scope) any(part *tree.Node) {
	if part.Kind != tree.Label || part.Of != nil || len(part.Parts) != 1 {
		fail(part, "a given that sets something has a line of its own, apart from those with a type")
	}
	var kind program.Type
	if of := part.Parts[0]; of.Kind == tree.Name && s.tables[of.Word] != nil {
		table := s.table(of)
		s.trial.rows = true
		kind = program.Row{Of: table, Known: append(names(all(table)), "madeAt")}
	} else {
		var partOf bool
		if kind, partOf = s.kind(of); partOf {
			fail(of, "partOf stands only in a table")
		}
		if _, secret := kind.(program.Secret); !secret && carries(kind) {
			fail(part, "a secret comes in by itself, and in nothing else")
		}
	}
	slot := s.make(&tree.Node{Kind: tree.Name, Word: part.Word, Place: part.Place}, kind)
	s.trial.given = append(s.trial.given, program.Parameter{Name: part.Word, Slot: slot, Kind: kind})
}

// clock reads the time behind given now =.
func (s *scope) clock(node *tree.Node) program.Step {
	if s.trial.timed {
		fail(node, "the time stands here twice")
	}
	s.trial.timed = true
	if node.Kind == tree.Text {
		for _, form := range []string{"2006-01-02", "2006-01-02T15:04", "2006-01-02T15:04:05"} {
			if at, err := time.Parse(form, node.Word); err == nil {
				return program.Clock{At: at.UnixMilli()}
			}
		}
	}
	fail(node, "a time has to stand here, such as \"2030-02-01\" or \"2030-02-01T18:30\"")
	return nil
}

// asker gives a caller by its name, or nil.
func (s *scope) asker(name string) *program.Caller { return s.calls(nil, name) }

// calls gives a caller that another one at this place is made of. A file has only those it says itself or takes, so not the signedIn that the REPL begins with.
func (s *scope) calls(node *tree.Node, name string) *program.Caller {
	if name == "anyone" {
		return anyone
	}
	if s.waiting == nil {
		return s.callers[name]
	}
	home, word := s.home(name)
	if line := home.waiting.callers[word]; line != nil {
		s.opens(node, word, "callers can't be made of each other in a circle, and %s is in one", func() {
			home.at(func() { home.root.caller(line) })
		})
		delete(home.waiting.callers, word)
	}
	if !home.fresh[word] {
		return nil
	}
	return home.callers[word]
}

// made says whether a caller of the program is made of this check.
func (s *scope) made(check string) bool {
	return slices.ContainsFunc(s.waiting.files, func(file *scope) bool {
		return slices.ContainsFunc(slices.Collect(maps.Values(file.callers)), func(one *program.Caller) bool { return slices.Contains(one.Checks, check) })
	})
}

var anyone = &program.Caller{Name: "anyone"}
