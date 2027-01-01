// Package tree says how a file of the language looks once it is read, and what a row in the table of words holds.
package tree

import "fmt"

// Place is where something stands in a file. Both count from 1.
type Place struct{ Line, Column int }

// Kind is one of the things a file is written with.
type Kind int

const (
	Name     Kind = iota // a name, or a word nothing belongs to
	Number               // digits
	Text                 // what stood between the quotes
	Phrase               // a word of the language and what belongs to it
	Label                // a name, a colon and what it stands for
	Brackets             // things with commas between them and a sign around them
	Symbol               // a sign or a word between two values, or before one
)

// Node is one piece of a file.
type Node struct {
	Kind  Kind
	Place Place
	// Word is the name, the digits, the text, the word of the phrase, the name of the label, the opening bracket or the symbol.
	Word string
	// Of is what stands before it: the value a where is about, the name in front of brackets, the brackets behind the name of a label.
	Of *Node
	// Parts are what belongs to it, in the order they were written.
	Parts []*Node
	// Block holds the lines two spaces further in.
	Block []*Node
	// Last is the line it ends on, without its block. Only what begins a line has it.
	Last int
}

// Mistake is what is wrong with a file, and where.
type Mistake struct {
	Place Place
	Says  string
	// File is the name of the file it stands in, when there are several.
	File string
}

func (m *Mistake) Error() string { return fmt.Sprintf("line %d: %s", m.Place.Line, m.Says) }

// Stand is where a word of the language stands.
type Stand int

const (
	Begins  Stand = iota // at the beginning of a line
	Before               // before a value
	Behind               // behind a value
	Between              // between two values
)

// Part is one thing that belongs to a word.
type Part int

const (
	AName   Part = iota // a name, with or without brackets behind it
	AValue              // anything that can be worked out
	AnItem              // a label or a value
	Items               // several of these, with commas between them
	AText               // a text in quotes
	Braces              // { }
	Parens              // ( )
	Amount              // a number, a name with its dots and brackets, or anything in parentheses
	Literal             // a text or a list
	Fixed               // the word that Take names
)

// Take is one part with what more there is to say about it.
type Take struct {
	Part Part
	// Word is the word a Fixed part has to be.
	Word string
	// Rest says that this part and all behind it can be left out together.
	Rest bool
}

// Under says whether lines can stand below a word, two spaces further in.
type Under int

const (
	Nothing   Under = iota // none can
	Something              // at least one has to
	Perhaps                // they can
	OrReturn               // at least one has to, or a return stands on the same line
)

// Chain says how several of the same tightness in a row go together.
type Chain int

const (
	LeftToRight Chain = iota
	OnlyAlike         // from left to right, and only the same one
	Never             // not at all
)

// Row says all there is to know about how a word or a symbol is read.
type Row struct {
	Word  string
	Stand Stand
	Takes []Take
	Under Under
	// Binds is how tightly a word or symbol between two values holds them. A higher number is looser.
	Binds int
	Chain Chain
	// Apart says that no word behind a value can stand beside this symbol without parentheses.
	Apart bool
	// Calls says that the same word with ( ) behind it is something else, such as each (n of numbers, n * 2) beside 20 each hour.
	Calls bool
}
