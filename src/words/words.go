// Package words holds the table of words: where each one stands and what belongs to it.
package words

import "github.com/whaaaley/roleplay/src/tree"

func take(parts ...tree.Part) []tree.Take {
	takes := make([]tree.Take, len(parts))
	for i, part := range parts {
		takes[i].Part = part
	}
	return takes
}

func fixed(word string) tree.Take { return tree.Take{Part: tree.Fixed, Word: word} }

func rest(take tree.Take) tree.Take { take.Rest = true; return take }

func rows(like tree.Row, words ...string) []tree.Row {
	made := make([]tree.Row, len(words))
	for i, word := range words {
		made[i] = like
		made[i].Word = word
	}
	return made
}

// Table gives every word of the language, as docs/structure.md lists them.
func Table() []tree.Row {
	name, value, braces := tree.Take{Part: tree.AName}, tree.Take{Part: tree.AValue}, tree.Take{Part: tree.Braces}
	table := []tree.Row{
		{Word: "function", Takes: []tree.Take{name, rest(fixed("gives")), value}, Under: tree.Perhaps},
		{Word: "role", Takes: []tree.Take{name, fixed("from"), value, fixed("take"), name}},
		{Word: "from", Takes: []tree.Take{name, fixed("take"), braces}},
		{Word: "use", Takes: []tree.Take{name, fixed("for"), {Part: tree.Items}}},
		{Word: "test", Takes: take(tree.AText), Under: tree.Something},
		{Word: "gives", Takes: take(tree.AnItem)},
		{Word: "if", Takes: take(tree.Parens), Under: tree.OrReturn},
		{Word: "for", Takes: take(tree.Parens), Under: tree.Something},
		{Word: "notify", Takes: []tree.Take{value, fixed("about"), braces}},
		{Word: "expect", Takes: take(tree.AValue), Under: tree.Perhaps},
		{Word: "given", Takes: take(tree.Items)},
		{Word: "limit", Stand: tree.Behind, Takes: take(tree.Amount)},
		{Word: "newest", Stand: tree.Behind},
	}
	for _, group := range [][]tree.Row{
		rows(tree.Row{Takes: take(tree.AName), Under: tree.Something}, "table", "query", "procedure", "change"),
		rows(tree.Row{Takes: take(tree.AName)}, "enum", "caller"),
		rows(tree.Row{Under: tree.Something}, "can", "always", "together"),
		rows(tree.Row{Takes: take(tree.AValue)}, "const", "save", "saveOnce", "remove", "return", "log"),
		rows(tree.Row{Stand: tree.Before, Takes: take(tree.AName)}, "read", "list", "stream", "count", "new", "partOf", "optional", "private", "address", "copyFiles", "in", "edits", "removes", "adds", "sends"),
		rows(tree.Row{Stand: tree.Before, Takes: take(tree.Literal)}, "Refused", "AlreadyDone"),
		rows(tree.Row{Stand: tree.Behind, Takes: take(tree.Braces)}, "where", "with", "pick"),
		rows(tree.Row{Stand: tree.Between, Binds: 5}, "*", "/", "%"),
		rows(tree.Row{Stand: tree.Between, Binds: 6, Apart: true}, "+"),
		rows(tree.Row{Stand: tree.Between, Binds: 6}, "-"),
		rows(tree.Row{Stand: tree.Between, Binds: 7, Chain: tree.Never}, "to", "asks"),
		rows(tree.Row{Stand: tree.Between, Binds: 7, Chain: tree.Never, Calls: true}, "each"),
		rows(tree.Row{Stand: tree.Between, Binds: 8, Chain: tree.Never}, "==", "!=", "<", "<=", ">", ">=", "in"),
		rows(tree.Row{Stand: tree.Between, Binds: 9, Chain: tree.OnlyAlike}, "&&", "||"),
		rows(tree.Row{Stand: tree.Between, Binds: 10, Chain: tree.Never}, "of"),
		rows(tree.Row{Stand: tree.Between, Binds: 11, Chain: tree.Never}, "="),
	} {
		table = append(table, group...)
	}
	return table
}

// Print is the one word that only the REPL has.
func Print() tree.Row { return tree.Row{Word: "print", Takes: take(tree.AValue)} }
