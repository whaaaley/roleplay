# How the language is built

This says how few things all of the language is written with, and which parts read, check and run it.

## The constructs

Everything is made of five constructs. They are put together from names, numbers, texts in quotes and comments.

| Construct | What it looks like | Examples |
| --- | --- | --- |
| **Phrase** | a word of the language, and what belongs to it | `save made`, `const found = …`, `read Note where { id } pick { id }` |
| **Label** | a name, a colon, and what it stands for | `fails: "Failed to save."`, `title: text(1 to 256)`, `{ title: newTitle }`, `edit(title): owner` |
| **Brackets** | several things with commas between them, and a sign around them | `{ id, title }`, `(1 to 256)`, `[ana.id, dan.id]` |
| **Symbol** | two values with a sign between them | `a + b`, `found == Nothing`, `owner && member` |
| **Block** | lines two spaces further in, under the line they belong to | what stands under `table`, `if`, `test` |

```lang
procedure updateNote(id: Note.id, newTitle: Note.title)
  fails: "Failed to save the note."
  only: edits Note where { id }

  const found = read Note where { id } pick { id, title }
  if (found == Nothing) return NotFound

  save found with { title: newTitle }
  return Done
```

The first line is a phrase with brackets, and in them are labels. The two below it are labels, and one holds a phrase. Then come phrases. All that is further in is one block, and `found == Nothing` is a symbol.

### What each one is used for again

- **A label is always the same thing,** wherever it stands: a line under a table, a parameter in parentheses, a field in braces, a line such as `fails:` and a right under `can`. In front of the colon stands a name, sometimes with parentheses: `edit(title)`.
- **All three brackets are read alike.** Each holds things with commas between them, and each of these is a label or something that is read like a value: a bare name such as `member`, a name with brackets such as `Bookmark { title, url }`, a phrase, or two of them with a symbol. *Read like a value* is about its shape alone. Whether `{ member }` names a caller, a field or something that gets worked out is for the checker to know, from the phrase it stands in. What the sign says is what they are for: `{ }` holds fields and names, `( )` what goes into something, `[ ]` a list or how long one is. Brackets can stand alone, or right behind a name: `editor(team)`, `sender { name }`, `User.id[1 to 50]`.
- **Without brackets, commas work the same way up to the end of the line:** `read: owner, editor(team)`, `given article: Bookmark, asker: User`, `use d1 for read, list`.

#### Behind a colon

- **What stands behind a colon is again such a row.** `reads: Bookmark, Capture` has two names there, and `read: owner, editor(team)` two people. What is more than a name gets a line of its own: a single promise stands behind `only:`, two or more in a block below it with one in each line, and `gives` begins a line for each thing a query gives. Where a comma ends what a label stands for depends on where the label is. One that begins a line takes all that stands behind it, up to the end of the line. One inside brackets, behind another label or in a `given` ends at the next comma. A comma inside brackets always belongs to these brackets. So in `total(items: { price: number(0 to 9), amount: number(1 to 9) }[0 to 100])` there is one parameter, and its type goes up to the last `]`.
- **A type is read like a value.** `text(1 to 256)` looks like `start(name, 1)`, and `optional Team` like `address files`. That it is a type follows from where it stands, and only the checker needs to know.
- **`if`, `for`, `sum` and `every` need nothing of their own.** Behind each stand brackets. `item of items` is two values with `of` between them, like `1 to 10`.

### What belongs together

The table of words says for each symbol how tightly it binds and how several of them in a row go together. The reader only follows it. From the tightest to the loosest:

| | What | Several in a row |
| --- | --- | --- |
| 1 | a dot, and brackets right behind a name or behind other brackets | from left to right |
| 2 | a word before a value: `read`, `new`, `address` | the inner one first |
| 3 | a word behind a value: `where`, `with`, `pick`, `limit`, `newest` | from left to right |
| 4 | `!`, and a minus before a single value | the inner one first |
| 5 | `*`, `/`, `%` | from left to right |
| 6 | `+`, `-` | from left to right |
| 7 | `to`, `asks`, `each` between two values | not allowed |
| 8 | `==`, `!=`, `<`, `<=`, `>`, `>=`, `in` | not allowed |
| 9 | `&&`, `\|\|` | the same one from left to right. Both together need parentheses |
| 10 | `of` | not allowed |
| 11 | `=` | not allowed |

So `"Hello " + name + "!"` is `("Hello " + name) + "!"`, and `9 - 3 - 2` is 4. A `+` beside a word from line 3 needs parentheses, as [functions.md](functions.md#numbers) says. That is written in the table too.

#### What a word behind a value takes

**What a word behind a value takes ends as early as it can.** `where`, `with` and `pick` take one pair of braces. `limit` takes one number, name or pair of parentheses, with its dots and brackets, and no further word: `limit 100`, `limit page.size`, `limit (count + 1)`. So each one is about all that stands left of it. It is the same with brackets: in `{ price: number(0 to 9) }[0 to 100]` the `[0 to 100]` is about the whole braces before it, and in `User.id[1 to 50]` about `User.id`. The reader only puts them together. That it is a list of so many is for the checker to know:

```
list Share where { receiver: me } newest limit 100 pick { message, readAt }

pick { message, readAt }
└ limit 100
  └ newest
    └ where { receiver: me }
      └ list Share
```

`limit 100 pick { … }` can't be read as a limit of `100 pick { … }`.

## Every word

A word is no part of the reader. It is a row in one table, which says where the word can stand and what belongs to it. Words with the same row are read in the same way. In the table, *name* is a name with or without brackets behind it, and *value* is anything that can be worked out.

**At the beginning of a line:**

| What belongs to them | Words |
| --- | --- |
| Name, block | `table`, `query`, `procedure` |
| Name with one label in parentheses, block | `change` |
| Name, then `gives` and a type where it needs one, block unless written by hand | `function` |
| Name with braces | `enum`, `caller` |
| Name, `from` value, `take` name | `role` |
| Name, `take` braces | `from` |
| Name, `for` several names | `use` |
| Text, block | `test` |
| Block | `can`, `always`, `together` |
| A label with a type, once for each thing | `gives` in a query |
| A type | `gives` behind a function, on its first line |
| Parentheses, block, or a single `return` on the same line | `if` |
| Parentheses, block | `for` |
| A value, which is a name, `=` and what it stands for | `const` |
| Value | `save`, `saveOnce`, `remove`, `return`, `log` |
| Value, `about` braces | `notify` |
| Value, and a block behind `someone` `asks` | `expect` |
| Several things with commas. Each is a label or a value | `given` |

### Before, behind and between values

**Before a value:**

| What belongs to them | Words |
| --- | --- |
| The name of a table | `read`, `list`, `stream`, `count`, `new`, `partOf` |
| A type | `optional`, `private` |
| Value | `address`, `copyFiles` |
| Value | `in`, inside `where` |
| The name of a table | `edits`, `removes`, `adds` |
| Name with braces | `sends` |
| A text or a list, where there is one | `Refused`, `AlreadyDone` |

**Behind a value:**

| What belongs to them | Words |
| --- | --- |
| Braces | `where`, `with`, `pick` |
| A number, a name with its dots and brackets, or anything in parentheses | `limit` |
| Nothing | `newest` |

`=` and `!` are symbols like the others. So `given now = "2030-02-01"` and `given !copyFiles` are each a `given` with one symbol in it. That `=` may stand only there and behind `const` is for the checker to hold.

**Between two values:** `to`, `of`, `in`, `asks`, `each` in `20 each hour`, and all symbols. In a right, `role to TeamRole.reader` is read like `1 to 10`.

### Names

**In front of a colon.** To the reader these are names like any other. The checker knows them: `who`, `fails`, `atMost`, `only`, `reads`, `loses` and `keeps` in a `change`, and the rights `read`, `add`, `edit`, `remove`, `attach`.

**Read as names,** since nothing special belongs to them. They mean something only to the checker:

- types: `text`, `number`, `boolean`, `time`, `file`, `secret`, `User`
- values: `me`, `now`, `newSecret`, `Nothing`, `true`, `false`, `Done`, `NotFound`, `SignedOut`, `Worked`, `again`, `visitor`, `holder`, `minute`, `hour`, `day`
- functions that are there already: `sum`, `each`, `every`, `first`, `rest`, `length`, `start`, `asText`
- parts of a list: `rows`, `next`, and what one asks a list with: `after`, `steps`
- a line in a table: `unique`

### A word as a name

**A word can also be the name of a field or a parameter,** as in `role: role` or `{ team, user, role }`. The reader finds out in this order:

1. At each place where a label may stand, it looks for a whole one first. That is the beginning of a line, and the beginning of each thing between commas: inside brackets, behind a label that begins a line, and behind a word that takes several things, such as `given`. It looks for a name, perhaps with one pair of parentheses, and then a colon. If that is there, it is a label, whatever the name is. So `read(name): self(id)` and `count: count Share` begin with labels.
2. If not, and what comes next could belong to the word, it is the word: `read Note where { id }`.
3. If a comma, a closing bracket, a dot, a symbol or the end of the line comes next, it is a name.

A label ends the search at its closing parenthesis, so the reader never has to guess and go back further than that. The first tests of the reader are `read(name): owner` beside `read Note where { id }`, and `role: role` beside a line with `role editor(…)`.

### Call and cache

`call` and `cache` have two places that are settled. Behind `use kv for`, `cache` is a bare name like the others there. And a test can say what a query or another Worker gives, with `given myUsage() = { bookmarks: 3 }` or `given !myUsage()`: a value with `=` and a second one, or `!` and a value. How the two are written inside a procedure stands in no doc yet. Whatever it is, it has to be one of the rows above. `print`, which only the REPL has, would be a row like `log`. `stream` is read like `list`. The words of the [sketch for screens](frontend.md#the-sketch) are left out, since that sketch isn't decided.

### How this was tried

A throwaway script with these five constructs and this table read the examples in docs/, about 1,100 lines, on December 31. That was before tables got capitals, promises their own lines and `gives` its place in a query. Each line came out, and each block stood under a word that has one, apart from two lines. One was `gives:` in a query as it was then, with several labels behind it. That form is gone. The other belongs to the sketch for screens. The script lies outside the project and becomes no part of it. It shows that the lines can be read. It doesn't show that each is read as it is meant.

## What was made simpler

Three things were written in a way nothing else was, or were missing. All three are decided.

| Where | Before | Now | What it saves |
| --- | --- | --- | --- |
| A tool that fails, in a test | a word behind its name | `given !copyFiles` | a second meaning of `fails`. `!` already stands before a check that doesn't pass |
| Several new rows | a number before the table | `adds Share where { … } limit 50` | the only number right before a name. Without a limit it is one row |
| A test of a function | only through a procedure that uses it | `expect largest([3, 9]) == 9`, without any `asks` in the test | a procedure that is there for a test alone |

The `limit` behind `adds` is about this one line under `only`: at most so many new rows of this table. It has nothing to do with the limit of a `list`.

One exception stays: the `return` on the same line as its `if`. It stands in almost every procedure.

## The modules

Each stands in a folder of its own in `src/`, and knows only those named in its row. All but the engine are in one small program, and `main` puts them together. That program is what the other docs call the compiler: it turns text into data, and refuses what isn't right.

| Module | In goes | Out comes | Knows |
| --- | --- | --- | --- |
| tree | | the types all others share: how a file looks once it is read, and what a row in the table of words holds | nothing |
| words | | the table of words | tree |
| reader | the text of a file, and a table of words | a tree, or a mistake with its line | tree |
| program | | how a checked program looks: each name, type, limit and right is known, and each thing it wants from outside is named. | nothing |
| packed | a checked program | the numbers of its [file](file.md), or what in it the engine doesn't know yet, and its tests about every case for Lean | program |
| checker | the trees of all files, and what the tools promise | a checked program, or mistakes | tree, program |
| needed | a checked program | the tests it has to have, and which of them nothing has shown yet | program |

### From a checked program on

| Module | In goes | Out comes | Knows |
| --- | --- | --- | --- |
| breaks | a checked program | small ways to break it, each with a way to mend it again | program, needed |
| runner | a checked program, and the tools | what it does, step by step. It also makes up the cases for a test about every case | program, needed |
| files | the names of files and folders | the tests of the programs in them: passed, failed or missing, and the breaks that none of them notices. Or a file for the engine | all above but repl |
| repl | what is typed | what comes out | all above but files |
| engine | the file of a checked program, a request, and what the tools answered | what it wants from the tools next, or the answer | nothing. It is one WebAssembly file, in `engine/` |

```
text -> reader -> checker -> program -> runner   runs it here, for the REPL and the tests
          ^          ^                -> engine   runs it online, proven once for every program
        words      tools
```

### What they don't know of each other

- **The reader knows no word.** A row in the table says all it needs: where the word stands, what belongs to it and where that ends, how tightly it binds, how several in a row go together, and whether a block follows, may follow, or is a `return` on the same line. The type of such a row belongs to `tree`, so `words` and `reader` don't know each other. A word that is written like one we have takes a row and nothing in the reader.

- **A program is data.** What comes out of the checker is a file that says which tables, rights and procedures there are, and each step of a procedure. No WebAssembly is made for it. A new version of an app is a new file, and the engine stays as it is.

- **The runner and the engine get the same checked program,** and nothing before them knows which one it is for. The engine gets it as a [file](file.md). The runner takes it as it is, since it is in the same program as the checker.

### The engine

One small program in WebAssembly runs every app. It is written by hand, as both [trials](trial.md) were, and Lean reads the file itself.

- **It is proven once, for every program.** Lean says what each word means, as a function that takes a program as data. The proof says: whatever program passed the check below, whatever is asked and whatever the tools answer, the engine does what Lean says this program means.

  A second proof says that each such program keeps [the promises of the language](backend.md#what-is-proven-once-for-every-program). The small part in `proofs/` already has that second form.

- **A check in Lean stands before it.** It looks at the file: does each name exist, does each step fit its types and limits, does each function get smaller, is each right one of the table's.

  It runs when the app is built, and an app whose file doesn't pass isn't built. So a mistake of the checker in Go that breaks one of these is found.

- **What belongs to one app is still proven for that app:** what stands under `only` and `always`, and its tests about every case. Lean reads the same file for it that the engine runs, so there is no second version that could say something else. It needs the meaning of the program alone, and no longer its WebAssembly.

#### The tools, and what comes later

- **The tools need no code for each app either.** The engine says what it wants, such as this row with these fields, and the glue carries it out for any table. In the first trial, both mistakes that would have let somebody write without the right were in hooks written for that one procedure.

- **It grows with the pieces.** Each piece teaches it some words, and its proof covers all programs made of the words so far.

**What it costs.** [Piece 9](pieces.md#piece-9-the-engine-and-its-proof) found out both with the smallest program there is. The proof could be done, and it is about four times as long as that of a single procedure.

A request takes about 4 microseconds more than with WebAssembly made for one procedure, which is little beside a database. [file.md](file.md) has the numbers, and how a program looks as data. If the engine turns out too slow with more words, a compiler that makes WebAssembly for each app can take its place. It would get the same file.

**What stays trusted:** that the checker understood the text as it is meant. A mistake there is in the file, and then the engine and the proofs both have it.

The tests of the program find such things, and the runner and the engine have to come out the same in all of them. Lean itself, the decoder that reads the WebAssembly, and the machine that runs it are trusted, and the hooks are tested, as before.

### The tools underneath

A program reaches outside only through words such as `read`, `save` or `notify`. For each of them there is a promise, in the dictionary, and a tool that keeps it, named with `use`. This is the layer. It is no module of the language, and stands in a repository of its own, [backstory](https://github.com/whaaaley/backstory), with a folder for each tool. What stands here is the interface: `engine/hooks/interface.ts` says what the engine's driver asks of a tool that keeps rows, and what the tool promises. `engine/tests/promises.ts` tries each promise on any tool. Two keep them so far, rows in memory here and D1 in backstory, and 34 tools with one fault each are all noticed.

- **The checker gets a list of what each tool promises,** and not the tool. With it, it sees that each word has a tool, and that the tools for reading and writing work on the same database.

- **Whoever runs a program gets the tools through one interface:** the program says what it wants, a tool answers, and the program goes on. The runner keeps everything in memory, for tests and the REPL.

  The engine gets hooks, in its own tests here to rows in memory, and in backstory to D1. In both places the runner has to come to the same answer and the same rows. Messages are compared too once the engine knows `notify`.

#### Glue over what exists

- **The layer is glue over what is there already,** and builds nothing that exists: Drizzle for reading and writing, Drizzle Kit for changing tables, tRPC for requests and streams, Zod for what comes in, Better Auth for registering and signing in, and D1, R2, KV and Queues of Cloudflare below them.

- **A tool can be swapped, and the program stays as it is.** Its proofs stay too, since they rest on the promises and not on the tool. Only the line with `use` names another one. Each promise has tests, the same for every tool, and a new one is let in once it passes them. If it promises less than a program needs, that program doesn't compile with it.

#### Files, and the tool for each word

**A program is a file** whose name ends in `.roleplay`. `roleplay test <files, folders>` checks each one and runs its tests. What stands in it can have any order, so a table can point to one further down. What is different from the REPL:

- Each word and each check needs a tool, from a line such as `use memory for read, list`. No word has two, and one for a check that no caller is made of is refused, since that is most likely a slip of the pen.
- A program that asks who somebody is says what `signedIn` means, as in `caller signedIn { knownUser }`. In the REPL it is there from the start.
- Every tool lives in memory, whatever its name. In a test the clock stands still at January 1, 2030.

#### What only the REPL has

**What only the REPL has** are these. `print` takes any value. It is a new word, so the REPL adds a row for it to the table it hands to the reader. `1 to 10` as a list needs no row: `to` is read there as in `number(1 to 10)`, everywhere the same. The checker decides what it may be. It lets `print` and a list made with `to` through only when told that it works for the REPL, so such a program never gets as far as the engine. Further:

- A value alone on a line is shown.

- A name can get a new value in a later entry, never in the same one. A table made anew takes its rows, its names and the procedures that use it with it, and can't be made anew while another table points to it.

- A function can be written anew as well. What was checked against the older one, such as a procedure that uses it, is gone then and has to be typed again.

- `1 to 10` stands behind `for`, `sum`, `each` and `every`, and nowhere else.

- Calls can stand 10,000 deep inside each other. One that hands on the `rest` of its list keeps each of these lists until it is done, so it reaches 100 MB at a list of about 1,400 numbers.

#### How much one entry can do

- `const`, `new`, `save`, `read`, `list`, `count`, `remove`, `asks` and `expect` can be typed outside of a test, and ask for no right there, as in a test. A `test` begins with no rows and leaves none behind.

- One entry has at most 500 lines and 65,536 bytes, and a line typed by hand 4,096 letters. A longer one can be pasted, but nothing typed into it any more.

  The letter U+10FFFF, which Unicode keeps for programs, can't be typed, since the REPL needs it for itself. A longer one is dropped, with all that is pasted behind it, or what follows in a file.

- One entry does a limited amount of work, about a second of it. At most 100,000 rows fit in, and rows and names together take 100 MB at most, counted rather too high than too low, and tables and procedures 10 MB. A set has at most 1,000 fields, with those of the sets inside it.

  A loop that goes on for longer is stopped, and the message names its line. That is no answer to a caller: all of it ends, a test included, and the message is for whoever runs it. Every row gone through counts as work, whoever may read it, but not what stands in a field that they may not.

#### Rows in the REPL

- A `save` behind a `with` is refused when the row has changed since it was read, since it would bring the old values back. In a procedure this can't happen.
- `expect someone asks` typed outside of a test leaves the rows as they were. The lines about each who got `Worked` need a `test`.
- `User` is there from the start, with a `name` of 1 to 60 characters that whoever is signed in may read. A `table User` of one's own takes its place.

#### What the runner does until later

**What the runner does until later pieces do it better.** A function by hand is refused, and so is a test about every case, so that a limit such as the one of `product` can't be shown yet. The `where` behind `only:` is held against each write while it runs, and isn't proven. A row whose `unique` is broken ends the procedure with its `fails` text at once, since nothing else runs at the same time. `always` is held against each row when it is saved, and what a procedure saves isn't proven to keep it. Where it doesn't, the run stops and names the line. A field that the table works out is refused. So nothing gives out the address of a link yet, and only a test can hand its secret on. `asker.id in editor(…)` in a test is refused too, until there are tests about every case. What is private can't be stored in a field that isn't, and a return has to name it. That it gets into no log and no message comes with those words. A test about a function alone has to compare what it gives already. `notify`, roles, and fields behind `remove` and `attach` are refused as not working yet.

#### How a new word gets in

**How a new word gets in.** Its contract goes into the [dictionary](dictionary.md), its row into `words`, and what it means into the checker, the runner, Lean and the engine. A word that would need a change in the reader is a sign that it should be written in another way.

A formatter and colors for an editor can use the tree too. They come when somebody needs them.

### What each is written in

- **Go** for all of these but the engine. Our other tools are in Go, it makes one program without anything to install, and it is quick to build and test. That these parts are right isn't proven. The file they make is checked by Lean, for each program.

- **WebAssembly, by hand,** for the engine. It is the form that runs, so nothing between it and the proof has to be trusted.

- **Lean** for what a program means, for the check of its file and for the proof of the engine, in `proofs/`.

- **TypeScript** for the hooks to Cloudflare, in backstory.

- **Not in roleplay itself.** A compiler takes texts apart and builds trees, and that is programming of the kind the language [isn't for](backend.md#what-it-is-for).

## What was looked at and left out

- **A grammar file and a tool that makes the parser from it.** That is one more language to learn. With five constructs, the table of words is the grammar.

- **One function in the reader for each kind of line.** That is how a parser usually grows. Each new word would then be new code, and brackets would be read in many places.

- **Fewer than five.** A label could be a symbol with a colon between two values. But the name in front of it isn't a value that gets worked out, and both the checker and a reader of the code would have to tell them apart again.

  A block could be brackets without a sign. But it holds lines, and the lines have no commas.

### Other ways to run a program

- **WebAssembly made for each program.** That was the plan until December 31. Each app, and each change to one, would then have needed a new proof that its WebAssembly does what the program says. With the engine that proof is made once.

- **Only data, without a language on top.** The data could be written by hand, as a configuration. That was tried in an earlier draft and was harder to read. And it needs `if`, comparisons and math all the same, so it would be a language again.

- **The runner alone, without an engine.** Go can't be proven the way WebAssembly can here. The runner stays, since it is quick to change while the language is still tried out. Later it is what the engine gets compared with.

- **The engine written in Lean,** and turned into WebAssembly by Lean's own compiler. Then that compiler and what it brings along would have to be trusted, and whether the result runs in a Worker hasn't been looked at.
