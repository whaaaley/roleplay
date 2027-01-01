# The file of a program

`roleplay build` checks a program and writes it to one file. The [engine](structure.md#the-engine) runs that file, and Lean checks the same file before an app is built.

```sh
go build -o build/roleplay .
build/roleplay build testdata/engine/notes build/notes.rpb
```

A program ends in `.rp`, the file made of it in `.rpb`, and the one with its tests in `.rpt`.

`roleplay build` doesn't run the tests of the program. `roleplay test` does that.

## What it can hold so far

Only what [piece 9](pieces.md#piece-9-the-engine-and-its-proof) names: a procedure that begins with one `read` by an id, `if (found == Nothing) return NotFound`, `with`, one `save`, and a `return` with `NotFound` or a `pick`. The fields of its table are texts and rows, each of them `optional` or not. A `with` sets only texts, only to inputs, and no field that an earlier `with` has set already.

All else is refused with the reason, such as "go: the engine doesn't know atMost yet". Nothing is left out without a word, but for three things:

- **Tables that no procedure reads** have only their name in the file, and which of their fields hold a person.
- **The rights `add`, `remove` and `attach`** aren't in it, since no word in it could use them.
- **Tests and tools** aren't in it. Those about every case can go to [a file of their own](#the-file-of-the-tests). The `use` lines are for the glue, and that is [piece 11](pieces.md#piece-11-the-glue-for-one-procedure).

## How it is laid out

The file is a row of whole numbers of 32 bits, the smallest byte first. It is read from front to back. A file has at most 262,144 numbers, which is 1 MiB. `roleplay build`, Lean and the glue each refuse a larger one.

- **A list** is how many there are, and then each of them.
- **A text** is a list of its characters, each as its number in Unicode.
- **A place** counts from 0. Field 0 of each table is its `id`.

| Part | What stands there |
| --- | --- |
| file | the version of this layout, which is 2, the list of all names of tables, for each of them the list of its fields that hold a person, the list of tables, the list of procedures that read a row, the list of [calculations](#calculations), the list of functions, the list of all their steps |
| table | the place of its name, the list of its fields, the list of its facts, a list with the rights to read each field, a list with the rights to edit each field |
| field or input | its name, 1 if it is `optional` and else 0, and then 0 with the shortest and longest length of a text, or 1 with the place of a table's name and a 0 |
| fact | what it is, the place of a field, a name |
| procedure | its name, the text of `fails`, the list of its inputs, the place of its table, which input is the id, 0 or one more than the input that `only` names, the list of fields behind `pick`, its lines, its code |

### Facts and rights

A fact is a question about one row and the person who asks. There are three kinds:

| Number | In the program | The question |
| --- | --- | --- |
| 0 | `owner` | Does this field hold them? |
| 1 | `team.owner` | Does the row behind this field have them in the field with this name? |
| 2 | `reader(team)`, `editor(team)` | Have they the role with this name in the row behind this field? |

The rights of a field are one number, in which each bit stands for a fact. Bit 0 is the first fact of the table. One of them is enough. So a table has at most 32 facts, and the glue answers all of them in one number as well.

How a role is found isn't in the file. The glue knows one way: `reader` and `editor` of a `Team`, from `TeamMember where { team: t, role: TeamRole.reader } take user`. A role that is declared in any other way is refused by `roleplay build`. Roles in general come with [piece 15](pieces.md).

Whoever may read any field of a row may read its `id`.

### Lines

The lines are the program as it was written, for Lean. Row 0 is the one that was read, and each `with` makes the next one.

| First number | The line | What follows |
| --- | --- | --- |
| 0 | `if (found == Nothing) return NotFound` | the next line |
| 1 | `const updated = found with { … }` | the row, a list of a field and an input each, the next line |
| 2 | `save updated`, with the `return` behind it | the row, the answer |
| 3 | `return` | the answer |

An answer is 0 for `NotFound`, or 1 with a row and the list of fields. `save found with { … }` is written as a `with` and a `save`.

### Code

The code says the same for the engine, with no name to look up. It begins with the list of rights to read the fields behind `pick`. Then comes:

| First number | What the engine does | What follows |
| --- | --- | --- |
| 1 | gives `NotFound` if there is no row they may read | the next one |
| 2 | asks for the save if the rights are there, and else gives `Refused` | a list of the rights to edit, the field and the input each, and behind it a 0 or a 3 for the answer |
| 3 | answers | a list of a field and where it comes from each: 0 is the row, and from 1 on an input |
| 0 | gives `NotFound` | nothing |

The engine never looks at a value. It says where in the file the list stands, and the glue takes the values.

### Calculations

A procedure with `who: anyone` touches no table, so all it does is work something out. The functions it calls have a list of their own, and all steps stand in one list at the end.

Lean makes the steps from the [lines](#lines-of-a-calculation) and wants the same numbers. Then it looks at [each value](#what-fits-in-a-calculation) in them.

| Part | What stands there |
| --- | --- |
| calculation | the text of `fails`, and then the same as for a function |
| function | its name, the list of what goes in with a name and a shape each, the shape of what comes out, how many names it has, how many numbers its cases and lines take, its cases, its lines, the byte where its steps begin |
| cases of a function | the list of what comes out for each number that can go in, two numbers each. It is empty unless [a test](functions.md#what-it-cant-see) says it |
| shape | 1 if it is `optional` and else 0, and then what it is |
| steps of one function | how many values go in, how many names it has with these, the steps |

A function stands behind all those it calls. So none can call each other in a circle.

#### Shapes

The fields of a set stand in the order of their names, however the program writes them. A whole number that can be below zero takes two numbers, the lower half first.

| Number | What it is | What follows |
| --- | --- | --- |
| 0 | a text | its shortest and longest length |
| 2 | a number | the smallest and the largest, two numbers each |
| 3 | `true` or `false` | nothing |
| 4 | a value of an `enum` | the list of their names |
| 5 | a list | the fewest and the most items, and the shape of one |
| 6 | a set of fields | a list of names with a shape each |

#### Lines of a calculation

A line is 0 with a name and its value, 1 with a condition and the list of lines below it, or 2 with the value that `return` gives. A value is one of these:

| Number | What it is | What follows |
| --- | --- | --- |
| 0, 1, 2 | a fixed value, a fixed text, a name | its two halves, the text, which name |
| 3 | made of one value | the number of its step, the value |
| 4 | made of two values | the number of its step, both values. 24 puts two lists together |
| 5 | one part of a list or a set | which one, the value |
| 6 | a call | which function, the list of what goes in |
| 7 | a list or a set | the list of its parts |
| 8 | a value with a name for it | the name, its value, and the one that uses it |
| 9 | a loop that keeps items | three names, the list, the list of conditions, what becomes of an item |
| 10, 11 | a loop that adds up, and one that looks for an item | two names, the list, what is worked out for an item |
| 12 | `&&`, with the right side worked out only where the left one is true | both sides |

#### Values

While it is worked with, each value is one number of 64 bits. A number is itself, `true` is 1 and `false` is 0, and a value of an `enum` is its place. `Nothing` is the smallest number there is, which no number of the language gets near.

A text, a list and a set say how many parts they have in the upper half, and where these stand in the lower one. So `rest` and `limit` make a new number and copy nothing.

#### Steps

The steps work on a stack. Each takes its values from the top and puts there what comes out. How far to go is counted in bytes, from behind the step.

| Number | What it does | What follows |
| --- | --- | --- |
| 0 | a fixed value | its two halves |
| 1, 2 | takes the value of a name, or gives it one | which name |
| 3, 4 | goes on somewhere else, always or only on `false` | how far |
| 5 | a fixed text | the text |
| 6 | calls a function | the byte where its steps begin |
| 7 | goes back with the value | how many names there are |
| 8 | makes a list of so many values | nothing |
| 9, 10 | `!`, and how many parts there are | nothing |
| 11 | one part of a list or a set | which one |

##### Signs and words

Each of the others stands for one sign or word:

| Number | Sign or word |
| --- | --- |
| 12, 13 | `rest`, `asText` |
| 14 to 18 | `+`, `-`, `*`, `/`, `%` for numbers |
| 19, 20 | the same number, `<` |
| 21 | `limit`, of a list or a text |
| 22 | the same text |
| 23 | `+` for texts and lists, with 1 behind it for a text and 2 for a list |

Everything else is made of these. `each`, `sum`, `every`, `where` and `in` are loops, and `a > b` is `b < a`. `&&` goes past its right side when the left one is false, and `a || b` is `!(!a && !b)`.

#### When it takes too much

The engine never calls itself, so a function that calls itself can't use up a stack it doesn't see. It counts its steps and looks at its room before each of them. When either is used up it says so, and the procedure answers `Failed`. The runner has limits of its own, and both don't stop at the same point.

### The file of the tests

`roleplay build testdata/proven/bookmarks.rp build/it.rpb build/it.rpt` writes the tests about every case to a second file, for Lean. The engine has no use for them.

It is laid out like the first one: its version, which is 1, the whole first file as a list of numbers, and the list of tests. Lean takes the tests only together with that same file. `roleplay build` never writes one file over the other, or over the program's own text.

| Part | What stands there |
| --- | --- |
| test | 0, its title, the place of the procedure, the list of what each input gets, the list of its `expect` lines. Or 1, its title, and why it can't be written down yet |
| line with `expect` | the list of the conditions of every `if` around it, and what it says |
| value | 0 for `Nothing`, 1 with a text, 2 for `asker.id`, 3 with the name of a field of the row, 4 with the place of a value that `given` names |
| condition | 0 for two equal values, 1 for the opposite of one, 2 for both of two, 3 for one of two |
| what it says | 0 for an answer with these fields, each a name and a value, 1 `NotFound`, 2 `Refused`, 3 `Worked`, 4 not `Worked`, 5 for the stored row with these fields changed |

[proof.md](proof.md#tests-about-every-case-proven) says what is done with it.

## What Lean checks

`proofs/Check.lean` reads the file, writes what it read once more, and wants the same numbers. So how it reads needs no trust: whatever it understood is exactly what stands there, and the code fits the lines.

Then it looks whether each name and each place exists, each input fits the field it goes into, each right is about a fact of the table, each `team.owner` goes through a field that holds a person there, each role is one that the glue can find, nobody uses a row before it was held against `Nothing`, and each `save` is the row that `only` names. Two names of tables, or of fields in one table, have to differ in more than a capital. Each name is a letter with letters and digits behind it, as in the language. No table can be called `Request`.

These rules about names and the limits below belong to the file, and hold for every tool, also for rows in memory. They are about the shape of a program: its names, and how many fields, facts and values it has. So a program that passes has a shape that D1 takes, the strictest database we know so far:

- **Names:** many databases take `title` and `Title` for the same.
- **`Request`:** each tool has to keep the numbers of the requests in the same step as the save, and in most databases that is a table of its own.
- **Limits:** a database takes only so many columns in a table and so many values in one statement.

### What fits in a calculation

Lean works out the limits of each value once more, from what stands in the file. It refuses the file when one of these isn't so:

- **What goes in fits,** into each function that is called and each step.
- **Nothing goes wrong on the way:** no division by zero, no first item of an empty list, no number past what one can hold.
- **What comes out fits** what the function says it gives.
- **It ends.** A function calls only those in front of it, or itself with less than it got.
- **The cases are right,** each by itself, and they are all there are.

What an `if` rules out is known below it, as in the program. `proofs/Roleplay/Fits.lean` is the whole check. It goes at most 2000 deep into a value, and refuses one that goes deeper.

### Limits

They promise no more than that. A tool that takes less has to say so itself and refuse the program, and a database may still turn down a single save, such as one with a row that is too big for it. `roleplay build` refuses what is above these limits, with the reason:

| What | At most |
| --- | --- |
| fields of a table, with its `id` | 100 |
| fields behind `pick` | 32 |
| fields that all `with` of a procedure set | 32 |
| facts of a table | 32 |
| letters of a name | 64 |

A test saves through a procedure that is at all of these limits but the first. How big a row gets isn't checked: D1 stores no row or text of more than 2 MB, and then the save fails and the answer isn't known. No field can be set that a right rests on.

### Broken files

`proofs/Refused.lean` has 48 functions that the checker refuses, most of them from the tests of the runner. They are written into a file all the same, and Lean refuses each. Beside each stands one that is right and differs as little as possible, and that passes.

Some mistakes can't be seen in a file. `true` is the number 1 there, so Lean can't tell a number from a yes or no. Such a mistake is found by the checker alone, and what Lean proves holds all the same.

`proofs/Broken.lean` breaks the files of three programs in 44 ways each, and all of them are refused. Where a limit is the reason, the same file passes with one less. It also changes each number by itself. What the engine runs stands in the file twice, as lines and as code, so none of these changes goes unnoticed there.

The names, types, limits and facts stand there once, and the glue uses them. About a quarter of the changed numbers make another program that is right as well, such as one about a table with another name. Lean can't know that it isn't the one that was meant. So `scripts/engine` builds each file once more from the program and compares the two, byte by byte. It does so for each program in `testdata/engine`.

## What is proven

The statements stand in `engine/proofs/Engine/Theorems.lean`, and they are about every file that passes the check.

- **`does_what_the_program_says`** is about one call of `found`, after the row was read. It needs four things: the file stands in the memory, the call gets the place where the code of the procedure begins, the input for the id is the id of a row, and the hook kept its promise `Brings` about that same row and person. Then the call ends, never traps and leaves the memory as it was. And its decision, carried out as `carryOut` in Lean says, gives the same answer as the program and leaves the same rows behind. That holds for everything stored, everyone who is signed in, and every value of the other inputs. What the lines mean is the same `Proc` as in [proof.md](proof.md). It is about rows and answers in Lean. That the TypeScript and the database do the same is tested, not proven.
- **`a_save_is_what_the_program_says_then`**: a save comes later than the read. It is about `StillSo`, the promise of the hook that saves. If at that moment each value that was asked for is still the same, and who asks may still read them and change these fields, then it is what the program would do if it ran right then.
- **`changes_only_what_it_says`**: a program changes at most the row that its `only` line names.
- **`visitors_sign_in`**: who isn't signed in gets `SignedOut` before anything is read.
- **`starts_again_or_ends`**: after a save, the engine says to answer, to start again, that it failed or that it isn't known, as in the [trial](trial.md#what-is-proven).
- **`code_stands`**: the code of each procedure is in the file, so the first statement leaves none out.

### Calculations, proven

What a line of a calculation means stands in `proofs/Roleplay/Worth.lean`, without any steps. Three statements are about it:

- **`refuses_what_does_not_fit`**: in a file that passes, each calculation and each function comes to a value for everything that may go in, and the value is of the kind it says. So whatever wouldn't is refused.
- **`works_out_what_it_says`**: the engine gives the value that the lines mean, or says that it ran out of time or room.
- **`always_gives_what_is_promised`**: both together. For a file that passes and an input that fits, the engine never traps, and never gives anything of another kind.

They take for granted that the file stands in the memory, that what goes in was written there as its type says, and that the engine gets room behind it. The driver does all three, and is tested.

### What it takes for granted

It takes for granted:

- **The step from the text to the file.** If the compiler misunderstood a line, the file says it wrong, and all else is right about the wrong thing. The tests of the program find that only if the engine runs them too, as the next section shows for four programs.

- **Who asks.** The caller is signed in, and the number that `begin` gets is the id of that person, the same one that the hooks get. 0 is a visitor. Signing in is the job of the glue, and none of that is built yet.

- **The file in the memory.** It stands there from byte 0 on, whole and unchanged, and each of its bytes lies inside the memory and below 2^32. The glue makes the memory large enough, and the largest file is far below that.

- **The hook that reads.** `Brings` says that it tells rightly whether the row is there and which facts hold. The values come from the same row at the same moment, which `carryOut` takes as given. Each has the type and the length its field says. The glue looks at that before it gives out or saves anything, and answers `Failed` if one doesn't.

### What the hook that saves has to keep

- **The hook that saves.** `StillSo` says that it compares each value behind `pick` exactly and asks for the rights again, also the one to change a field that wasn't read, and that this and the write happen as one step or not at all. D1 does that with a batch. It also takes the hook at its word when it says that nothing is stored: `CHANGED` starts again, and `FAILED` gives `Failed`. An error that the hook didn't expect says nothing about that, so the answer is that it isn't known.
- **Which fields hold a person.** For a table that a procedure reads, Lean compares both places that say it. Of all others only the list is in the file. So that `team.owner` is a person there is up to the compiler and the tables in the database.
- **The tables in the database.** They have the names of the program with a small first letter, and columns with the names of the fields. Each `id` is a whole number and there only once, and so are `team` and `user` together in `teamMember`. A text stands in a column of type `TEXT`, and a row in one of type `INTEGER`, as a whole number from 0 to 2^53 - 1. Another type could turn the text "12" into a number. Nobody checks that yet. It comes with the [migrations](migrations.md).

### What else has to hold

- **What a save could do besides.** The hook looks at the tables in the same step as each save, and nothing is saved where they could do more or less than the program says: if the table of the requests was made with any other text than `REQUEST` in the glue to D1, if there is a trigger, if a foreign key has an `ON UPDATE` that changes the rows that point to it, or if a column is worked out from others. So nobody has to take these on trust. What only one connection would see, such as a temporary trigger, D1 doesn't take at all, and a test holds it to that. Another database has to do the same.

- **The driver in `engine/hooks`.** It finds the code of a procedure, puts the file into the memory, and takes the values from the lists. `carryOut` in Lean says what it has to do with a decision, and a person has to compare the two. It also holds each input against its type.

- **What the file `engine.wat` says is what runs,** as in the trial.

## What the tests show

`scripts/engine` runs four programs with rows in memory. [Backstory](https://github.com/whaaaley/backstory) runs the same tests of whole requests and of the promises in Cloudflare's runtime, with the database D1 on this computer.

To these it adds its own, about what only D1 can do wrong, such as a trigger. What looks at the driver alone runs only here: that nobody can change a file once it is started, how large it may be, and that a tool with a fault is noticed.

- **The tests of the trial** pass for `updateBookmark`, with one change: a visitor gets `SignedOut`, as the language says, and not `NotFound`.

### The runner and the engine agree

149 requests go through the engine.

For bookmarks and drafts that is each way in which two people can own, belong, write and read, and a draft that is only read also without a row. For notes it is four pairs of texts for each of three people, and then seven forms that no app needs for each of three people.

What the engine answers, the id of the row included, and what the rows hold then is written down as tests in roleplay, and the runner has to pass them all.

- **A wrong value in the database** never comes out, such as a text that is too long. The glue looks at the values last, so the answer depends on who asks: `SignedOut` for a visitor, `NotFound` for who may not read the row, `Refused` for who may read it and not make the change, and `Failed` for all others.
- **Forms no app needs** are in `testdata/engine/forms`, such as a `save` with `NotFound` behind it, which saves and then says `NotFound`. A `pick` gives the row its line names, whether that one was saved or not.

### Texts, and request numbers

`Refused` comes with its fixed text, and the runner gives the same. `Failed` comes with the text behind `fails`. The runner can't compare that text in a test, so the tests of the engine hold it against the program. None of the 149 requests fails. All of this is about four programs and their tables. They don't show that the glue is right for every program.

**One thing differs from the language, as in the trial.** A request number writes once. When it comes again and gets as far as saving, the answer is that it isn't known, whether the input is the same or not. The runner gives `AlreadyDone` for the same request. For that the caller, the procedure and the input have to be stored with the number, and that comes with a later piece.

## How fast it is

`scripts/engine --speed` measures it on this computer. One decision takes about 30 nanoseconds. A whole request without a database takes 4 to 5 microseconds.

With the WebAssembly and the hooks that the trial had for this one procedure, it took 0.5 to 0.7 when both were measured on December 31. Most of that is the glue, which puts the lists together anew for each request. A request to a database takes many times as long, so the engine isn't too slow.
