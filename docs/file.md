# The file of a program

`roleplay build` checks a program and writes it to one file. The [engine](structure.md#the-engine) runs that file, and Lean checks the same file before an app is built.

```sh
go build -o build/roleplay .
build/roleplay build testdata/engine/notes build/notes.program
```

It doesn't run the tests of the program. `roleplay test` does that.

## What it can hold so far

Only what [piece 9](pieces.md#piece-9-the-engine-and-its-proof) names: a procedure that begins with one `read` by an id, `if (found == Nothing) return NotFound`, `with`, one `save`, and a `return` with `NotFound` or a `pick`. The fields of its table are texts and rows, each of them `optional` or not. A `save` sets only texts, and only to inputs.

All else is refused with the reason, such as "go: the engine doesn't know atMost yet". Nothing is left out without a word, but for three things:

- **Tables that no procedure reads** have only their name in the file.
- **The rights `add`, `remove` and `attach`** aren't in it, since no word in it could use them.
- **Tests and tools** aren't in it. The `use` lines are for the glue, and that is [piece 11](pieces.md#piece-11-the-glue-for-one-procedure).

## How it is laid out

The file is a row of whole numbers of 32 bits, the smallest byte first. Nothing in it points to another place, so it is read from front to back.

- **A list** is how many there are, and then each of them.
- **A text** is a list of its characters, each as its number in Unicode.
- **A place** counts from 0. Field 0 of each table is its `id`.

| Part | What stands there |
| --- | --- |
| file | the version of this layout, which is 1, the list of all names of tables, the list of tables, the list of procedures |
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

## What Lean checks

`proofs/Check.lean` reads the file, writes what it read once more, and wants the same numbers. So how it reads needs no trust: whatever it understood is exactly what stands there, and the code fits the lines. Then it looks whether each name and each place exists, each input fits the field it goes into, each right is about a fact of the table, nobody uses a row before it was held against `Nothing`, and each `save` is the row that `only` names. No field can be set that a right rests on.

`proofs/Broken.lean` breaks each file in 29 ways, and changes each number by itself. All 29 are refused. A changed number can make another program that is right as well, with another name or limit. Lean can't know that it isn't meant. But what the engine runs stands there twice, as lines and as code, so no single number changes that without being noticed.

## What is proven

The statements stand in `engine/proofs/Engine/Theorems.lean`, and they are about every file that passes the check.

- **`does_what_the_program_says`**: a call of the engine ends, never traps and leaves its memory as it was. What the glue then carries out gives the same answer as the program and leaves the same behind, for everything stored, everyone who is signed in and every input. What the lines mean is the same `Proc` as in [proof.md](proof.md).
- **`a_save_is_what_the_program_says_then`**: a save comes later than the read. If at that moment each value that was asked for is still the same, and who asks may still read them and change these fields, then it is what the program would do if it ran right then.
- **`changes_only_what_it_says`**: a program changes at most the row that its `only` line names.
- **`visitors_sign_in`**: who isn't signed in gets `SignedOut` before anything is read.
- **`starts_again_or_ends`**: after a save, the engine says to answer, to start again, that it failed or that it isn't known, as in the [trial](trial.md#what-is-proven).
- **`code_stands`**: the code of each procedure is in the file, so the first statement leaves none out.

It takes for granted:

- **The step from the text to the file.** If the compiler misunderstood a line, the file says it wrong, and all else is right about the wrong thing. The tests of the program find that.
- **The hooks.** `Brings` says what the one for reading promises, and `StillSo` what the one for saving does. Both are tested in `engine/tests`, not proven.
- **The glue in `engine/hooks`.** It finds the code of a procedure, puts the file into the memory, and takes the values from the lists. `carryOut` in Lean says what it has to do with a decision, and a person has to compare the two. It also holds each input against its type.
- **What the file `engine.wat` says is what runs,** as in the trial.

## How fast it is

`scripts/engine --speed` measures it on this computer. One decision takes about 40 nanoseconds. A whole request without a database takes about 5 microseconds, and 0.8 with the WebAssembly and the hooks that the trial had for this one procedure. Most of that is the glue, which puts the lists together anew for each request. A request to a database takes many times as long, so the engine isn't too slow.
