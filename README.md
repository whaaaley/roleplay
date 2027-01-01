<h1 align="center">roleplay</h1>

<p align="center">
  <a href="https://github.com/whaaaley/roleplay/actions/workflows/check.yaml"><img src="https://github.com/whaaaley/roleplay/actions/workflows/check.yaml/badge.svg?branch=main" alt="Check"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/MIT-blue" alt="License: MIT"></a>
</p>

**Stay in character.**

**An app should outlive the tools it runs on.** Roleplay keeps the two apart: what your app means on one side, and the database, the login and the platform that carry it out on the other. What it means is written once, and can be proven once. What it runs on can come and go.

Roleplay is a domain-specific language for back ends, made to be easy to verify formally.
A program says who may do what and what happens then. It stands at the front of your application and routes each request to a procedure, which reads and changes only what the person asking has a right to.

An engine runs the program, and asks for everything else through a few hooks, such as read this row or save that one. Whatever answers a hook can be replaced, and your program stays as it is. The glue for each tool is in [backstory](https://github.com/whaaaley/backstory).

You can write a whole application in it, or let its procedures call on more complex code elsewhere. It does for back ends what [cosplay](https://github.com/whaaaley/cosplay) does for front ends, and works with it.

<img src="assets/example.svg?v=e4aa0f46" alt="A program in roleplay: a note that only its owner can rename, with the test that shows it">

<details>
<summary>The same code as text</summary>

```roleplay
table User
  name: text(1 to 50)

  can
    read: signedIn

caller signedIn { knownUser }

use login for knownUser
use memory for read, save

table Note
  owner: User
  title: text(1 to 256)

  can
    read: owner
    add: owner
    edit(title): owner

procedure renameNote(id: Note.id, newTitle: Note.title)
  fails: "Failed to rename the note."
  only: edit Note where { id }

  const found = read Note where { id } pick { title }
  if (found == Nothing) return NotFound

  save found with { title: newTitle }
  return Done

test "Only the owner renames a note"
  const mia = new User { name: "Mia" }
  save mia
  const dan = new User { name: "Dan" }
  save dan
  const note = new Note { owner: mia.id, title: "Old" }
  save note

  expect someone asks renameNote(note.id, "New")
    mia: Worked
    dan: NotFound
    visitor: SignedOut

  expect read Note where { id: note.id } == note with { title: "New" }
```

</details>

Rights stand once, on the table, and hold for every procedure.
`only:` says what a procedure may write, and it can't write anything else.
A test fails when a request changed something that no `expect` notices.

**It is early**, and nothing here is ready for a real app. [docs/pieces.md](docs/pieces.md) has the order in which the rest gets built.

## Background

Much of a back end is about who may see and change what, and that is where a mistake hurts most. In most languages each place that reads or writes has to remember those rules. Here they stand once, and what no rule allows can't be done.

### What works so far

- **Works:** a REPL, functions, lists, tables with rights, roles and secrets, programs in several files, writes that go through as one or not at all, and tests. Rows are kept in memory.
- **Begun:** the engine, one small WebAssembly file that runs a program as data. So far it knows functions and lists, and a procedure that reads one row, changes it and answers.
- **Not built yet:** calling on other code, and everything that puts a program online.

### What tests show

A test can be about every case: it is tried with 500 made-up ones, and one that fails is shown as a small test of its own. `roleplay test` names each test that a right still needs, and each way to break the program that no test notices.

### Limits are part of the type

`number(0 to 20)` is a type of its own. An `if` narrows it, and what doesn't fit doesn't compile:

```roleplay
function share(cents: number(0 to 1000000), people: number(0 to 20))
  if (people == 0) return 0
  return cents / people
```

Without the `if`, the last line is refused:

```
  return cents / people
               ^ this could divide by zero
```

Such types are called [refinement types](docs/functions.md#limits-are-part-of-the-type). Ours hold only limits: of numbers, of lengths, and whether something may be missing. So no solver is needed.

### What is proven

Lean proves the rules for one table, and that the engine does what a program means, for every program it knows. It also checks each program: a function that could divide by zero, never end or give something else than it says is refused there too.

A test about every case is proven too, without writing a proof, when it is about one procedure like that and asks for no role. The runner here is tested, not proven, and so is the glue around the engine.

### The docs

To write a program:

- [Specification](docs/spec.md): each rule in one line, with its reason
- [The language](docs/backend.md): what its words mean and what gets proven
- [Dictionary](docs/dictionary.md): every word, with its contract
- [Functions](docs/functions.md): numbers, texts, lists and functions that call themselves
- [Tests](docs/tests.md): how tests are written
- [Teams](docs/teams.md): rights that depend on the row
- [A whole domain in one file](docs/domain.md)
- [Migrations](docs/migrations.md): what happens to old rows when tables change
- [A to-do app](docs/todo.md), which runs in memory with its tests

How it works, and what comes next:

- [Structure](docs/structure.md): the few constructs all of it is written with, and the modules
- [Pieces](docs/pieces.md): the order in which it gets built
- [The file of a program](docs/file.md): how a program looks as data, and what is proven about the engine that runs it
- [Proof](docs/proof.md): what is proven in Lean and what isn't
- [First trial](docs/trial.md) and [second trial](docs/trial-share.md): two procedures as WebAssembly, run on D1 and proven
- [Languages like it](docs/others.md)
- [Pipelines](docs/pipeline.md): a design for work that takes days and asks services outside
- [Screens](docs/frontend.md): why they aren't part of it for now
- Drafts of apps: [chat room](docs/chat.md), [sharing bookmarks](docs/shares.md)

## Install

You need Go 1.27 or newer:

```sh
git clone https://github.com/whaaaley/roleplay
cd roleplay
go build -o build/roleplay .
```

## Usage

Open the REPL and type a line, or run the tests of a program in three files:

```sh
build/roleplay
build/roleplay test testdata/roles
```

## Project structure

```
assets/    the picture above
checks/    what holds the examples in docs/ to the dictionary
core/      the first two procedures as WebAssembly, with their proofs
docs/      the language, and how it is built
engine/    what runs a program, its hooks and its proofs
grammars/  the colors of the language, for editors and timbre
proofs/    the rules for one table, in Lean
scripts/   the checks
src/       the reader, the checker and the runner, one module in each folder
testdata/  programs that the tests need
main.go    the command
```

## Testing instructions

```sh
scripts/check lint       # the Go code, the file names and the picture
scripts/check test       # the tests, the examples in docs/ and the example programs
scripts/check cov        # how much of the Go code the tests reach
scripts/check decisions  # the written rules
scripts/engine           # the engine, and its proofs in Lean
scripts/core             # the first two procedures, and their proofs
scripts/proofs           # the rules for one table
scripts/proven           # which tests about every case are proven
scripts/fuzz             # made-up programs, entries and keys, to crash it
```

The first four need Go and Node. The others need the tools of [watertight](https://github.com/whaaaley/watertight) in the folder next door, Lean among them.

## Code style

- A word of the language is added to `src/words`, `docs/dictionary.md` and `docs/spec.md` in the same commit. Tests look for it there, and for one meaning.
- A new module gets the folder name cosplay has for it, where there is one.
- Nothing in `src/` or `engine/` names a database, a login or a platform. That is glue, and stands in backstory.

## Contributing

Each commit is one Conventional Commits line. Run `git config core.hooksPath .hooks` once per clone to have it checked.

## License

[MIT](LICENSE)
