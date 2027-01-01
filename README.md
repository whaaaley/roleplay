<h1 align="center">roleplay</h1>

<p align="center">
  <a href="https://github.com/whaaaley/roleplay/actions/workflows/check.yaml"><img src="https://github.com/whaaaley/roleplay/actions/workflows/check.yaml/badge.svg?branch=main" alt="Check"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/MIT-blue" alt="License: MIT"></a>
</p>

**Stay in character.**

**An app should outlive the tools it runs on.** Roleplay keeps the two apart: what your app means on one side, and the database, the login and the platform that carry it out on the other. What it means is written once, and can be proven once. What it runs on can come and go.

Roleplay is a domain-specific language for back ends, made to be easy to verify formally.
A program says who may do what and what happens then. An engine runs it, and asks for everything else through a few hooks, such as read this row or save that one. Whatever answers a hook can be replaced, and your program stays as it is. The glue for each tool is in [backstory](https://github.com/whaaaley/backstory).

It stands at the front of your application and routes each request to a procedure, which reads and changes only what the person asking has a right to.
You can write a whole application in it, or let its procedures call on more complex code elsewhere.

It does for back ends what [cosplay](https://github.com/whaaaley/cosplay) does for front ends, and works with it.

<img src="assets/example.svg?v=e6f47863" alt="A program in roleplay: a note that only its owner can rename, with the test that shows it">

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
  only: edits Note where { id }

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

## Where it stands

It is early, and nothing here is ready for a real app.

- **Works:** a REPL, functions, lists, tables with rights, roles and secrets, programs in one file or several, writes that go through as one or not at all, and tests. A test can be about every case: it is tried with 500 made-up ones, and one that fails is shown as a small test of its own. It names each test that a right still needs, and each way to break the program that no test notices. Rows are kept in memory.
- **Begun:** the engine, one small WebAssembly file that runs a program as data. So far it knows a procedure that reads one row, changes it and answers, and it runs with rows in memory here, and in Cloudflare's runtime with a local database in backstory.
- **Not built yet:** calling on other code, and everything that puts a program online.
- **Proven in Lean:** the rules for one table, and that the engine does what a program means, for every program it knows. A test about every case is proven too, without writing a proof, when it is about one procedure like that and asks for no role. The runner here is tested, not proven, and so is the glue around the engine.

[docs/pieces.md](docs/pieces.md) has the order in which the rest gets built.

## Try it

It needs Go 1.27 or newer.

```sh
go build -o build/roleplay .
build/roleplay                       # opens the REPL
build/roleplay test testdata/roles   # runs the tests of a program in three files
```

## The docs

- [The language](docs/backend.md): what its words mean and what gets proven
- [Dictionary](docs/dictionary.md): every word, with its contract
- [Functions](docs/functions.md): numbers, texts, lists and functions that call themselves
- [Tests](docs/tests.md): how tests are written
- [Teams](docs/teams.md): rights that depend on the row
- [A whole domain in one file](docs/domain.md)
- [Migrations](docs/migrations.md): what happens to old rows when tables change
- [Structure](docs/structure.md): the few constructs all of it is written with, and the modules
- [Pieces](docs/pieces.md): the order in which it gets built
- [The file of a program](docs/file.md): how a program looks as data, and what is proven about the engine that runs it
- [Proof](docs/proof.md): what is proven in Lean and what isn't
- [First trial](docs/trial.md) and [second trial](docs/trial-share.md): two procedures as WebAssembly, run on D1 and proven
- [Languages like it](docs/others.md)
- [Screens](docs/frontend.md): why they aren't part of it for now
- [A to-do app](docs/todo.md), which runs in memory with its tests
- Drafts of apps: [chat room](docs/chat.md), [sharing bookmarks](docs/shares.md)

## Work on it

- `scripts/repl --test` checks the Go code.
- `scripts/check` holds each example in `docs/` to the dictionary, and `scripts/tries` breaks the rules on purpose to see whether that notices.
- `scripts/engine` checks the engine and its proofs. It needs Lean and the tools of [watertight](https://github.com/whaaaley/watertight) next door.
- `scripts/proven` says which tests about every case in `testdata/proven` are proven, and looks that no wrong one is called that.
- `scripts/fuzz` makes up programs, entries and keys, and looks whether one of them crashes it or never ends.

## License

[MIT](LICENSE)
