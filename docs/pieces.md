# The pieces

It breaks the language of [structure.md](structure.md) into pieces, in the order they get written. Each one runs and can be tried when it is done, and none makes an earlier one be written anew.

## How each piece goes

1. Its examples and tests are written first, and fail. Each of its words gets at least one that is right and one that is refused, and each promise the docs make about it gets a test. What stands behind "Shown by" is only the part one can look at.

2. The words go into the table, their meaning into the checker and the runner.

3. The tests pass, and all tests of the pieces before still do.

4. A review, and what it finds is fixed before the next piece begins.

Three things stand from the first piece on, since adding them later would mean writing much of it again:

- **Each value has its limits.** The checker knows how large a number can get, from the first `1 + 2` on.
- **Each mistake has its line,** and says in plain words what to do.
- **What reaches outside goes through the one interface for tools,** `print` too.

## On this computer, without the engine

### Piece 1: a loop that prints

In a REPL one can type a loop and watch it print line by line.

```
for (n of 1 to 5)
  print "Line " + asText(n)
```

- **New:** the modules tree, words, reader, program, checker, runner and repl. The reader is finished here: all five constructs, and the whole table of words of [structure.md](structure.md#every-word). The checker and the runner know only what is listed below, and say of any other word that it doesn't work yet.
- **Words that work:** `const`, `for`, `of`, `to`, `asText`, and `print` for the REPL alone. The symbols `=`, `+`, `-`, `*`, `/`, `%`.
- **Shown by:** the reader reads every checked example in docs/, apart from the sketch for screens, and puts out the tree one expects for those structure.md names. The loop prints. Ctrl+C stops it. Nothing typed makes it crash or hang.

### Piece 2: functions and conditions

- **Needs:** piece 1.
- **Words:** `number` and `text` as types, `function`, `gives`, `if`, `return`, `boolean`, `true`, `false`, `optional`, `Nothing`, `length`, `start`. The symbols that compare, `&&`, `||` and `!`.
- **Shown by:** `initials` from [functions.md](functions.md), `greeting` with a `text(1 to 200)`, and a function that counts down and calls itself. Refused are one that doesn't get smaller, a number that could go past its limits, a division by what could be zero, and a `Nothing` that wasn't ruled out. `product` is refused too, since its limits need a proof. That comes with piece 12.

### Piece 3: lists and fields

- **Needs:** piece 2.
- **Words:** `sum`, `each`, `every`, `first`, `rest`, `in`, and `where`, `with`, `pick` and `limit` on lists that are here already.
- **New:** `test` and `expect` for a function alone, as [functions.md](functions.md#tests) has them.
- **Shown by:** `total` and `largest` from functions.md. The first or the rest of a list that could be empty is refused.

### Piece 4: a table, and who may read it

A program is a file from here on, and `roleplay test` runs its tests. The rows are kept in memory, and each tool is one that lives in memory too.

- **Needs:** piece 3.
- **Words:** `table`, `can`, `User`, `me`, `time`, `enum`, `caller`, `anyone`, `use`, `procedure`, `who`, `fails`, `read`, `list`, `newest`, `rows`, `next`, `after`, `count`, `NotFound`, `Refused`, `SignedOut`, `Done`. For the tests `test`, `new`, `save`, `asks`, `expect`, `someone`, `visitor`, `Worked`, and `given` before a check that doesn't pass. `where`, `pick` and `limit` are known from piece 3, and get their form for a table here: which rows, which fields with their rights, and how many at most.
- **Shown by:** a table of notes with a title anyone can read and a body only for the owner. A visitor gets the one and not the other. `list Note newest limit 2 pick { id, title }` gives two rows and a `next`, and with that the next two, also when a note is added in between. One that picks the body leaves out the notes of others. `author { name }` opens a field that points to a row, and gives nothing the caller may not read there. A `list` without `limit` is refused outside of tests. A test that asks nothing or compares nothing is refused, and so is a check without a tool.

### Piece 5: writing

- **Needs:** piece 4.
- **Words:** `only`, `atMost`, `each`, `minute`, `hour`, `day`, `add`, `edit`, `remove`, `attach`, `unique`, `partOf`, `always`, `together`, `saveOnce`, `now`, `again`, `AlreadyDone`. `new`, `save` and `with` in a procedure, and what `optional` does when a row goes.
- **Shown by:** `updateNote` and `takeSeats` with their tests. When something changes between the read and the write, nothing goes wrong. A write that `only` doesn't name is refused. So is a value that a right doesn't allow, a new row that fits two `add` lines only when they are mixed, and one request more than `atMost` says. A test sets the time with `given now = "2030-02-01"`. That is the first `given` that stands in for something from outside, and the ones in later pieces use the same way.

### Piece 6: several files, and roles

- **Needs:** piece 5.

- **Words:** `from`, `take`, `role`, `private`, `secret`, `newSecret`, `holder`.

- **Shown by:** three small files, for people, teams and bookmarks, cut down from domain.md and teams.md, each with all the tests with rows it needs. With them each rule of [What the compiler insists on](domain.md#what-the-compiler-insists-on) is broken once and refused.

  The tests a right needs are asked for, as in [tests.md](tests.md#what-is-needed). One that can't happen goes on the list with its reason, and one on that list that does happen is an error.

### Piece 7: tests about every case, tried

- **Needs:** piece 6.

- **Words:** `given` with a type.

- **New:** the tests domain.md still misses, so that all of it runs.

- **Shown by:** domain.md with all its tests. The five about every case are tried, each with 500 made-up cases that are the same on every run. A mistake put in on purpose is found, and shown as a test with rows. An `expect` that none of the cases reaches makes the test fail, as [tests.md](tests.md#about-every-case) decides. The message says that these cases missed it, and not that nothing can reach it. The cases are made to aim at the conditions in the test and the program, so that people who own the row or have the role come up often.

  The program is also broken on purpose in small ways, and each break that no test notices is named. Each test says "tried with 500 cases", and none says "proven" yet.

### Piece 8: the to-do app

- **Needs:** piece 7. [todo.md](todo.md) needs one dot in a role, `editor(inside.team)`, and that was decided on December 31.
- **New:** the missing parts of todo.md: procedures for lists, a new name for a to-do, and the tests with rows. The one dot in a role.
- **Shown by:** the whole app with its tests, in memory, by `roleplay test`.

This is the first point where one sees whether the language is good to work with. The engine comes after it, since until then a change to the language is cheapest.

## With the engine, and online

From here on there is the [engine](structure.md#the-engine): one WebAssembly file that runs every program as data, and is proven once for all of them. Each piece teaches it some words and widens its proof.

There will be two repositories: this one, with the language, the engine and the interface of the hooks, and [backstory](https://github.com/whaaaley/backstory) with all the glue, a folder for each tool.

### Piece 9: the engine, and its proof

- **Needs:** piece 6.

- **Words the engine knows:** all that `updateBookmark` in [teams.md](teams.md) uses, and only in the form it has there. That is `procedure`, `fails`, `only: edits` for one row, `read` and `return` with `where` and `pick`, `if`, `== Nothing`, `save` with `with`, and `NotFound`.

- **Rights it knows:** reading a row and changing its fields, for the owner, the team's owner, a reader and an editor. As in the [trial](trial.md), the hooks hand in four facts with the row: is the caller its owner, does the caller own its team, are they a reader there, are they an editor. The engine asks what the `can` lines in the file say about these. A right that needs another fact is refused. How a role is found from the tables, in general, is piece 15.

- **New:** what these words mean in Lean for any program, the check of a program's file, the engine, and the proof that it does what Lean says.

#### What shows it

- **Shown by:** `updateBookmark` as a file runs in the engine and passes the tests of the trial. It gives back the fields its `pick` names and no other, as the runner does. `updateNote` runs in the same engine, and neither the engine nor its proof is touched for it. A copy that saves another row than `only` names is refused by the compiler, and so is a file with a step that doesn't fit its types, by the check in Lean. A reader asks for a new title, and gets `Refused`. The proof holds for every program made of these words. If it can't be done, this piece says what was missing. The time of a request is measured beside the WebAssembly that the trial made for this one procedure by hand.

### Piece 10: tests about every case, proven

- **Needs:** pieces 7 and 9.

- **New:** Lean tries to prove each such test, from what the program's file means. It needs no look at WebAssembly. Written as one check that is proven once for all programs, so no test needs a proof of its own. A test it can't decide stays tried with 500 cases, and help from an `expect` that was proven before comes when one needs it: [proof.md](proof.md#tests-about-every-case-proven).

- **Shown by:** a table of bookmarks with only an owner, without teams and roles, and two tests about every case for it: the owner changes the title and nothing else, and nobody else changes anything.

  Its rights need only the first of piece 9's four facts. The tests with roles, in tests.md and domain.md, come in piece 15. Each test says "proven for every case", or still "tried with 500 cases", and it is counted how many need help. Pieces 12 to 15 do the same with the tests of the words they add.

### Piece 11: the glue, for one procedure

- **Needs:** piece 9.

- **First, in this repository:** the interface of the hooks. It names no database, and the engine's driver knows only it. Each of its promises has a test that takes any tool, and so has each whole request. The hooks to D1 stand in backstory and pass them all.

- **New:** in backstory, Drizzle on D1, tRPC, Zod and Better Auth behind the interface for tools. Each promise used so far gets its tests.

- **Shown by:** somebody registers, signs in and changes the title of a bookmark by a request, in Cloudflare's runtime on this computer.

### Piece 12: functions and lists, in the engine

- **Needs:** piece 10, since `product` takes a proof.

- **Words the engine learns:** `who: anyone`, for a procedure that touches no table, and those of pieces 1 to 3, without what only the REPL has: `print`, and `1 to 10` as a list. A program with one of them is refused. `to` stays in types.

- **Shown by:** each example of pieces 2 and 3 that is accepted comes out the same from the runner and from the engine, and so do made-up cases for it.

  Each one the checker refuses is also refused by the check in Lean, when its file is written all the same, as far as that check looks at what is wrong with it. `product` gets a test that says what comes out in every case. It compiles once each case is proven, and the runner then takes it too.

### Piece 13: reading, in the engine

- **Needs:** pieces 11 and 12.
- **Words the engine learns:** those of piece 4.
- **Shown by:** the table of notes, its rights and its lists come out the same from the runner and from the engine with D1, for the owner, for somebody else and for a visitor.

### Piece 14: writing, in the engine

- **Needs:** piece 13.

- **Words the engine learns:** those of piece 5.

- **New:** the [note](backend.md#screens-hear-of-changes) of each write, stored in the same moment. It has a number that goes up and names each table the write changed, by an update or a removal too. Screens are told from it, and streams use it later.

- **Shown by:** `takeSeats` and an example with several writes in one `together`, the same from both. Something changes between the read and the write. The database breaks off in the middle, and nothing is stored. The same request comes twice, and writes once. For `atMost`, on D1: two requests with different numbers want the last place, and one gets it. The same number twice counts once, also when the first reply was lost. A batch that failed counts nothing. A `saveOnce` that finds its row there counts, with a new number. A request exactly 60 minutes old no longer counts, and one a moment younger does. One that writes and then answers `Refused` or `NotFound` counts. Two versions with different limits run at once, and the lower one holds for both, also for a request that starts again. If only the new one has a limit, a visitor without an account can't write through the old one. Each write leaves its note, or none when it is undone.

  That is tried with an update, as in `takeSeats`, and with a removal that reaches a second table. No two notes have the same number, also when two write at once, and a later write never gets a lower one.

### Piece 15: roles and files, and the to-do app in the engine

- **Needs:** pieces 8 and 14.
- **Words the engine learns:** those of piece 6, and the one dot in a role.
- **Shown by:** teams and bookmarks in two files, where deleting a team changes rows in both and leaves a note for each table. A change of `TeamMember` also tells the screens whose rights hang on it. The tests about every case of domain.md and tests.md, now with roles. At the end the whole to-do app: the same answers and the same rows from both. The cases a right can't reach are found without the list, where Lean can show it.

### Piece 16: migrations

- **Needs:** piece 15. It has to be there before an app with real people changes its tables.

- **Shown by:** a table with rows gets a new field, a shorter limit and a new name, as [migrations.md](migrations.md) says.

  No value is lost without a person having said yes, and a row that doesn't fit stops it. Each step of a release is broken off once and done again, two releases start at once, and the rows are right each time.

  Nobody can write while the app is closed, and the version before gets no answer from the new tables. One goes back to the moment before, and a click from then isn't done twice. What migrations.md says has to be tried first comes before all that.

### Piece 17: two stacks

- **Needs:** pieces 15 and 16.

- **New:** a second set of glue with another tool for each job, such as Kysely for Drizzle and Hono for tRPC. The services below stay the same: D1 and Cloudflare. It is a second Worker, so each of its tools has to run in one.

- **Shown by:** the to-do app with all its tests on both, and only the `use` lines differ. Both go online once the cost is known.

### Piece 18: streams

- **Needs:** piece 15, and the chapter on streams.

- **Words:** `stream` and `steps`, in the runner, the engine and the glue.

- **New:** the stream itself, as [backend.md](backend.md#streams) has it: a later note makes the procedure run again, and the new answer goes out. The glue for signing in leaves a note too, when an account changes.

- **Shown by:** the [chat room](chat.md) over SSE, and then over a WebSocket, with the same program and the same tests. A new message arrives, a deleted one goes away, also far up, and a new name shows up beside old messages. When somebody is taken out of a chat in which nobody writes, their screen empties all the same.

  So it does when their account stops being full. And the cases backend.md lists for the glue, such as these four: a message written while the first 50 are being read arrives, and once only.

  One that was written and deleted while the connection was gone is never sent. After 60 new messages without a connection, all 60 are there. Whoever was taken out of the chat meanwhile gets `NotFound` and none of what was missed.

## More words

Neither app needs these. Each piece brings its words into the runner, the engine and the glue at once, with an example of its own, and they can come in any order.

Until all are there, each has a small program of its own that uses no word of the others. The last of the pieces 19 to 21 also runs all of [shares.md](shares.md), and its tests.

### Piece 19: queries and functions by hand

- **Needs:** piece 15.
- **Words:** `query`, `reads`, a `function` without a body, and `given` with `=` or `!` for what a query gives, or that it fails.
- **Shown by:** a query that counts what somebody has stored, over a table without files, and `pageKey` by hand. A query or function that gives something that doesn't fit its type makes the procedure fail, before anything is written. A test in roleplay can't show that for a query, since it uses what a `given` says and never runs the query. So it is a test of the glue, in roleplay-cloudflare: a query and a function written wrong on purpose are built in and run for real, on D1. The request fails, and the database is as it was. That a `given` which doesn't fit the type is refused is a test of the checker.

### Piece 20: files

- **Needs:** piece 15.

- **Words:** `file`, `address`, `copyFiles`.

- **New:** the two ways files get deleted, from [backend.md](backend.md#files). The files of a removed row go on a list in the same write, those of its parts too, and are deleted a day later. A copy that no row names after a day is deleted as well.

- **Shown by:** a small program with albums and their pictures, which are `partOf` an album. One procedure copies a picture, one gives its address, and one removes an album. The removed album's files are on the list, and when the write is undone, the rows are there and the list is empty.

  The glue is tested with a clock set a day ahead: the listed files and a copy no row names are gone, and a saved copy is still there. A copy whose write failed is reached by nobody. A test sets `given !copyFiles`, and nothing is written.

### Piece 21: messages and the log

- **Needs:** piece 15.
- **Words:** `notify`, `about`, `sends`, `log`.
- **Shown by:** a small program that shares a note with friends, with `saveOnce` and `notify` in one `together`. The rows and the note to send are stored together or not at all. If each row was there already, the message goes out all the same, as [backend.md](backend.md#the-shape-of-a-procedure) says. Sending comes after, is tried again when it fails, and may arrive twice. For `log` there is a procedure that only reads and logs a value everyone may know. It writes nothing to the database, and its answer is the same when the line of the log is lost.

### Piece 22: other Workers, and what is remembered

- **Needs:** piece 15. How these two are written inside a procedure has to be settled before.
- **Words:** `call`, `cache`.
- **Shown by:** two small examples: one that asks another Worker, also when that one fails or takes too long, and one that remembers a value, also when it is old or gone. A test says with `given` what the other Worker answers, or that it fails.

## What could go wrong

- **A piece shows that a rule of the language is bad.** Then the docs change first, with a review, and the code after that. Pieces 4 to 8 are there to find that early.

- **The proof of the engine is too hard, or the engine too slow.** Piece 9 finds both out with the fewest words there are, before the engine learns any other. Then the way back is WebAssembly for each program, as in the trials.

- **Lean can't prove the tests of an app without help.** Piece 10 counts how many.

- **A piece turns out too large.** It is cut again before it begins, and each part gets its own example.
