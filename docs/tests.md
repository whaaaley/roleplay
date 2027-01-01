# Tests

A proof shows that a program follows its rules. It can't show that the rules are the ones we meant. If a table lets editors delete by mistake, the proof holds. So what we meant is written down a second time, as examples and as statements about every case, and both are held against the program.

A test is written like a procedure, with the same words. Rows are made, somebody asks, and then comes what one expects.

## Who may do it

```lang
test "Only the owner and the team's editors change a title"
  const mia = new User { name: "Mia" }
  save mia
  const ana = new User { name: "Ana" }
  save ana

  const ben = new User { name: "Ben" }
  save ben
  const cleo = new User { name: "Cleo" }
  save cleo
  const dan = new User { name: "Dan" }
  save dan

  const design = new Team { owner: cleo.id, name: "Design" }
  save design
  save new TeamMember { team: design.id, user: ana.id, role: TeamRole.editor }
  save new TeamMember { team: design.id, user: ben.id, role: TeamRole.reader }
  const article = new Bookmark { owner: mia.id, team: design.id, url: "https://a.example", title: "Old" }
  save article

  expect someone asks updateBookmark(article.id, "New")
    mia: Worked
    ana: Worked
    ben: Refused
    cleo: Refused
    dan: NotFound
    visitor: SignedOut

  expect read Bookmark where { id: article.id } == article with { title: "New" }
```

### Who asks

One question, asked by six people. `someone` is each of them in turn, always starting from the same rows.

- **A person is a row of the table `User`,** made and saved like every other row. So `owner: mia.id` puts the id of Mia into the field `owner`. In front of `asks` and `sends`, and in the table, stands the row itself: `mia asks …` means that `me` is Mia's id. Only a row of `User` can stand there.
- **Each check passes for each person,** unless a line such as `given !fullAccount(dan)` says otherwise. Only a check with a tool behind it can be set, so one from a `use` line. What is made of several, such as `member`, is always worked out from them, as in the app.
- **Dan** is in no other row, so Dan has an account and nothing to do with this bookmark.
- **`visitor`** is somebody without an account. Which checks they pass is part of each check's contract. `noToken` passes, `knownUser` doesn't.
- **A `holder`** is whoever sends the secret, as in the app: `visitor asks readLinkedArchive(link.token)`.

### What came of it

- **`Worked`** is each answer a procedure gives when all went well, whether that is `Done` or a row. The other answers have their own names: `Refused`, `NotFound`, `SignedOut`, `AlreadyDone`. `Refused "There aren't that many seats."` asks for this text as well.
- **An `expect` below the table is about each who got `Worked`.** Here that is Mia and Ana, so both have to really change the title. What changed for them and isn't covered makes the test fail, as in every test. For everyone else, no row may have changed and no message may be kept. Such a table is the only question in its test.

The table tests these six people and proves nothing about others. What holds for everybody stands on the table in the program.

## What it does

```lang
test "A new title is saved, and nothing else changes"
  const mia = new User { name: "Mia" }
  save mia

  const article = new Bookmark { owner: mia.id, url: "https://a.example", title: "Old" }
  save article

  const answer = mia asks updateBookmark(article.id, "New")

  expect answer == { id: article.id, title: "New", url: "https://a.example" }
  expect read Bookmark where { id: article.id } == article with { title: "New" }

test "A bookmark leaves the team when the team is deleted"
  const cleo = new User { name: "Cleo" }
  save cleo
  const mia = new User { name: "Mia" }
  save mia

  const design = new Team { owner: cleo.id, name: "Design" }
  save design
  const article = new Bookmark { owner: mia.id, team: design.id, url: "https://a.example", title: "Old" }
  save article

  const answer = cleo asks deleteTeam(design.id)

  expect answer == Done
  expect read Team where { id: design.id } == Nothing
  expect read Bookmark where { id: article.id } == article with { team: Nothing }
```

### Sharing a bookmark

```lang
test "A friend gets the bookmark"
  const mia = new User { name: "Mia" }
  save mia
  const ana = new User { name: "Ana" }
  save ana

  save new Friend { owner: mia.id, other: ana.id }
  save new Friend { owner: ana.id, other: mia.id }
  const article = new Bookmark { owner: mia.id, url: "https://a.example", key: "a.example", title: "Old", archiveStatus: ArchiveStatus.ready }
  save article

  const answer = mia asks sendShare(article.id, [ana.id], "Look")

  expect answer == Done
  const sent = read Share where { bookmark: article.id, receiver: ana.id }
  expect sent != Nothing
  expect sent pick { sender, message, readAt } == { sender: mia.id, message: "Look", readAt: Nothing }
  expect sends ana { bookmark: article.id, title: "Old", url: "https://a.example", message: "Look" }

  const second = again

  expect second == AlreadyDone [sent]

test "Sharing with a stranger shares with nobody"
  const mia = new User { name: "Mia" }
  save mia
  const ana = new User { name: "Ana" }
  save ana
  const dan = new User { name: "Dan" }
  save dan

  save new Friend { owner: mia.id, other: ana.id }
  save new Friend { owner: ana.id, other: mia.id }
  const article = new Bookmark { owner: mia.id, url: "https://a.example", key: "a.example", title: "Old", archiveStatus: ArchiveStatus.ready }
  save article

  const answer = mia asks sendShare(article.id, [ana.id, dan.id], "Look")

  expect answer == Refused "You can share only with your friends."
  expect count Share where { bookmark: article.id } == 0
```

### What asks and again do

- **The first `asks` ends the start.** Before it stand the rows and the `given` lines. After it nothing is saved by the test any more.
- **`asks`** sends one request, and a `const` in front of it names the answer. A second `asks` is a new request with a new number, even if it says the same. `again` sends the last one once more with the same number, as after a lost reply. So a request has to stand above it, and it has to be clear which one came last. One that may be skipped leaves that open: below an `if` in a test about every case, on the right of `&&` or `||`, or for each item of a list.
- **Each `asks` and each `again` has a before and an after.** Before is the store right before this request begins, and after is the store once it is finished. All lines with `expect` up to the next request are about these two, and "changed" means that they differ. When the next request comes, or the test ends, everything the last one changed has to be covered. So if `again` below stored the share a second time, the test would fail, even with the right answer.
- **A test about a [function](functions.md#tests) alone has no `asks`.** All that is said here about requests isn't about it.

### What each request needs

- **Each request needs an `expect` about its answer,** or the test doesn't compile. It has to compare the answer, or a part of it, with a value known before the request: a kind such as `Done` or `Refused`, a fixed value, or any `const` that stands above the request, since it can't change any more. That may be a row made at the start, an earlier answer, or a row read after an earlier request, such as `sent` in the third test. `answer == answer` may be written, but isn't enough. The value has to come from this one answer. It stays a part of it through a name, a field, `pick`, `where`, `limit`, `first`, `rest`, `length`, `start`, `asText`, `each`, `sum`, `every` and counting with a number.

  All else can be compared too but doesn't count, since the comparison may only look at something other than the answer: a sum of two answers, a text, set or list that the test puts one into, what a function of the program makes of one, rows looked up with one, and anything where one only stands in a `where`, behind `limit` or in what `sum` works out for each item. A table of `someone asks` does it with its kinds. That goes for one that only prepares the next as well: `expect one == Done` is enough there.

- **`expect`** is a condition that has to be true. The lines are looked at from top to bottom. The first one that isn't true ends the test as failed, so what a condition says holds in every line below it, as after an `if`. That is why `expect sent != Nothing` stands before `sent pick { … }`: without it the test doesn't compile.

### Looking at the rows

- **`read`, `list` and `count` behind an `asks`** look at the rows as they are after the last `asks` or `again` above them. A name from further up, such as `article`, still holds the row as it was then, since a `const` never changes.
- **Rows can be compared whole.** `== article with { team: Nothing }` says that `team` has changed and every other field is as it was. The compiler knows both types, so nothing is converted, and a row with a missing field doesn't fit. With `pick` on both sides or on one, only these fields are compared.

### What isn't looked at can't change

- **What isn't looked at can't change.** A change counts as looked at when an `expect` below its request would fail without it. This is tried out: each removed row is put back, each new one is taken away, and each changed field gets another value, and every time the lines run once more. If all of them still hold, the test fails and names the change. So a removed row needs an `expect` that says it is `Nothing` or counts it, and a new row one that finds or counts it. A changed field needs one that knows its value: `current.title != "Old"` holds with any other title too, and so covers nothing. Neither does `current.title == current.title`. The answer could have the same mistake in it as the row. So each field is tried a second time, with the other value in the answer as well, and `current.title == answer.title` covers the title only when another line says what the answer is. Of a new row, the fields that nobody looks at are listed when the test runs, without failing it. So a surprise can't slip through, and a request with no `expect` about a change says there was none, as after `again` above.
- The rows of every table of the program count, whichever file it stands in, with what `partOf` and `optional` do to them. So a test of `deleteTeam` that begins with a bookmark in the team has to say what became of the bookmark. To name it, its file takes `Bookmark`. The language's own records don't: request numbers, notes for the screens, the log and what `cache` keeps.

### Messages, and comparing answers

- **`sends`** is about the messages kept with the write, one line for each person and message. All of them have to be named, with all their fields. One too many fails, also a second one that is the same. Their order doesn't matter. Without a `sends` line there may be none. Whether they arrive is up to the tool that sends them.
- **Answers are compared like every value.** `answer == Done` is only true for the word `Done`. A procedure that gives a row is compared with all its fields: `answer == { id: article.id, title: "New", url: article.url }`. What the language adds by itself, which rights the caller has on each row, is no part of `answer`, since it is worked out from `can`. A procedure that returns a list is compared as `answer == { rows: [ … ], next: Nothing }`, with the rows in their order. Where more would follow, the test compares `answer.rows` and says `answer.next != Nothing`. `AlreadyDone` holds the table and id of each row the request added, in the order they were saved and as far as this person may read them. A row in its brackets stands for exactly that, and `AlreadyDone []` means none. A `Refused` without a text fits each text. In a table of `someone asks` only the kind of answer counts, and the text of a `Refused` where one is written.

### What a test may do that a procedure can't

What the test does itself asks for no right, since nobody of the app does it: it sets up and looks. So a `pick` can be used anywhere there, and `private` and `secret` fields can be read. A test never names the secret of a new row, since it is drawn by itself. All else holds as in a procedure.

The start of a test with rows of its own holds `const`, `new`, `with`, `save` and `given`. Such a test has no `for`, and an `if` in it has to hold. Where it doesn't, the test fails, so nothing below it is left out without a word. One seldom writes such an `if` by hand: it is there so that a case the compiler found can be written down with the conditions it met. It needs no `only`, no `together` and no `fails`, and nothing in it is a request. Its rows are put in place one after the other, and looked at once, before the first `asks`. Then each has to fit its table: types, `unique`, what it points to, and `always`. If one doesn't, the test doesn't compile. In a `new` here one can also set a field that a procedure can't, such as `archiveStatus` when a tool sets it. Only the id, a secret and what the table works out, such as `firstName`, are made as always.

#### Time and tools

**How often.** A test begins with nobody having done anything, so the limit in an `atMost` is far away. Requests in a test count as they do in the app, but for `again`. Since the clock stands still, none of them gets old.

The rest is the same on each run. What a row can't say, a line with `given` sets:

| What | In a test | Set with |
| --- | --- | --- |
| The time | January 1, 2030, midnight | `given now = "2030-02-01"` |
| ids and secrets | counted: the first, the second | |
| a function by hand | runs for real. That it always gives the same is trusted, not proven | |
| `address`, `copyFiles` | made up and counted, like ids | `given !copyFiles` |
| a query, a `call` | gives what a `given` says | `given myUsage() = { bookmarks: 3 }`, or `given !myUsage()` when it fails |

Only the tool is replaced, never what the language does around it. Whether the caller may read `archive.files` is asked before `address` as always, and a copied file still belongs to one row only.

A reply can't get lost in a test, so "not known" never comes up. What happens then is proven for the language.

A line for a query or a `call` holds for exactly these inputs, and gives the same each time. What it gives has to fit the declared type. In a test with rows of its own, it fails if a procedure asks for something that no line covers, and also if nobody asked for what a line says.

What holds in a test about every case stands [there](#about-every-case).

### A stream in a test

`ana asks followMessages(room.id)` gives what one run of the [stream](backend.md#streams) gives now: `rows` and `next`, as with a list, or `NotFound`. So a test asks again after each change, and says what somebody sees then. That a stream already open runs again when it has to, also after a lost connection, is a promise of the language and its tools. It is the same for each program, so no program tests it. `stream` itself stands only in a procedure.

`steps` and `after`, which [no procedure names](backend.md#older-rows), stand behind the other values, with their name:

```lang
procedure followTitles()
  fails: "Failed to load the notes."

  return stream Note limit 2 pick { title }

test "Older notes come with more steps, or page by page"
  const mia = new User { name: "Mia" }
  save mia
  const ana = new User { name: "Ana" }
  save ana

  save new Note { owner: ana.id, title: "Hers", body: "" }
  save new Note { owner: mia.id, title: "One", body: "" }
  save new Note { owner: mia.id, title: "Two", body: "" }
  save new Note { owner: mia.id, title: "Three", body: "" }

  const latest = mia asks followTitles()
  expect latest.rows == [{ title: "Three" }, { title: "Two" }]
  const all = mia asks followTitles(steps: 2)

  expect all == { rows: [{ title: "Three" }, { title: "Two" }, { title: "One" }], next: Nothing }
  const older = mia asks followTitles(after: latest.next)
  expect older == { rows: [{ title: "One" }], next: Nothing }
```

#### Why Mia never gets it

Ana's note is the oldest, and Mia never gets it, however far back Mia goes. All of these rows have the same `madeAt`, since the clock stands still in a test. The ids are counted up, so `newest` gives the one saved last first. The id that comes along with each row of a stream isn't part of what a test compares.

## About every case

A test that makes its rows is about these rows. A test whose `given` lines name a type is about every row, person and value of that type:

```lang
test "Whoever may edit a bookmark changes its title, and nothing else"
  given article: Bookmark, asker: User, newTitle: Bookmark.title

  const answer = asker asks updateBookmark(article.id, newTitle)

  if (asker.id == article.owner || asker.id in editor(article.team))
    expect answer == { id: article.id, title: newTitle, url: article.url }
    expect read Bookmark where { id: article.id } == article with { title: newTitle }

test "Nobody else changes a bookmark"
  given article: Bookmark, asker: User, newTitle: Bookmark.title

  const answer = asker asks updateBookmark(article.id, newTitle)

  if (asker.id != article.owner && !(asker.id in editor(article.team)))
    expect answer != Worked
    expect read Bookmark where { id: article.id } == article

test "Who can only read a bookmark is refused, and who can't read it doesn't find it"
  given article: Bookmark, asker: User, newTitle: Bookmark.title

  const design = read Team where { id: article.team }
  const answer = asker asks updateBookmark(article.id, newTitle)

  if (asker.id != article.owner && !(asker.id in editor(article.team)))
    if (asker.id in reader(article.team))
      expect answer == Refused
    if (!(asker.id in reader(article.team)))
      if (design == Nothing)
        expect answer == NotFound
      if (design != Nothing)
        if (asker.id == design.owner)
          expect answer == Refused
        if (asker.id != design.owner)
          expect answer == NotFound
```

The first says who has to succeed, the second that everyone else changes nothing, and the third what they are told. None is enough alone: a program that refuses every editor would pass the second, and one that lets everybody in would pass the first. In the third, a program that says `Refused` to a stranger instead of `NotFound` gives the wrong answer, though it changes nothing.

### What the lines mean

- **`given article: Bookmark`** is any bookmark in any database that keeps to the tables: their types, `unique`, what points to what, and `always`. `given newTitle: Bookmark.title` is any value that fits this field, and `given newRole: TeamRole` any of an enum. What stands behind the colon is written as for a parameter, or is the name of a table. Several can stand on one line, with commas, each with its own type. What sets something, such as `given now = "2030-02-01"`, has a line of its own. The name in front of the colon is one of our own, so unlike a parameter it can't be a word of the language.
- **One such line makes the whole test one about every case.** `new`, `save` and `expect someone asks` can't stand in it. Without such a line, it is a test with rows of its own.
- **Two names can stand for the same row.** `given person: User, asker: User` includes the case in which people ask about themselves. A test that means two different people says so with an `if`.

### Rows, roles and values

- **Rows and values are any, and tools do their work.** What else is stored is any too. Tools, checks and the time are as in every test: each tool works, each check passes, and it is January 1, 2030, unless a line such as `given !copyFiles` says otherwise. So a test can say that something has to work. A query or a `call` without such a line gives any value of its type, and within one case the same for the same input. With such a line it gives what the line says for this input, and any value for others. Such a line has to be used in at least one case.

- **`asker.id in editor(article.team)`** asks whether somebody has a role. Only a test can use a role like this, and it asks for no right. If what goes in is nothing, nobody has it. Like a `read`, it looks at the rows as they are after the last `asks` above it. A role that takes its `holder` can't stand here, since nobody has it for good.

- **The `given` lines stand on top,** before every `const` and `asks`. A `where { id: article.team }` with nothing in it finds nothing.

- **`visitor asks`** is about somebody without an account. `given asker: User` never is one.

- **A `const` before the first `asks`** holds what was there before: `const before = list TeamMember`. A `list` in a test needs no `limit`. Without one it is a plain list of all rows that fit, in the order of their ids, with no `rows` and no `next`. So `expect list TeamMember == before` says that nothing in this table has changed, been added or gone.

### Conditions, and what isn't covered

- **`if` needs no `return` here** and may hold `expect`, `const` and a further `if`. A `const` made inside is known only inside. What its condition says holds inside, and what an `expect` says holds below it. After `answer == Worked` the fields of the answer can be used. An `expect` that stands under no `if` has to be true each time.
- **What isn't looked at isn't covered.** Unlike in a test with its own rows, a change that no `expect` names doesn't make it fail, and no `expect` about the answer is asked for. Which rows can change at most is what `only` says, and that is proven for each procedure anyway.

### What the compiler says

**The compiler says how far it got.** It first tries the test with made-up cases, a few hundred, always the same ones for the same program.

If one fails, the program doesn't compile, and the compiler prints this case as a test with rows of its own, made smaller as far as it got within a limit.

A case that is too large to be written down is only named by its number, together with what was wrong. Then it tries to prove it. In the end it says one of two things for each test:

- `proven for every case`
- `tried with 500 cases, 237 of them reached an expect`

So far `roleplay test` says only the second, and `scripts/proven` says both for the tests in `testdata/proven`, with the reason why one isn't proven: [proof.md](proof.md#tests-about-every-case-proven). The two aren't the same, and the second is never called proven. Whoever wants only proven tests can ask for that when it compiles. Unless it is about a [function](functions.md#tests), a test needs at least one `asks`, and at least one `expect` that holds what came of it against something known without it. What came of it is the answer, the stored rows or the messages. Known without it are a fixed value, a `given`, and a `const` from above the request. So `expect answer == answer` may be written, but isn't enough. Each `expect` has to be reached by at least one of the made-up cases. Otherwise the test fails, also when it is proven: one that never looks at anything is always true. The message says that these cases missed the `expect`, and not that nothing can reach it.

### How the cases are made

**The cases are made to aim.** Most have few rows, so that people often own the row they ask about, and some are given a role on purpose.

Numbers and texts are often the ones that the test or the program names, or right beside them, and the same value often stands in two places. A few things are not as free as the types are:

- `madeAt` is the time of the test in every row.

- The id of a person is always that of somebody who is there. Any other id can also be one of a row that was never saved.

- A list has at most 100 items, and a text at most 1000 characters, unless the type asks for more or the program has a longer text in it. Most are far shorter. So what happens only with a longer one isn't tried, and where an `expect` needs one, the message says that the cases missed it.

- A test with rows can't name a time other than `now` yet. A case that needs one is printed with the time written out, so that a person can read it, but it doesn't compile.

### Tests that ask too little

**The compiler can't see that a test asks too little.** It helps by breaking the program on purpose, in one small way at a time, and runs the tests again. It names each break that no test notices:

```
line 52: no test notices when this save is left out
line 14: no test notices when everybody has the right to attach
```

It leaves out a `save`, `saveOnce`, `remove` or `if`, or one field that a row sets. It takes a name away from a line under `can`, opens the line to everybody, or lets any value through where `to` names one. It leaves out what it can see to make no difference. Of the rest, some still don't matter: an editor's right to attach does nothing where only the owner may add. So this fails nothing, and a person looks at it. It only does this once all tests have passed and none is missing.

Each break meets the same cases as the program itself, so what changes comes from the break. There is a limit to the work it puts into this. A break that ran into it is named too, as one where nobody knows, and then it says how many more weren't tried.

A test about every case doesn't count for [what is needed](#what-is-needed). Those cases need a test with rows, so that a person sees who gets what.

## Assertions

An assertion says that something has to be true. There are four places for one, and they differ in how much they cover:

| Where | Holds for | Checked by |
| --- | --- | --- |
| `expect` in a test with its own rows | this one example | running it |
| `expect` in a test about every case | each case of the types it names, where its `if` holds | trying it with made-up cases, then proof |
| `only` in a procedure | each run of this procedure | proof |
| `always` on a table | each row, whatever wrote it | proof |

```lang
table Booking
  owner: User
  guest: User
  seats: number(1 to 20)
  taken: number(0 to 20)

  always
    guest != owner
    taken <= seats

  can
    read: owner, guest
    add: owner
    edit(taken): owner

procedure takeSeats(id: Booking.id, taken: Booking.taken)
  fails: "Failed to take the seats."
  only: edits Booking where { id }

  const found = read Booking where { id } pick { seats }
  if (found == Nothing) return NotFound
  if (taken > found.seats) return Refused "There aren't that many seats."

  save found with { taken: taken }
  return Done
```

### What always can say

`always` compares fields of one row with each other or with a fixed value. Each line is true or false, never something in between. If a field is `optional`, `==` and `!=` work with it: nothing is the same as nothing, and different from every value. For `<` and the like, nothing has to be ruled out in the same line. An `always` has no `if`, so there is one form for it: `taken == Nothing || taken <= seats`. The line begins with the field, `== Nothing` and `||`, once for each `optional` field it compares like that, and what comes after the last of them can use these fields. Otherwise it doesn't compile. Where else a comparison with `Nothing` may stand is in [backend.md](backend.md#how-it-is-written).

 A procedure that could save a row where it isn't true doesn't compile. Take the line with `Refused` away, and `takeSeats` is such a procedure. So an assertion never fails while the app runs: it has made sure beforehand that the check is there.

One thing changes a row without a `save`: when a row is removed, an `optional` field that points to it becomes nothing. So `always` has to stay true when any of these fields becomes nothing. If it doesn't, the table itself doesn't compile.

It can't be about several rows, such as "no more than five bookings for each user". Two requests at once could break that together. A `unique` is the one rule about several rows there is.

### In the database

The database holds each `always` as well, as a [rule beside the table](migrations.md#how-the-tables-are-changed). SQL has a trap there: it lets a row through when a comparison meets NULL and comes out as "unknown". That can't happen here, since `==` becomes the comparison that treats NULL as a value (`IS` in SQLite, `IS NOT DISTINCT FROM` in Postgres) and `!=` its opposite (`IS NOT` and `IS DISTINCT FROM`), and the others never meet a NULL that decides. We tried this in SQLite. So the check lets through exactly the rows the proof does. The proof makes that unnecessary for our own procedures.

It is there for everything else: an older version of the app that still runs while the new one goes out, or somebody who changes a row by hand. When `always` is added to a table that has rows, the step that adds the check looks at all of them, and fails if one doesn't fit. Only then does the new version go out.

## What is needed

While the tests run, the compiler writes down each question to a table: which place in which procedure asked, for which right, and what came out. The answer at the end doesn't count, since `Refused` can come from many places. Then it asks for these, as far as they can happen:

- each name in a line under `can` that some procedure uses: once where it says yes. `read: owner, guest` needs an owner and a guest. It counts for each name that says yes, also when another one does too. For a write, the whole line has to let it through: the row as it will be, and the values behind `to`.
- each question a place asks: once where no name says yes, so that the right is missing. Fields with the same lines under `can` are one question. A read asks only about rows that fit its `where`. Changing a field asks two of them, about the row as it was and as it will be. If a place changes two fields, it asks for each. So if an owner gives a row away, and `edit(owner)` is only for the owner, that is a no to the second question. A stranger who tries is a no to the first. Both are needed.
- each value behind a `to` under `can`: once where it fits, and once where somebody who may set only this one tries another. In an `add` it fits once all values of its line do.
- each `Refused` written in a procedure: once.
- where two `add` lines name values: once a row that takes a value from each, by somebody who has both, if anybody can have both.

### What can't happen

The `Refused` of an `atMost` isn't among them. It is to be [proven for the language](backend.md#what-is-proven-once-for-every-program), and the glue is tested for it, as [piece 14](pieces.md#piece-14-writing-in-the-engine) lists. Neither is done yet.

Some of these can't happen. If only the owner can read a note, a procedure that reads it first never gets as far as asking whether somebody else may edit it. The compiler leaves out what it can see to be impossible: it knows what an earlier `read` has asked already, what an `if` such as `found.owner != me` has ruled out, which fields are set to `me`, and whether the procedure takes a secret. It doesn't work out what a role comes to, or what is true of a number.

Where it can't tell, a person puts the case on a list beside the file. For `bookmarks.roleplay` that is `bookmarks.never`. Each case stands there as the compiler writes it, and the reason right below it, two spaces further in:

```
openLink: somebody may not read url, title of Bookmark
  Who sends the token of a link may read the bookmark that it points to.
```

A case on that list that a test does reach is an error, and so is one without a reason, or one that no test is asked for. The list is trusted, so it is read like a function by hand.

### When something is missing

All else that is missing is an error too, with the line it is about. So a `Refused` that can't be reached shows up as one that no test reaches. A place that asks for something nobody may ever do is an error that no list takes away. A line under `can` that no procedure uses needs no test, and the compiler points it out.

What is missing is looked for only when all tests of the program have passed.

Loading, permissions and half written data need no more than that. Those are proven.

## How it runs

There is no database and no server. A procedure takes rows and a question, and gives an answer and a list of writes. The compiler does exactly that, with the meaning the proofs use. Nothing happens at the same time as something else, since what then holds is proven.

It is no proof that Drizzle or D1 do their part. They have tests of their own, once for all apps.

## How they are used

- **Behavior first.** The tests of a domain are written and read before its procedures.
- **They are the documentation.** The compiler prints them as a page: each title as a sentence, with who may and who may not.
- **No glue.** The title behind `test` is only a title. What is below it is the language itself.

Given, when and then from BDD are still there without their names: what stands before the first `asks`, the `asks`, and the lines with `expect`.

## New words

| Word | What it means |
| --- | --- |
| `test` | An example that has to come out as it says, or with typed `given` lines a statement about every case. |
| `expect` | A condition that has to be true. In front of `someone asks`, the table of who gets what. |
| `given` | With a colon and a type: any row or value of this type, so the test is about every case. With `=` or `!`: sets what no row can say. That is the time, what a query or another Worker gives, a check that doesn't pass, or a tool, a query or another Worker that fails. |
| `someone` | Each person in the table below, one after the other. |
| `again` | The last request once more, with the same number. |
| `asks` | Stands between the person and the procedure. |
| `visitor` | Somebody without an account. |
| `Worked` | All went well, whatever the procedure gives back. |
| `sends` | A message that is kept with the write. All of them have to be named. |
| `always` | On a table: what is true for each of its rows. Has to be proven, or it doesn't compile. |
