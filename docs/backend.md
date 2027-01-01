# roleplay, the language for back ends

The tenth draft, after nine reviews. The words are in [dictionary.md](dictionary.md). [teams.md](teams.md) shows permissions, and [shares.md](shares.md) tries it on a hard case.

## What it is for

Most applications do the same things: people sign up and sign in, have roles, and create, read, change and delete rows they have a right to. Each app builds that again, with a library for each part and checks to hold them together. Roleplay is there to take that complexity away.

**An app should outlive the tools it runs on.** So its logic is proven, and stands apart from them. A program says who may do what and what happens. Which database, which login and which way of sending does the work is named in a few lines with `use`. A tool can be swapped, and the program and its proofs stay as they are.

Roleplay is a domain-specific language. It stands at the front of an application, as a router to procedures: each request goes to one of them, and the tables say who may do what.

A procedure can hand what is more complex to code elsewhere. Many applications need no more than this, and can be written in it alone: signing in, roles, teams, sharing, messages between people, and creating, reading, changing and deleting rows.

What only other code needs doesn't go into the language. That keeps it small, and small is what makes it easy to verify.

A program in it is easy to verify formally. A table says who may do what with its rows. A procedure says what is read, what is decided and what is written. Everything else is done underneath, by plugs such as tRPC, Drizzle and D1.

## An example

```lang
table Note
  owner: User
  title: text(1 to 256)
  body: text(0 to 65536)

  can
    read: owner
    add: owner
    edit(title, body): owner
    remove: owner

procedure updateNote(id: Note.id, newTitle: Note.title, newBody: Note.body)
  fails: "Failed to save the note."
  only: edits Note where { id }

  const found = read Note where { id } pick { id, title, body }
  if (found == Nothing) return NotFound

  const updated = found with { title: newTitle, body: newBody }
  save updated
  return updated pick { id, title, body }
```

## How it is written

- One thing is one word. `signedIn` and `updateNote` are written together.

### Blocks

- Blocks go by indentation, as in Python. No brace opens or closes one. A line that opens a block is followed by at least one line two spaces further in than its own beginning. These are the only ones that do: `table`, `can`, `always`, `procedure`, `change`, a `function` with a body, `query`, `only:` when several lines follow it, an `if` without its `return` on the same line, `for`, `together`, `test` and, in a test, `expect someone asks …`. After any other line the next one can't be further in. A line further out ends each block that began further in, and has to stand exactly where one of the open blocks stands.

- A line that ends inside open braces, parentheses or square brackets goes on in the next one, and both count as one line. How the parts after the first are indented means nothing. Empty lines and lines with only a comment mean nothing either. A tab doesn't compile.

- The block of an `if` can stand on the same line when it is a single `return`: `if (found == Nothing) return NotFound`. Below it is right too. The formatter always takes the one line, unless that gets longer than 100 characters.

### Braces and colons

- Curly braces hold names, and never a step: the values of an `enum`, the checks of a `caller`, what a file takes from another one, and above all fields: `where { id }`, `with { title: newTitle }`, `pick { id, title }`, `return { url: Nothing }`. As in TypeScript, `{ id }` is short for `{ id: id }`, where the second id is a name in the procedure. `pick` is different: it lists fields of the row before it, so `kept pick { id }` is always the id of kept, whatever else is called id. A colon can't stand in a `pick`. Who wants another name for a field writes `return { bookmark: kept.id }`.
- A line that begins with a word and a colon describes, and never does anything. Inside braces there are no such lines, only fields, also when they are written one below the other. There a word like `count` before a colon is the name of a field, as long as it isn't one that is a value itself, such as `me` or `Done`. There are two kinds:
  - **A word of the language** decides what can stand behind it, and those words mean something only there: a text behind `fails:`, a number and a time behind `atMost:`, `adds`, `edits` and `removes` behind `only:`, a caller behind `who:`, and people behind each right under `can`, such as `read:`.
  - **A name of our own** stands for what is behind it: a type in a table or for a parameter, a value inside braces.

### Promises and steps

- One promise stands behind `only:` on the same line. Two or more stand below it, each on its own line. Only one of the two compiles, so the same program always looks the same. Plain names stay on one line with commas, as in `read: owner, editor(team)` and `reads: Bookmark, Capture`.
- A query says `gives` once for each thing that comes back, each on its own line: `gives bookmarks: number(0 to 1000000)`. It has no colon behind the word, as in a function. A query has no steps, so this can't be mistaken for one. A `return` is a step and ends the procedure, so there is never a second one below it.
- A step begins with a word and no colon: `const`, `if`, `for`, `together`, `save`, `saveOnce`, `remove`, `notify`, `log`, `cache`, `return`.
- A procedure begins with its head: `who`, `fails`, `atMost` and `only`, each once at most and in this order. `fails` is always there. Then comes the body, and none of these lines can stand in it.
- `const` names a value. Nothing can be given a new value.
- `if` always ends in a return, so there is no else. Every way through a procedure or function ends in a return, or it doesn't compile.

### Copies and rows

- `found with { title: newTitle }` is a copy of a row with other values, as `{ ...found, title: newTitle }` in TypeScript. Here the short form isn't allowed, so one always sees what is set. The row it came from stays as it was. `id`, `madeAt` and fields the table works out can't be named there. The compiler remembers which row it came from and which fields were named, also after a second `with`.
- `where` says which rows, with a field and a value for each condition: `Note where { id: found.note }`, `TeamMember where { team, user }`. All of them have to hold. A value is compared with "is equal to", or with `in` before a list: `{ receiver: in friends }`. Whatever needs more than that is a query. Nothing is equal to Nothing, in SQL too: the tools compare with `IS` or `IS NOT DISTINCT FROM`, never with `=`, where a field can be empty. A list behind `in` holds no Nothing.
- `read` and `list` always say with `pick` which fields they want: `read Note where { id } pick { id, title }`. Each has its own, also when two stand on one line. Only in a test can they do without, and then give whole rows. It stands on the same line, or goes on in the next one inside the braces.

### Nothing, and fields that are unique

- A comparison with `Nothing`, by `==` or `!=`, stands alone: it is the whole condition of an `if`, an `every` or an `expect`. It is no part of a `&&`, `||` or `!(…)`, and has no name. Two of them are two lines. So one line alone tells what is ruled out: below `if (found == Nothing) return NotFound` found is there, inside the block of `if (found != Nothing)` too, and in a test below `expect found != Nothing`. Nothing else rules it out. `!every (…)` is fine, since the `!` stands before the `every` and not in it. There are two places without an `if` where it may stand beside something else: in a `role`, behind `&&`, where it only asks whether a row is there, and in an `always`, in the one form that [tests.md](tests.md#assertions) shows.
- Behind `read`, `edits` and `removes`, the fields of the `where` are either `id` or all fields of one `unique`, each compared with "is equal to" and never with `in`. A field in a `unique` can't be `optional`. So it is one row at most. Behind `list`, `count` and `adds` they can be any.

### Names and symbols

- Tables and enums begin with a capital: `Note`, `TeamRole`. So in `team: Team.id` one sees that the first is a name for a value and the second the table. The language brings one of them, `User`, and seven words more: `Nothing`, `Done`, `NotFound`, `Refused`, `SignedOut`, `AlreadyDone`, and `Worked` in tests. All else begins with a small letter: every other word, `true` and `false` too, the types `text` and `number`, and our own names for fields, parameters, roles, callers, functions, queries, procedures and values. The other way round doesn't compile. Inside a name capitals are fine, as in `updateNote`.
- In a procedure a dot reads a field of a row that was read. It never goes to the database. A field that points to another row holds its id, and that row is read with `read`.
- `==` and `!=` bind tighter than `&&` and `||`. Mixing those two needs parentheses. `!` stands before parentheses, a check or `every`, as in `!(…)` and `!every (…)`. Comparisons can't be chained: `a == b == c` doesn't compile. A single `=` only gives something its value, behind `const` and, in tests, behind `given`. It never compares.
- A comment starts with `//`.

There is no throw, no null, no any type, no class, no import of code in another language, no time or chance except `now` and `newSecret`, and no way to reach a database directly. What one file uses from another stands on top of it, as `from teams take { Team }`. [domain.md](domain.md) has the rules for that.

## Types

Every value has a type, and a program where they don't fit doesn't compile. A type is written only where something new comes in:

- **A field of a table** states its type, once. `title: text(1 to 256)` is the only place that says what a title is.
- **A parameter** says what it is: `id: Note.id` is the id of a note, `title: Note.title` is whatever a title is, and `friends: User.id[1 to 50]` is a list of ids of users. In a table, a field such as `owner: User` points to a row, and holds its id.
- **What a query or a function by hand gives** states its types, since the language can't look inside. A function that calls itself states them too, and they are proven. [functions.md](functions.md) has more on functions.

Everything else is worked out. In `const found = read Note where { id } pick { id, title }`, found is these two fields of a note, or nothing, because `read` says so. After `if (found == Nothing) return NotFound` it is there.

This works without guessing because there is little to work out: no types with parameters, no classes, no functions passed around.

### What can be worked out

**What can be worked out:** the type of each value, whether it may be nothing, how long a text is, how large a sum can get, whether it is private, and what a procedure may touch.

**What can't:** how long a title should be, who may do something, and what a procedure is for. Nobody but the author knows these. So they are written down: in the table and in `only`.

A type is the smallest kind of proof. `text(1 to 256)` already means that no longer title can get in. `only` is for what a type can't say.

## Who may do what

Every permission stands on a table, under `can`, and nowhere else. A procedure doesn't mention any. It reads and writes, and the language asks the table each time. What isn't listed, nobody may do.

```lang
enum TeamRole { reader, editor }

caller signedIn { knownUser, sameSite, tokenLimit, currentTerms }
caller member { signedIn, fullAccount }

role editor(t: Team.id) from TeamMember where { team: t, role: TeamRole.editor } take user
```

Behind a right stands who has it. That can be one of three things, and each looks different:

| What | Looks like | Means |
| --- | --- | --- |
| A field that holds a user | `owner`, or `team.owner` through one dot | the user written there |
| A role | `editor(team)`, with parentheses, or `editor(inside.team)` through one dot | the users found in another table for the row that this field points to |
| A caller | `member` | a fact about who is asking, whatever the row |

A comma means or, `&&` means both: `add: owner && member`.

### The rights

| Right | When it is asked for | Which row it looks at |
| --- | --- | --- |
| Read | by `read`, `list`, `count` and a row opened in a `return` | the row as it is |
| Add | when a new row is saved | the row as it will be |
| Edit | when a row that was read is saved, for the fields named in `with` | the row as it was, and as it will be. A value behind `to` is held against the new one |
| Remove | by `remove` | the row as it was |
| Attach | when a saved row points to this one and didn't before | the row pointed to, as it was, or as it will be if it is new |

`read` and `edit` can name fields. Rights add up field by field: who is in two roles has the fields of both. A field that no line names has no right.

`attach` closes a hole that is easy to miss. Whoever can point a share at a bookmark can give it away. So the bookmark says who may point at it, and every table that ever points there is covered. Pointing to a `User` needs no right, since people don't belong to anyone.

A dot to a row that is made in the same write reads its new values. So a new bookmark and its archive can be saved at once. A role is different: it only finds rows that were stored before the write. So nobody can let themselves in with the same write that needs it.

#### When they are asked

The rights for a write are asked first, before the write is tried. That goes for `saveOnce` as well, even if the row turns out to be there already. If one is missing, the database stays as it is, no message goes out, and the caller gets `Refused` with a fixed text, "You may not do this." What came before the write stays: a line in the log, a copied file that is cleaned up later, a check that has counted.

`Refused` never tells whether a row is there that the caller can't see. A failed write can: when a `unique` is broken, such as a name that somebody else has, or when a row can't be removed because another one needs it. Nothing hides that, so whoever writes the table has to know it. A procedure that wants a better one checks first and says it.

### Which value

A right can say to which value somebody may set a field. Without that, whoever may turn an editor into a reader could turn a reader into an editor as well, and only the procedure would stand in the way:

```lang
table TeamMember
  team: partOf Team
  user: User
  role: TeamRole
  unique(team, user)

  can
    read: user, team.owner, editor(team)
    add: team.owner
    add(role to TeamRole.reader): editor(team)
    edit(role): team.owner
    edit(role to TeamRole.reader): editor(team)
    remove: user, team.owner
```

The owner gives out any role. An editor can bring somebody in as a reader and turn somebody into one, and nothing else.

#### How it is asked

- **Behind `to`** stands a value of an enum, `true`, `false`, `Nothing`, `me` or `now`, and it has to fit the field. No other field and no parameter can stand there.

- **It is asked with the write,** about the row as it will be. Each write is asked by itself. So neither a second edit nor removing the row and adding it again gets anybody further than one line allows.

- **`edit` is asked field by field.** Each field that stands behind `with` needs a line that names it, fits its new value and lets this person in, also when the value is the one it had. The line has to let them in on the row as it was and as it will be. The value has to fit only the row as it will be.

  That can be another line for each field. A line that names the field without `to` allows every value. With `edit(title, finished to true)` somebody may set any title, and `finished` only to true.

- **`add` is asked for the whole row.** One line has to let this person in and fit all its values at once, and two lines are never mixed. Say a team's writers may `add(role to TeamRole.reader, paid to false)` and its cashiers `add(role to TeamRole.editor, paid to true)`. Then somebody who is both can add either row, and no editor who hasn't paid. `add` names fields only with a value, and those it doesn't name can be anything. `add` without parentheses allows every row. `saveOnce` is asked in the same way.

#### What it leaves alone

- **The value before doesn't count.** In this table an editor can turn another editor into a reader. Where that is wrong, the line has to go, since a right can't say "only from".
- **A removed row can empty a field without this right.** An `optional` field becomes nothing when the row it points to goes, and [nobody is asked for a right on it](#rows-that-point-to-rows). With `team: optional Team` and no `edit(team)` at all, whoever may remove the team still empties `team` in each bookmark. Where that is wrong, the field isn't `optional`, and the team can't go while a bookmark points to it.
- **If the value doesn't fit,** the right is missing, and the caller gets `Refused` as for any other.

### Roles

A role is a lookup. The id of a row goes in, and people come out. `editor(t: Team.id)` reads: from TeamMember, the rows whose `team` is t and whose `role` is editor, and of those take the `user`.

- `where { team: t }` compares: before the colon always a field of the table behind `from`, behind it the parameter, a value of an enum, or another such field. After it can come more conditions, each with `&&`: `Friend where { owner: receiver, other: sender } != Nothing` asks whether a row is there. Each asks one table, and none stands inside another: before each colon a field of `Friend`, behind it the same as above.
- The parameter has a name that no field of the table has. It holds an id.
- `take` names a field that holds a user, `id` in the table `User`, or `holder` in a table with a secret.
- A role reads fields and never asks for rights, and no role uses another. So looking it up always ends.
- If what goes in is nothing, nobody comes out.
- Under `can`, what goes in is a field of the row or its `id`, or a field one dot away: `editor(inside.team)` takes the `team` of the row that `inside` points to. In front of the dot stands a field that points to another row, and behind it a field of that row. Neither is `id`: where the role takes the id of the row that `inside` points to, it is `editor(inside)`. There is no second dot. Getting there asks for no right, as in `team.owner`.

### Callers

A `caller` is a list of checks that all have to hold. The checks are plugs, and they can ask anything: the login, a limit, Stripe. Each gives yes or no, and none refuses anything by itself: a no only means that this alternative of a permission doesn't count. A public link still works for somebody whose login has run out.

They are asked before the procedure starts, and the answer holds for the whole request, also when the procedure starts again. A caller can name other callers, never in a circle. In the end it is a set of checks, and each check in it is asked once, however many callers name it.

The compiler knows from the tables which ones a procedure can need, and asks only those. A check that counts, such as `tokenLimit`, counts one for each request that brings a token, whatever the procedure needs. A check that doesn't apply says yes: `sameSite` for a request with a token, `tokenLimit` for one from a browser. For a stranger `knownUser` says no, and then none of the others is asked.

`me` is the user who asks. There is one only for somebody who passes `signedIn`. If a table's rules can't be met without it, a stranger gets `SignedOut` before anything is read.

Someone can also come with a secret, such as the end of a public link. They are a `holder` of that row, signed in or not, for as long as the request runs.

A procedure that touches no table has no rule to follow. Only such a one has a `who` line, naming a caller, and it doesn't compile without.

### Which fields

The `pick` behind a `read` or `list` says which fields the procedure asks for. If the caller may not read one of them, `read` gives nothing, and `list` leaves the row out. A procedure can't tell that from a row that isn't there. So the line with the `read` shows all it asks for, and nothing further down changes that. A field it doesn't name can't be used below, or the program doesn't compile. One that is named and never used is asked for all the same. The fields in a `where` are asked for too, so nobody can find out a field by searching for it. A secret is the exception: who sends it has it already, so a row can be read by its secret.

That a row exists, its `id` and its `madeAt` are known to who may read at least one of its fields, and to nobody else. `count` counts only those. So `read Friend where { owner: me, other: person } pick { id } != Nothing` asks for no more than whether the row is there, and for the two fields it compares.

A row made by `with` has the fields its row was read with, and those the `with` sets. Setting a field needs the right to edit it and not the one to read it. So `found with { title: newTitle }` works when `found` was read with `pick { id }`, and its title can go out, since it came from the caller.

### The list of routes

Each procedure is a route. The compiler prints them all with the callers and rights each one needs, so nobody has to gather them from the tables.

## How often

A procedure that writes can say how often one person may do it:

```lang
procedure addNote(title: Note.title)
  fails: "Failed to add the note."
  atMost: 20 each hour
  only: adds Note where { owner: me }

  const made = new Note { owner: me, title, body: "" }
  save made
  return made pick { id }
```

Behind it stands a number from 1 to 1000, then `each`, and `minute`, `hour` or `day`.

### What counts

- **What counts** is each request number of this person and this procedure that was stored in the last 60 seconds, 60 minutes or 24 hours before now. A number is stored whenever the write goes through, whatever the procedure answers after it, and also if a `saveOnce` found its row there already. A request that never got as far as a write, or whose write was undone, has no number stored and doesn't count. One that comes again has the same number, so it counts once.

- **Nothing new is kept for it.** The [request numbers](#what-a-program-means) are stored with the writes anyway, for two days, with their caller and procedure. The moment by the database's clock is kept with them, and that is what gets counted. The time the screen put into the number isn't used, since a screen can lie.

- **When it is asked:** each time the procedure begins, also when it starts again, after a number that was used before has got its answer, and before its first step. Whoever has reached the limit gets `Refused` with a fixed text: "Too often. Try again later." It is counted once more in the first statement of the write. If it is full by then, nothing is written, the procedure starts again, and says so.

- **So two at once can't both be the twentieth.** The database does one write after the other, and the second one counts the first.

### Who it counts, and while two versions run

- **Who somebody is:** the user, however they came in, with a session or a token, also when they bring a link as well. A `holder` who isn't signed in is counted by the row their secret belongs to, so all who have the same link share one count. Nothing says which one it would be with two secrets, so a procedure with `atMost` that somebody without an account can use takes only one. Somebody with an account and a link has both counts, one signed in and one signed out. Whoever is neither can't be told from anybody else. So a procedure that lets such a visitor write doesn't compile with `atMost`.
- **While two versions run,** as in a [release without other tables](migrations.md#a-release-without-other-tables), a request has to keep to the `atMost` of both. The release writes these numbers beside each version under "serves", and both places that ask, before the first step and in the write, go by all that stand there and never by the version's own. If only one of the two versions has `atMost` for a procedure, that holds for both. The other one may still let in a visitor who is nobody, and then that visitor gets `SignedOut` as long as both run. A procedure keeps its count from one version to the next as long as it keeps its name.

### Going back, and several procedures

- **Going back to an earlier database** takes the count back too, since the requests written since then are gone. Somebody can then write as often again.

- **Each procedure has a count of its own.** If two of them add the same kind of row, each needs its line. Both stand in the file with the table, so one sees that there.

It isn't for reading, and not for signing in. A procedure without `only` can't have it. How often somebody may read is up to a check such as `tokenLimit`, and how often somebody may try a password up to the login tool.

## Rows that point to rows

When a row is removed, it matters what points to it. The field says so:

- **`partOf`:** the row goes with it. A share is part of its bookmark. The right to remove the bookmark is enough, and an `only` line that removes it covers its parts.
- **`optional`:** the field becomes nothing. A bookmark outlives its team.
- **Neither:** the row can't be removed while something points to it, and the procedure fails.

Parts can't go in a circle. The first two change rows without asking for a right on them, and that is why they are written in the table where a person sees them.

## Values worked out in the table

A field can be a calculation: `firstName: firstWord(name)`. It isn't stored, is worked out when a row is read or made and before anything is written, and has its own rights. So a table can keep `name` from someone and let them read `firstName`.

`private` and `secret` stick to a value through a `const`, a record and a function. A field worked out in the table is the only place where they come off, unless it is marked again. That makes such a field a decision that a person has to look at: a link's `url` opens the page for whoever has it, so it is as good as the secret.

This is about where a value goes. It isn't about what can be guessed: a program may still write a log line only when a name is empty, and so give that away.

## The shape of a procedure

1. **Read and decide**, taking turns: `read`, `list`, `count`, a query, a `call`, `if`, `const`, functions.
2. **Get ready:** `new`, `with`, `copyFiles`, `address`. The answer is complete here, file addresses included. If one can't be made, the procedure fails and nothing is written.
3. **Write:** one write, or one `together`. On each way through at most once.
4. **Return** what is ready.

`const updated = found with { title: newTitle }` is the row as it will be, known before it is stored. So it can be returned after `save updated`, and after the write nothing stands that can fail.

### Writes

- `save`, `saveOnce` and `remove` are writes. A `together` holds only these, `notify`, and a `for` over them. It gives nothing a name. `new` and `with` can stand right behind `save`. Whatever stands inside their braces is worked out before the first write, functions included, for a `for` with all its items. So the whole `together` is ready as a plan before the database gets it, and the rights are asked for that plan.

- A plan names each row at most once. If two of its writes are about the same row, the procedure fails before the write. All removals come last.

  If one of them would also take away or change a row that the same plan saves, nothing is written and the procedure fails. So every row it saved is there afterwards just as it was prepared, and an answer made from it is true.

- Each field named in a `with` needs its right, even if the value is the same as before.

- A row that is saved or removed was made by `new` or found by `read`. One from a list has to be read again by its id first, since a list may be old.

- Behind `saveOnce` stands `new` with its braces, never a name. So no answer can speak of a row that may not have been stored. Who needs the row reads it first, as `createLink` in [shares.md](shares.md) does.

- `notify` stands only in a `together`. It is kept with the writes and sent afterwards. It goes out even when each `saveOnce` beside it found its row there already.

### What can stand where

- `log` can stand anywhere. It is no write, and it may get lost.

- A procedure without an `only` line has no write and no `notify`. Only such a one can be asked with `call`, and only if it uses no `cache`, no `log`, no `stream` and no `call` itself. It can be asked several times, with different input. The other Worker gets the request number too, but only for its limits: they count one for each number, however many calls come with it.

  A limit is kept for each user or token, as the login tells them, and the number only counts together with that and the Worker that sent it. A number that is new, or older than a day, counts again.

  A request that comes from outside always counts, so nobody can save on a limit by sending the same number twice. Nothing is stored there to give an answer again.

- `copyFiles` stands only in a procedure that writes.

- A procedure that uses `cache` can't write.

- `stream` stands only behind `return`, in a procedure that doesn't write and uses no `call`, `cache` or `address`.

### What it gives back

A `return` names the fields that go out:

- `return updated pick { id, title, url }` takes these from a row. Each of them was named at the `read`, set in a `with` or made with `new`. The rest stays behind.
- `return list Note newest limit 100 pick { id, title }` takes them from each row of a list. `where`, `newest`, `limit` and `pick` stand in this order, so `pick` is last.
- `return stream Message where { chat } limit 50 pick { id, body }` does the same, and [stays open](#streams).
- `return { url: Nothing }` puts an answer together, field by field. Such a set can have a name first, and then goes out as it is. It holds values, sets and lists of them, and never a row, not even deeper inside or in a list.

A whole row never goes out: neither `return updated` nor `return { item: updated }` compiles, also when the set got a name before.

#### Done or fields

When all goes well, a procedure gives either `Done` or fields, and not sometimes the one and sometimes the other. `NotFound` and `Refused` can stand in any procedure beside that. If several returns give fields, they have the same names, also inside a row that is opened. Types come from the table or from what a field is made of. A list and a single row don't mix: if one return gives a `list`, each return with fields does. The same goes for a `stream`. If types differ between two returns, a value and `Nothing` become a value that can be nothing, and two texts or two numbers get the wider limits. Any other difference doesn't compile. A query and a function by hand state behind each `gives` what comes back, since the language can't look inside.

#### Rows opened, and pages

A field that points to a row can be opened inside the `pick` of a `read` or a `list`: `const found = read Share where { id } pick { message, sender { name } }`. Both rows are read in the same moment. Later, `return found pick { sender { name } }` can only give what was opened there. The caller needs the right for each field of the row itself, with the field that points to the opened one. Without it `read` gives Nothing, and `list` leaves the row out. The opened row is asked for by itself: if the caller may not read one of the fields opened in it, only that part is Nothing, and the row around it stays. So its type can always be nothing. The write holds all of it to be unchanged. After a `with` that sets the field that points there, the opened row is no longer part of it, and what was made with `new` can't be opened. There the other row is read by itself first.

A procedure that returns a list or a stream gives `rows` and `next`, and takes an optional `after`, without saying so. A stream also takes an optional `steps`, [see there](#older-rows). `next` is nothing at the end, and else the place behind the last of these rows. Asked with it as `after`, the procedure gives the rows that follow, at most as many as `limit`. A parameter of one's own can't be called `after` or `steps` there.

`Done`, `NotFound`, `Refused`, `SignedOut`, `AlreadyDone`, failed and not known can come beside these fields. The compiler finds out which of them can, so no line names them.

## What a program means

A procedure is a function in the mathematical sense. In go the database, the caller, the input, the time, the secrets and the ids for new rows. Out come an answer and a list of writes with the messages that belong to them.

**It can end in three ways:**

- **An answer.** The writes have all happened.
- **Failed.** The database is as it was. The caller reads the `fails` text.
- **Not known.** The database didn't say whether the write arrived. The caller is told that trying again is safe.

### The request number

**The request number** makes that true. The screen draws it once for each click and keeps it when it tries again. It belongs to the caller, the procedure and the input, and is stored in the same moment as the writes. The answer isn't stored.

With it are kept only the rows it really added, each as its table and id, in the order they were saved. A row that `saveOnce` found there already isn't among them. When the number comes again, nothing is written, and the caller gets `AlreadyDone` with those of these rows they may read now, each by the rules of its own table. The screen then loads what it shows, with the rights of that moment, and another program can read the rows by their ids. So nobody gets something from an old answer that they may no longer see.

With another caller or another input the number is refused. Input is compared after spaces are cut off and doubles dropped. The number holds the time it was drawn. The moment it was stored is kept beside it, for [how often](#how-often). All this goes in a fixed order, by the database's clock:

### When a number comes again

1. A number older than a day or from the future is refused, even if it is still stored.
2. If it is stored with another caller, procedure or input, it is refused.
3. If it is stored with the same, the answer is `AlreadyDone`.
4. If not, and somebody has reached a limit from `atMost` that [holds just now](#how-often), it is refused.
5. If not that either, the procedure runs, and the first two and the limit are checked once more with the write. A number can be stored only once, so when two run at once, the second one's write breaks on it, is undone, and starts again with step 1.

A request that is still running and only lost the database's reply doesn't go through step 1. If it finds its number stored with the same caller, procedure and input, the write has happened, by this run or by another one with the same number. It can't tell which, so it doesn't give the answer it prepared but `AlreadyDone`, as in step 3. When its time limit is over before it knows, the answer is "not known".

Numbers are deleted after two days, so none goes missing while it can still be used.

### Two at once

**Two at once.** The write only happens if all it was decided on still holds: each row that `read` found still holds every value the read gave and may still be read, with those opened in it and what its worked out fields came from, each it gave nothing for would still give nothing, and each right still holds. This is checked in the same moment as the write.

If not, nothing is written, and the procedure starts again. So the reason needn't be known: if the row changed, the new one is read, and if the right is gone, `read` gives nothing now or the write is refused. The same goes for a broken `unique`. Each new start draws new secrets and keeps the ids. After three times it fails.

A list, a count, a query and a `call` aren't held that way. They may be old, so nothing proven can rest on one.

### When nothing is written

**When nothing is written,** each `read` and `list` is true for one moment during the procedure, rights included. Two of them can be from different moments. If a right is lost in between, what was read before is still given back, and what is read after isn't there.

So whoever opens a public link while it is being turned off gets the page, the page without its archive, or `NotFound`. A file address is only made if the right is still there at that moment. Otherwise the procedure starts again, as after a write that didn't happen, and then finds what is left. As always, it fails if that doesn't work out within three times and the time limit.

### It always ends

**It always ends.** A `for` goes over a list with a most. A function can call itself only with the rest of a list, or with a number that gets smaller and has a smallest, and functions can't call each other in a circle. [functions.md](functions.md) says when the compiler sees that. The whole request has one time limit, which each plug and each `call` gets the rest of. If it runs out before the write, or a function goes too deep, the procedure fails and nothing is written. If it runs out during the write, the answer is "not known".

## Screens hear of changes

Each write leaves a note with the name of each table it changed, in the same moment. Each note has a number, higher than those before. When a row is removed, that includes each table that points to it with `partOf` or `optional`, whether or not a row there was hit. The compiler knows these from the tables. Afterwards everyone signed in whose open screen shows a procedure that reads this table, or needs it for a right, is told: ask again. Nothing else is in that message, not even which table.

It does tell that something was written somewhere, and that is accepted. The screen asks as always, with the rights of that moment, so whoever just lost one sees it disappear.

The compiler knows which procedures read which tables, so no program can forget it. A query says which tables it looks at, so it is covered. What another Worker changes isn't. It may tell someone for nothing. A plug may tell fewer people if it is sure that nothing changes for the others.

It can arrive twice or late, and not at all while the screen is offline. So a screen also asks again when it comes back. Without an account a screen isn't told.

## Streams

A stream is a list that stays open and up to date. It is there for screens on which something new arrives all the time, such as the messages of a [chat](chat.md). One writes by a normal request, and only the reading stays open.

```lang
procedure followNotes()
  fails: "Failed to load the notes."

  return stream Note limit 50 pick { id, title }
```

### What it means

**A stream is its procedure, run again whenever what it gives could have changed.** The screen always has what the latest run gave: the latest rows, at most as many as `limit` says, and `next` if there are older ones.

1. The stream looks up the number of the latest [note](#screens-hear-of-changes), and then runs the procedure.

2. It sends the answer.

3. When there is a later note about a table that the procedure or one of its rights looks at, it does both once more. The compiler knows these tables. The number is looked up before the run, so a write that comes in between is noticed the next time.

4. It sends the new answer, whole, and the screen puts it in place of the one before: the rows, their order and `next`. If it is the same as the last one sent, it sends nothing. After "failed" it always sends it, since the screen has taken the rows away.

So a new message appears, a deleted one goes away, and a new name shows up beside each message. If one of 50 rows goes, an older one moves up. All of it follows from the same rule.

No answer builds on an earlier one, so one that got lost or was dropped does no harm. Fifty short rows are a few kilobytes, and Cloudflare doesn't charge for sending. Whoever has scrolled back ten steps gets ten times as much each time.

### Who gets it

- **Whatever goes out comes from a run of the whole procedure,** with each `if` and each right in it and the checks of the `caller`. So a stream can't show what the procedure wouldn't give. If a newer run has begun, what an older one gave and wasn't sent yet is dropped.
- **If the procedure gives `NotFound`, `Refused` or `SignedOut`,** that is sent, the stream ends and the screen empties.
- **If nothing the caller may read could ever fit the `where`, the answer is `NotFound`** and not an empty list. With `where { chat }` and the right `inChat(chat)`, that is so for whoever isn't in the chat. The compiler sees whether a right hangs only on fields that the `where` settles. If it doesn't, the stream stays open and can be empty.
- **Once a minute the procedure runs again, also without a note.** That finds what no write tells: a login that ran out, new terms, or a right that depends on the time. Only the limit for requests is counted once, when the stream begins.

As with every `read`, a row was allowed at the moment it was read. A right that is lost while an answer is on its way comes too late for that answer, and the next run finds it.

What was sent can't be taken back, and a screen that is offline keeps showing what it had, as with a list. When it comes back, it gets a new run or `NotFound` before anything else.

### After a lost connection

The stream begins anew, with a run, and the screen puts the answer in place of the rows it had. It says nothing about where it was, so nothing can be wrong about that. A message that was written and deleted meanwhile is never sent.

### Older rows

Whoever scrolls back makes the stream longer. Every stream takes an optional `steps` from 1 to 10, without the program saying so, and keeps that many times its `limit` up to date. With `limit 50` and three steps those are the latest 150 rows. The screen asks for one step more when somebody reaches the end and `next` isn't nothing.

**So all that a screen shows comes from one answer.** Nothing has to be put together from parts that were read at different times. No row is there twice or missing in between, and one that was deleted goes away however old it is.

#### More steps, and a lost connection

- **For another number of steps the screen begins a new stream.** The old rows stay until its first answer is there. Until then the old one counts: a new answer from it is shown, and if it says `NotFound`, `Refused`, `SignedOut` or "failed", the rows go away. The new one is given up as well then, since its answer may have been read before the right was lost, and what still comes from it is dropped. After "failed" a further stream is begun. After the others only a person begins one, by opening the page again.

  With the first answer of the new one the old one is closed, and what still comes from it is dropped. For another login or other input the old rows go away at once, and nothing from the old stream counts any more.

- **After a lost connection the screen asks for as many steps as before.** It keeps the ids of the rows it had before the connection was lost until this is done. If none of them is in the answer, more may have come than fit. Then it asks for one step more, until one of them is there, `next` is nothing or ten steps are reached. What it shows meanwhile doesn't count, only the rows from before. At ten steps with none of them there, the ones it had are far back, and are found by reading on as below. So nothing that came meanwhile is left out in silence.

  To tell the rows apart, each comes with its id, also when `pick` doesn't name it. Whoever may read a field of a row may know its id.

#### Where a stream ends

- **Ten steps are the end of a stream.** To read further back, the screen asks the same procedure with `after`, as with any list. That gives one page of at most `limit` rows and ends. `after` and `steps` together are refused. It is shown by itself and not below the stream, as a load with the rules of [frontend.md](frontend.md). Going back to the latest rows begins the stream again.

### Its time

Each run is a request like any other, with the same time limit. If one fails, it is tried again. If none has worked within one time limit after the note, the stream says "failed", and the screen takes the rows away and says that it couldn't load, as it does with any load.

The note may have been about a lost right. When a run works again, the rows are back.

A run without a note, once a minute, works the same way. A screen that is offline has heard of no note, so it keeps what it had until it is back.

A stream that keeps failing for a minute ends, and the screen connects again, waiting longer each time. How long a connection stays open has nothing to do with all that. The tool may close one when it likes, since beginning anew is always right.

### How it travels

The program doesn't say it. One of these two lines does:

```lang
use sse for stream
```

```lang
use webSocket for stream
```

SSE is an answer over normal HTTP that doesn't end. A WebSocket is a line of its own, open in both ways. Here it is used in one way only, so both do the same. SSE comes first, since it is less to build.

### What is proven, and what is tested

**To be proven once, for the language.** None of it is in Lean yet:

- All that a stream sends came from a run of its procedure, so all that is proven about the procedure holds for the stream.

- A second run gives the same, if nothing changed that goes into it: the tables that it and its rights look at, the time if it uses it, and what the tools say that check the caller. The notes tell of the first. The other two are why it runs again once a minute.

#### What the glue has to keep

**What the glue has to keep.** The same tests run over SSE and over a WebSocket:

- A note is stored in the same moment as its write, and later writes have higher numbers.

- After a write the procedure runs again within a second or two, and within a minute if a tool that should tell of it failed.

- Answers arrive in the order of their runs, or not at all.

- What the tools say about the caller is asked anew in each run, and never remembered.

- A screen that comes back gets a new run first.

- With three steps open, a message far up that is deleted goes away, also when that happens while the screen is offline.

- When one new message comes with three full steps open, the answer has the newest 150, and the one that fell out is the first behind `next`.

- After 60 and after 130 new messages without a connection, the screen has all of them without anybody scrolling.

#### When somebody is taken out or a run fails

- Whoever is taken out while a new stream is still on its way sees the rows go away when the old one says so, and they don't come back when the new one's answer arrives after that.
- When the last older row goes, `next` changes, though the rows shown are the same.
- When each run fails after a note, the rows go away. When one works again, they are back, also when nothing about them changed.
- What an old stream sends after the first answer of a new one, or after `NotFound`, isn't shown.
- Somebody taken out of a chat gets `NotFound`, also when it happens while they are offline.
- A stream whose screen is gone ends, and leaves nothing open.
- A Durable Object that slept knows the procedure, its input and the login again, asks the login anew, and runs.

### What tRPC does, and what is left

Looked up on December 31, 2026, in its docs on [subscriptions](https://trpc.io/docs/server/subscriptions) and the [SSE link](https://trpc.io/docs/client/links/httpSubscriptionLink). Nothing was run yet.

| What a stream needs | tRPC | Our glue |
| --- | --- | --- |
| Stay open, over SSE or a WebSocket | yes, and it recommends SSE | on Cloudflare its WebSocket part needs a home, see below |
| Come back after a lost connection | yes, by itself | begins with a new run |
| Go on where it was | only with `tracked(id, data)`, and then the program has to fetch what was missed | not needed |
| Try again, or end for good | yes: it connects again after an error of the server, and ends with any other, such as `NotFound` | says which is which |
| Notice a dead line | yes, but both the signs of life and the time to wait for them are off at first | turns them on |
| Check each message | with a small helper for Zod | gives it the types from `pick` |
| Know when to run again | no | all of it |

**With TanStack Query:** it has no part for streams that stay open. tRPC brings one of its own [for React](https://trpc.io/docs/client/tanstack-react-query/usage), and its docs name none for Vue. TanStack's own [`experimental_streamedQuery`](https://tanstack.com/query/latest/docs/reference/streamedQuery) collects what arrives, and its page says nothing about a lost connection.

So the glue on the screen's side is small and ours: it puts the answer into the store of TanStack Query, under a key of its own. A screen then shows a stream as it shows a list.

### What it costs on Cloudflare

A Worker may stay open as long as the screen is there, and [waiting costs nothing](https://developers.cloudflare.com/workers/platform/pricing/). Something has to tell it that there is news, though. There are two ways:

- **It looks.** The Worker asks D1 once a second whether there is a later note. That takes no further service, and nothing can get lost. News takes up to a second.

- **It is told.** A Durable Object for each chat holds the lines, and each write knocks there. News is there at once. A knock can get lost, so the object also looks once a minute.

#### An example

An example: one chat with 100 people, open 8 hours a day, for 30 days, with a message every ten seconds. The plan for $5 a month is there already. The prices are Cloudflare's, and the numbers marked with * are my guesses, not measured:

| | SSE, and it looks | WebSocket, and it is told |
| --- | --- | --- |
| Looking for news | 86.4 million times, once a second for each person | 86,400 knocks, and 14,400 looks by the object |
| Running the procedure for each person, after each message | 8.6 million times | 8.6 million times |
| And once a minute | 1.4 million times | 1.4 million times |
| Rows read in D1, 5* for a look and 150* for a run | 1.9 billion. 25 billion are included | 1.5 billion |
| Computing | 107 million ms, with 1 ms* for a look and 2 ms* for a run. 30 million are included | 300 ms* for each knock and 500 ms* each minute, about 4,100 GB-s. 400,000 are included |
| Above the $5 | **about $1.53** | **nothing** |

#### What else counts

- **Looking has a ceiling, and it isn't the price.** One D1 database does [about 1,000 queries a second](https://developers.cloudflare.com/d1/platform/limits/) if each takes 1 ms. So it is good for a few hundred people at once, over all chats together, and not for thousands.

- **A Worker may ask D1 10,000 times in one request.** With one look a second that is used up after less than three hours. So the glue ends each stream after an hour, and the screen begins a new one.

- **A Durable Object is cheap only while it can sleep.** It can with [Cloudflare's own way for WebSockets](https://developers.cloudflare.com/durable-objects/best-practices/websockets/), and then [its time isn't charged](https://developers.cloudflare.com/durable-objects/platform/pricing/). If it can't, this chat takes 108,000 GB-s a month. Three such chats are still included, and each further one costs about $1.35.

- **tRPC's WebSocket part isn't made for that.** No ready one for Durable Objects was found. In [a discussion there](https://github.com/trpc/trpc/discussions/4400) somebody built one and expects it to break when the object sleeps, since it keeps its open streams in memory. So the glue has to write down which streams are open, and find them again.

Suggested: begin with SSE that looks. When a few hundred people are online at once, the same object can knock for SSE too. Neither changes a program.

## Files

Files don't live in the database, so they are no part of "all or none". `copyFiles` makes its copies before the write, each time in a new place that nothing else ever uses. If the write fails or starts again, they are left over, and nobody can reach them because no row names them.

A file belongs to exactly one row, and a fresh copy to its request until it is saved. It can't be put into a second row except as a copy. Only who may read the field can copy it or get an address for it.

That is asked at the moment the copy or address is made, and again with the write if there is one. A field whose type has a file in it can't be named in `with`, not even to set it to nothing. That goes for `file`, a list of files and an `optional` one. New files mean a new row. All files of one `copyFiles` go into one field of one row. Using them twice doesn't compile.

Two things delete files. When rows are removed, their files are put on a list in the same write, before the rows go, and deleted a day later. That includes the files of all parts.

And a copy that no row names a day after it was made is deleted. It is named within its request's time limit or never, and that is far less than a day, so one that is about to be used can't be taken away. An address lasts less than a day, so it works until it runs out.

## What each database has to do

| | D1 | Postgres | KV |
| --- | --- | --- | --- |
| Tables | yes | yes | no, only `cache` |
| The number of a note | goes up, and is given inside the batch. D1 writes one batch after the other | has to follow the order in which transactions end, which takes a lock | |
| Writes in one `together` | one batch | one transaction, isolation level Serializable | |
| Two at once | the first statement of the batch checks everything read and every right | the same statement, first in the transaction | |
| Too large | doesn't compile when the longest list allowed would go over D1's limits, with all checks counted in | the same with its own limits | |

### One batch

Every write is one batch, also a single `save`: the check, the write, the request number and the notes. The first statement looks whether [this version may answer now](migrations.md#while-a-release-runs). It runs each `read` of the procedure once more, with its rights and the rows opened in it, inside the database. It stores the request number with a fingerprint of the request as it arrived, never over one that is there, and only if the number may be used, the limit in `atMost` isn't reached, and each finds what it found before, or nothing where it found nothing, and if each right for the write holds. If not, it puts nothing into a column that has to hold something. That is an error, and it undoes the whole batch.

All of it is plain SQL, so the Worker doesn't have to think in between.

### What is compared

What a `read` gave is compared value by value, and a right is asked again:

- **Compared:** the id of each row that a `read` found or opened, each field its `pick` or `where` names, and for a worked out field the stored fields it came from. `Nothing` is a value there like any other.

- **Asked again:** each right the reads and the write needed, by the same rules as the first time. It has to hold, and may hold for another reason. An editor whose membership was replaced by a new one is still an editor. A row that only gives a right is compared only if the procedure reads it as well.

- **Neither:** a `list`, a `count`, a `query` and a `call`, as said [above](#what-a-program-means). 
No row has a hidden version number. A row that was replaced by another with the same id could have the same number, and then a number would hide the change. A field that the procedure didn't read may change meanwhile, since nothing it decided rests on that field.

Which rows were really added is written down in the batch as well. That is only about rows made by `new`, and each of them has a fresh id. So behind each `save` or `saveOnce` of such a row stands a statement that looks whether there is a row with this id now, and if so, puts table and id beside the request number. If `saveOnce` found another row there, the new id isn't, and nothing is put down.

### Removing

A `remove` is several statements, and none of it is left to the database. The tables say what is part of what, and no table can be part of itself, not even by a detour. So the compiler knows each path. For every path it lists the files, sets the `optional` fields that point there to nothing, and then deletes, the deepest parts first. The last statement looks whether each row the plan saved is still as it was saved, and breaks the batch if not. Each statement finds its rows by the same path, in the same batch, so nothing can come in between.

What points to what is checked at the end of the batch and not after each statement, which D1 calls `defer_foreign_keys` and Postgres `deferred`. So two rows that go together can point to each other. If a row that stays still points to one that went, all of it is undone.

### After an error

After an error the plug looks for the request number. If it is there with the same caller, procedure and input, the write has happened and the answer is `AlreadyDone`. With others it is refused. If it isn't there and is older than a day, the answer is "not known". If the database says it isn't and that the batch was undone, the procedure starts again. If the database doesn't answer, the answer is "not known".

This was tried on December 31 in SQLite 3.46, which D1 is built on: with a changed row and with a missing right nothing was written, and the same number didn't write twice. The same day it was tried with the D1 that runs on this computer, see [trial.md](trial.md), and not yet at Cloudflare.

How many rows a statement hits isn't known beforehand. Their number can take a write over the database's time limit, and then the rule for errors above holds.

## Which tool does the work

There is no configuration file. The tools are named in the language:

```lang
use drizzle for read, list, count, save, saveOnce, remove
use d1 for together
use kv for cache
use r2 for address, copyFiles
use login for knownUser, sameSite, tokenLimit, currentTerms, fullAccount, noToken
```

To swap Drizzle, the first line changes. The tools for reading, writing and `together` have to work on the same database, or it doesn't compile. Every check in a `caller` needs a tool too. A tool names the contracts it keeps, and what a program needs beyond them doesn't compile.

A function without a body is written by hand: `function firstWord(name: User.name) gives text(0 to 200)`. So is every query. If it gives something that doesn't fit what it says, the procedure fails, and that is always before the write.

A function by hand gets values and gives a value. It has to give the same for the same, always end well within the time limit, and neither read, write nor send. Nothing proves that, so a person reads each one and tests hold it.

## What is proven once, for every program

1. It ends, and each way through it gives an answer, as long as each plug keeps its time limit and each function by hand ends within it.
2. Each caller check a rule needs has been answered before the body starts.
3. What a `read`, `list`, `count` or nested field shows, the caller may read. What a write adds, edits, removes or attaches, the caller had the right for before it. Outside of this are queries, the lookups inside a right, and the rows a `partOf` or `optional` changes. How long an answer takes is outside of it too, since a table with many rows takes longer to go through, whoever may read them.
4. Of the rows, only the fields a `return` names leave in an answer. The language adds a few things itself: which kind of answer it is, `rows` and `next` for a list, and for each row which rights the caller has on it. In a message, only those behind `about`. The texts of `Refused` and `fails` are fixed in the program or the language. `AlreadyDone` holds ids of rows the caller may read.
5. The database writes of one request number all happen, or none, and never twice within its day. This doesn't cover files.

### Requests, secrets and notes

6. When a request is stored, it and those that the database knows from the stretch of time before it are no more than `atMost` says, for the same person and the same procedure, by the database's clock. After [going back](migrations.md#going-back) it no longer knows those written since.

7. A private value is never put into a log or a message, and a secret into nothing that leaves. What a table works out from them is outside of this, and so is what someone could guess from which way the program went.

8. Each write leaves its note for the screens, for each table it changed.

9. A procedure without a `who` line touches a table, so there are rules it follows.

These are properties of the language. Once they are proven for the language, no program needs a proof for them. What runs is one [engine](structure.md#the-engine) that takes each program as data, and it is proven once as well, to do what the language says.

## What is proven for each procedure

What stands under `only`, and all of it means at most: `adds Bookmark` allows one or none, `adds Share limit 50` up to 50, `edits Note where { id }` allows this one and no other. A `where` in this line reads nothing and asks for no right. It is only a description that the proof holds the writes against, and it can use the parameters, `me` and the values of an enum. It speaks about the rows as they were before, and for `adds` about the new ones. A row that isn't named stays as it is, apart from what `partOf` and `optional` do. The language's own records aren't meant: request numbers, notes for the screens and messages on their way.

A solver tries first. Where it gives up, the program itself helps, in this language: a test about every case says what holds on the way there, one `expect` after the other. The compiler proves each of them, and may then use it for the next, and for what it couldn't prove. Nobody writes Lean for a program, and a message of the compiler is about a line of the program.

If it still doesn't work, the program doesn't compile. How often a solver gets there hasn't been tried.

An `only` line can't speak about speed, about messages arriving, or about whether it is what was wanted.

## What is trusted

- **The contracts**, which a person reads.

- **The plugs**, which are tested against their contracts and not proven: Drizzle, D1, KV, R2, tRPC and our own glue between them.

- **Each query and each function by hand.** They say what they give, and a query which tables it looks at. That none of them writes is trusted too. A query isn't asked for rights, so a person reads each one.

- **The step from the text to the program's file.** That the compiler understood the text as it is meant isn't proven. Lean checks the file, and the engine runs that same file.

- **The checker** of the proofs, and the computer.

## What it can't do

- Notice that a rule on a table is wrong, or that an `only` line allows too much.
- Write in another Worker and here in one go.
- Fill a new table from old rows in one release. [migrations.md](migrations.md) says what it can do when the tables of a running app change.
- Searches over many tables. Those are queries.
