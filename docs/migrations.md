# Changing the tables of a running app

A design, with no code yet. An app is in use, its tables hold rows, and the next version wants other tables. This page says what happens to the old rows.

**The rule:** what is safe happens by itself. Where something could be lost or not fit, the program doesn't compile until it says what to do. All that could be lost stands in one line.

## How it is written

The compiler knows the tables of the last release and compares them with those in the program. Say `title` was `text(1 to 256)` and is `text(1 to 100)` now, `url` is called `link` now, and `subtitle` is gone. Then this stands in the same file as the table:

```lang
change Bookmark(old: Bookmark)
  loses: title, subtitle

  return old with { title: start(old.title, 100), link: old.url }
```

A `change` is like a function. It gets a row as it was and gives the row as it will be. `with` names what is different, and all else stays. Without it, or with one of these things missing, the program doesn't compile, and the message says which.

A row that can't be kept becomes `Nothing`:

```lang
change Bookmark(old: Bookmark)
  loses: title, subtitle, rows

  if (old.url == "") return Nothing
  return old with { title: start(old.title, 100), link: old.url }
```

### What can be lost

**`loses:` names every old field that might not be kept whole, and `rows` if a row can go.** The title stands there because `start` can cut it. A field is kept whole in two cases only: it stays as it is, or it goes over as it is, like `link: old.url`. Anything else that is done to it counts as a loss, also where it may be harmless.

What a change does to other tables stands there too, with the name of the table in front: `Share.rows` when the shares of a bookmark go with it, and `Bookmark.team` when that field becomes `Nothing` because its team goes.

If something is missing in this line, it doesn't compile. So a person who reads a change looks there first.

### New names

- **A field:** `link: old.url`, when `url` is no longer in the table and goes over whole to one field and no other. If it goes to two, both get the value, and neither is a new name.
- **A table:** `change Bookmark(old: Saved)`. The type behind `old` is always a table of the last release.
- **Each old table has one `change` at most,** and each new one too. Two that name the same one don't compile, also in different files.
- **A table or field that is gone without a word** doesn't compile. So a new name is never taken for a removal.

A table that goes for good is `change Share(old: Share)` with `loses: rows` and `return Nothing`.

### What it can work with

The old row, a field of a row it points to, such as `old.owner.name`, `now`, `if`, the symbols, and the functions for texts and numbers that SQL can do too. A function that calls itself can't be used, and neither can one written by hand.

**All of it is read as it was before the release,** in every table, whatever else changes. So it makes no difference which table comes first. `now` is one moment for the whole release.

**Nobody is asked for a right,** since no person makes this request. So a person has to read it, like an `only` line.

This takes three new words, `change`, `loses` and `keeps`, and no new construct. All are suggestions, but for the name `loses`, which is decided.

## What happens to old rows

| What is different | What happens by itself | What the program has to say |
| --- | --- | --- |
| A new table | it is there, and empty | |
| A new field with `optional` | it is `Nothing` in each old row | |
| A new field without `optional` | | a value for it |
| A new field that is worked out in the table | nothing, it isn't stored | |
| Wider limits, or `optional` added | all rows fit already | |
| Narrower limits, or `optional` taken away | | a value that fits, or `Nothing` for the row |

### Types, rules and names

| What is different | What happens by itself | What the program has to say |
| --- | --- | --- |
| Another type, or pointing to another table | | a value of that type |
| One more value in an `enum` | all rows fit already | |
| A value less in an `enum` | | a value in its place. Here the old one can still be named |
| A new `unique`, or one whose fields get other values | | `keeps: newest`, see below |
| A `unique` taken away | nothing | |
| A new rule under `always` | | a row that keeps it. The compiler proves that for every old row |
| A field that points to a row, now with `partOf` | nothing now. From then on the row goes with the other one | |
| `optional` turned into `partOf` | | what happens to rows where it is `Nothing` |
| Another name for a field or a table | | the old name, as above |
| A field or a table that is gone | | `loses:` |
| Other rights under `can` | nothing, they aren't stored | |

### Two rows that become the same

**Two rows that become the same.** With a new `unique(owner, link)` there may be two rows with the same owner and link. The same can happen to a `unique` that was there before, when titles are cut. A single row can't know that. So one more line says which one stays:

```lang
change Bookmark(old: Bookmark)
  loses: rows
  keeps: newest

  return old
```

The newest is the one that `newest` gives first in a list. If a table has several such `unique`, they are done from top to bottom, each with the rows that are left. If the compiler can prove that no two rows become the same, the line isn't needed.

### Rows that go

**A row that goes takes others along,** as with `remove`: its parts go, and an `optional` field that points to it becomes `Nothing`. If something else points to it, the release fails, and nothing happens. The rules for that are those of the new tables.

**It goes in this order:** each `change`, then `keeps`, then what goes along. At the end the database looks at all that is left once more: limits, `always`, `unique`, and that whatever points to a row finds one. If one row doesn't fit, all of it is undone.

**Files** that no row names any more, because the row or the field is gone, are deleted a day later, as [always](backend.md#files).

**Not possible at first:** filling a new table from old rows, such as when tags move from a text into a table of their own. Somebody could change the old text while it is being copied, so it needs more than two releases in a row. It isn't designed yet, and the old field has to stay until it is.

## Where it stands, and how long

The compiler writes a folder for each release that changes tables:

```
migrations/20270114093000_shorter_titles/
  migration.sql    what the database does, for a person to read
  snapshot.json    Drizzle's own note of the tables
  tables           the tables as they are after it, in roleplay
```

Three different things can be true of such a folder:

- **Written:** it stands in the project. Until it is released the compiler can write it anew.
- **Released:** it is part of a release. It never changes again. Now the `change` in the program does nothing any more, and the compiler asks to take it out.
- **Run:** one database has gone through it. Each database keeps its own list.

The compiler goes by the last released folder, and a database by its list. So a second app that is three releases behind goes through the three folders one after the other, and needs no `change` for that. A new database starts with the first.

## While a release runs

**A version never works with tables that aren't its own.** It was proven for its tables, and with others nothing holds. The database has one row that says how things stand:

| In it | What it says |
| --- | --- |
| **History** | which folders this database went through, as one fingerprint of all of them |
| **Serves** | which exact versions of the app may answer now. None means that the app is closed. There are two only while a release [without other tables](#a-release-without-other-tables) goes live |
| **Release** | the name of the release at work, if there is one. Each attempt gets a new name, never used before. With it: which exact version belongs to it and which one answered before, how far it is, the moment it counts as `now`, what it counted, and the place to go back to |

Beside it there is a second, tiny database with one row, which is never set back. It says which database the app uses, and is needed only for [going back](#when-nobody-knows-whether-it-went-back).

Each version knows its own number, which Cloudflare gives it, and the history it was made for. A release only ever puts a version under "serves" whose history is the one in the row, in the same statement that looks at it.

So a version that may answer also fits the tables. One that only happens to fit them, such as that of a release that was pushed aside, may not.

### What a write and a read do

- **A write** looks for its own version there in its first statement, which [holds what was read](backend.md#what-each-database-has-to-do) anyway. If it isn't there, this statement breaks the batch, and nothing is written.

- **A read** looks for it in the same batch. If it isn't there, the glue throws the rows away. If a table or field isn't there any more, the database gives an error. The glue then asks for "serves" alone, to tell this from a real mistake.

- **What works by itself,** such as sending messages that wait and deleting files, does each piece only after a write of this kind. So it stops as well.

**First the app is closed, and then the tables change.** Closing is one statement, and the database does one thing after the other. So every write is either done before that or never, and nobody writes while rows are counted and changed.

A message or the deletion of a file that was begun just before may still take effect later. Neither does harm: a message can arrive twice anyway, and a file is only deleted when no row has named it for a day.

### What people see

What people see:

- **A normal request** gets "a new version is coming, try again". The screen does that by itself for a minute. When it still doesn't work, it says so, and what somebody has typed stays.

- **A stream** ends, and the screen begins a new one.

- **When the app is open again,** the release has left a [note](backend.md#screens-hear-of-changes) for every table, so each open screen asks for everything once more.

- **A page from before** still has the old screens. If the input or the answer of a procedure is different now, the server says so before it does anything, and the screen asks to load the page again.

### A click whose answer got lost

**A click whose answer got lost** just before the release is tried again with the same number. The numbers stay, and so do the rows written down with them, with the new name of a table if it has one. If the procedure is as it was, it goes on [as always](backend.md#what-a-program-means), and gives `AlreadyDone`. If its input is different now, the server can't read the old one. So beside each number there is also a fingerprint of the request exactly as it arrived, and a screen that tries again sends exactly the same. The server then goes in this order:

1. If the number is too old, from the future or from before somebody went back, the answer is "not known, load the page again". The first two are refused [as always](backend.md#what-a-program-means).

2. If it is there with the same caller, procedure and fingerprint, it is "this was done, load the page again". If one of them is different, it is refused.

3. If it isn't there, and only this version may answer, it is "this wasn't done, load the page again". That is certain, since no other version can write any more. "Serves" and the number are read in one batch.

4. If it isn't there, and the version before may still answer too, nobody knows yet. The screen asks again until one of the others comes out.

Nothing is written in any of these cases.

### The price

**The price:** the app doesn't answer from closing until the new version is live. That is the counting, the change itself and going live. I'd expect well under a minute with small tables, and it hasn't been measured.

**Every release that changes tables has this gap,** also one that only adds an `optional` field. The old version wouldn't notice such a field and could go on answering. But then people write while the release runs, and going back, trying again and a lost click all need a second set of rules. That can come later, if the gap turns out to bother anyone.

For all other changes there is a way without a gap too, with several releases in a row in which both versions can live with the tables. It is a lot of work for each change and easy to get wrong. So I'd begin with the gap.

## How a release goes

This is a release that changes tables. One that doesn't [comes below](#a-release-without-other-tables).

1. **The compiler writes the folder.** It stands in the commit, and a person reads it.

2. **It is tried on made-up rows,** in the checks on GitHub. A database gets all folders up to the last release and rows at each limit: the shortest and the longest text, `Nothing`, doubles, and rows that point to each other. Then the new one runs. The runner does the same `change` in memory, and all tables together have to be the same: rows, fields, what points where, and how many went.

3. **The new version is uploaded,** without getting any request yet. If that doesn't work, nothing has happened.

4. **The release puts its name into the row,** with this exact version. That works only if no other release is there. From here on until step 11 there is always a name in the row, so no second one can begin.

5. **The real database is asked how many,** while the app still runs: how many rows would go, in which table, and how many values would be different. Only numbers come back, so no private row leaves the database.

6. **The app is closed:** no version may answer. The moment that counts as `now` is written down.

7. **It is asked again.** If more would be lost than in step 5, the app is opened again as it was, and the release stops.

### From the place to the new version

8. **The place in Time Travel is written down.** All that was written before is in it, since the app is closed. First the row gets the note "asks for the place", good for one minute by the database's clock.

   Then the release asks Cloudflare for the place, and writes it into the row in place of the note. That works only while the note is still good. If the minute is over, the release can't go on by itself, and a person has to push it aside.

9. **The file runs.** The glue writes its first line right before, since it has the name in it. The line looks in the same batch whether this release is still the one named, whether the place is written down, whether the history is the one the file was made for, and whether the app is closed.

   The last line writes the new history. The app stays closed.

10. **The new version goes live,** and then the app is opened for exactly this version.

11. **The release asks the app which version answers.** Only when it is the right one does it take its name out of the row.

### When a step breaks off

**Each step can be done again** if its answer got lost, since the row says what was done and with which numbers. Whether the file ran is seen in the history, and which version is live is asked at Cloudflare. A release that died goes on where it was. The one exception is step 8 after its minute.

**A person can push a dead release aside,** once they have seen how far it was. Then another name stands in the row, in one statement that looks for the old one. So the row is never free in between.

Each step that changes something looks for its own name, inside the same statement or batch. So if the old release wakes up, it can do nothing more in the database. Each of these statements also says until when it counts, one minute at most, by the database's clock. So none can turn up later.

If the file hasn't run yet, the app can be opened again for the version before. If it has, only going on or [going back](#going-back) is left.

### When two versions try to go live

Going live happens at Cloudflare, where the database can't guard it. A release that was pushed aside may have asked for it just before, and Cloudflare may do it late. Two things are needed then: the wrong version must do no harm, and the right one has to come back.

**No harm:** the wrong version isn't under "serves", so it answers nobody and writes nothing, whenever it arrives. That needs no check at the right moment.

**The right one comes back:**

- All releases run as jobs on GitHub in one group, so only one runs at a time. Whoever pushes one aside first ends its job, and waits until it has ended.

- Before a release asks Cloudflare to go live, it writes that into the row, and afterwards that it got an answer. If the first is there without the second, whoever comes next waits until Cloudflare lists that version as live, or ten minutes. Only then does it let its own go live.

- If the wrong one still comes later, the app stands still. It says "a new version is coming, try again" to everybody, as when it is closed. A version that sees another one under "serves" and no release at work writes an alarm. The next command, `release again`, lets the version under "serves" go live once more and changes nothing in the database.

So a late one can cost time, but no row. Nothing found at Cloudflare rules it out altogether, and how late one can come has to be tried.

### A release without other tables

Most releases change no table. They have no gap, no file and no place in Time Travel, but they use the same row:

1. The new version is uploaded, and the release puts its name into the row. That works only if no other one is there.
2. The new version comes under "serves", beside the one that is there, each with what its procedures say behind `atMost`. Both fit the tables, so each row that either writes is right. And each write has to keep to the [`atMost` of both](backend.md#how-often).
3. The new version goes live.
4. The release asks which one answers. If it is the new one, the old one is taken out of "serves", and then the name out of the row.

**If a procedure has another input or answer now,** the two versions don't understand each other's requests. Each of them says "load the page again" to a request made for the other one, and writes nothing.

And neither ever says "this wasn't done" while both are under "serves", since the other one could be doing it just then. It says that nobody knows yet, as [above](#while-a-release-runs), and the screen asks again. After step 4 the old one can't write any more, and then the answer is certain.

#### When it doesn't go live

**If the new one doesn't go live,** the old one goes on answering, and nobody notices anything. The release lets the old one go live again, and when it sees that one answer, takes the new one out of "serves" and its name out of the row.

As long as it isn't known which one is live, both stay, and so does the name. There is nothing to restore in the database, and people may have written meanwhile, so it is never set back for this.

**Going back** from such a release is another one of the same kind, with the old version. It works as long as the history is still the same.

Changing a password or key makes a new version at Cloudflare too. So that goes through a release as well, or the app would stand still.

### Other databases

**A database that is behind** goes through the missing folders one after the other, closed all the time, and is opened after the last one. A new one does the same from the first folder on.

Each file looks for the history before it, so none can be left out or come twice. For that the glue runs one file at a time.

**A real copy** is possible as well, as a second database in the same account that is deleted afterwards. It has two drawbacks. All private rows are there twice for that time. And [an export stops all other requests](https://developers.cloudflare.com/d1/best-practices/import-export-data/) while it runs, so the app stands still. I'd do that only for a change that worries somebody.

**Suggested, open:** a release that loses something waits after step 5 until a person has seen the numbers. All others go on by themselves.

## If it breaks off

- **The file has a mistake:** Cloudflare says it [takes back the file that failed](https://developers.cloudflare.com/workers/wrangler/commands/d1/), and the ones before stay. There is one file for each release, so it is all or nothing. The history is the old one, and the release opens the app again as it was.

- **The connection breaks while the file runs:** nobody knows at first whether it went through. The release looks at the history. If it is the old one, it runs the file again, and if it is the new one, it goes on.

- **The release dies while it asks for the place:** the app is closed, and its name stays in the row. After the minute a person pushes it aside, and the app is opened again for the version before. Nothing has changed.

- **The new version doesn't go live:** the app stays closed, and step 10 is done again with exactly the same version. If that doesn't work at all, one [goes back](#going-back). Nobody has written anything by then.

- **Two people at once:** only one gets their name into the row. The other one stops.

- **Too large:** a query in D1 may take [30 seconds](https://developers.cloudflare.com/d1/platform/limits/). A change of a very large table can take longer. Then it fails and is taken back. Such a table needs a way in several steps, which isn't designed yet.

## Going back

**Without losing what people wrote:** by a further release. If titles have to be long again, the limit is widened again. But what a change has cut off or removed doesn't come back that way.

**To the moment before a release that changed tables,** and only if the app is closed for it within 23 hours after that moment. D1 keeps every minute of the [last 30 days](https://developers.cloudflare.com/d1/reference/time-travel/), 7 on the free plan, and that costs nothing extra.

But a file is deleted a day after its row went, and then a row could come back without its file.

The 23 hours keep that from happening. A file that a row named at that moment lost its row later than that, or still has it. So its deletion can't begin before a day has passed since then. Each deletion begins with a write that looks at the database's clock, and that write fails when the app is closed.

So if the app is closed in time, none of these deletions has begun, and none begins until it is open again. By then the row is back, and the file is named again. It makes no difference how long the going back takes, or how long a person thinks about it. The hour left over is for safety.

### Closing and counting

1. The app is closed, and the going back puts a name of its own into the row. If no release is at work any more, it takes the free row, as a release does.

   If the release is still there because its version doesn't go live, its job is ended first, and then the going back takes the row over from it. That statement looks for exactly this release, that its file ran, and that the app is closed. So the row is never free in between, and the app stays closed.

   Its name goes into the tiny database as well, before Cloudflare is asked for anything. Either way the same statement looks whether the moment from step 8 is less than 23 hours ago, by the database's clock.

   If not, nothing is closed, and there is no going back. Otherwise it waits two minutes, until no statement of an earlier release counts any more.

2. The glue counts what was written since the release, and a person says yes to losing it. If the new version never went live, that is nothing. If they say no, the app is opened again as it was.

### Asking, and opening again

3. The row gets the note "asked to go back", and Cloudflare is asked once, [see below](#when-nobody-knows-whether-it-went-back). The database goes back to the place from step 8. There the app is closed as well, so no version answers. The row there says that the old release asks for the place, and its minute is long over.

   So that release can't go on, even if it still runs somewhere: every step of it needs a good note or a place, and there is neither. A new release can't begin either, since a name is there.

   Only the going back can, with a statement that looks for just this: that name, that note, and that its minute is over. It puts a new name in.

   A release that died while it asked for the place looks just the same in the row. So whoever pushes one aside in this state always does steps 4 and 5 as well, under the number of the going back that died, or a new one if there was none.

   Then it makes no difference if the going back itself died right here.
4. All request numbers drawn before this moment are refused from now on, as if they were too old. The database has forgotten which of them were used. It has forgotten too [how often](backend.md#how-often) somebody did something since, so those counts begin where they were.

   So a click from before isn't done a second time, and its screen loads what is there.

5. The notes begin a new count, so each open screen and stream begins anew. The version that answered before goes live, as the row says, and the app is opened for exactly this one.

### When nobody knows whether it went back

The connection can break before Cloudflare answers. Asking a second time would be dangerous: the first request may still be done, then the app is opened, and then the second one is done and wipes out what people have written since. So **Cloudflare is asked once and never again by itself,** also not by a library that repeats what failed.

The row shows what happened. As long as it says "asked to go back", the database hasn't gone back. When it did, the old release and its note stand there. So whoever comes next, also after a crash, looks there:

- **It went back:** it is [decided for this database](#one-decision), and then steps 3 to 5 go on. Only one request was ever made, and it is done, so none can come later.

- **Cloudflare clearly refused:** the request is over. A person can have it asked again. Or it is decided for this database too, and then the app is opened as it was.

- **Neither:** the request may still be on its way, or it was never made, because the job died right after it wrote the note. The row can't tell these two apart.

  So the app stays closed, and the row is looked at for ten minutes. If Cloudflare shows what became of the request, one of the two cases above holds.

#### Moving to another database

If it still isn't known then, **the app moves to another database.** A person starts that:

1. The database is copied as it is into a new one in the same account. The app is closed, so nothing changes meanwhile.

2. The copy is checked: as many rows in each table, the same rows, and each `unique` and `always`. Its row has to say "asked to go back", and so does that of the old database, which is looked at once more.

3. It is [decided for the copy](#one-decision).

4. The notes for the screens begin a new count. A version goes live that has the new database behind it and was made for the history in the copy, and the copy is opened for exactly this one.

   That is the version before if the file hadn't run, and the new one if it had, uploaded once more with the other database.

5. The old database is never opened again. If the request is done late after all, it reaches only the old one, and there the app is closed too. It is deleted when a person says so, and not before 30 days.

#### One decision

The old database can't say which of the two counts, since it may go back at any time. So that stands in the tiny one, which nobody ever asks Cloudflare to set back.

Its row holds the database the app uses, the name of the going back at work, if there is one, and whether that one has decided yet. Each going back also gets a number there, one higher than the last. Whoever goes on for a job that died keeps the number.

**Neither database is opened before it is decided for it there.** Deciding is one statement. It looks whether the name there is its own and nothing is decided yet, puts the database in, and writes "decided". The name stays. So of two decisions only the first one counts, also when both are on their way at once:

- If it was for the old database, the copy can't be taken any more and is deleted.
- If it was for the copy, nobody can open the old one any more. A statement that opens it is only sent after a decision for it, so none can be on its way.

##### Another job goes on

Whoever goes on for a job that died first puts a new name into this row, in place of the old one, and then into that of the database. From then on the old job can't decide anything. Its statements count for one minute at most here too.

**Every command looks here first,** a release and `release again` too. If a name is there, only a going back may go on, also when it has decided already. If there is none, the command uses the database that stands there, and no other. If the row can't be read, the command stops.

**The name goes out last,** when the database has all it needs and is open. If it went back, that is after steps 4 and 5: the old request numbers are refused, the notes begin a new count, and the right version answers. If the app moved, it is after the notes and the right version.

##### What the next job finds

When a job dies in between, the next one takes over and sees what was decided. How far it is stands in the row of the chosen database, which can't go back any more:

- **From which moment old request numbers are refused, and the new count of the notes,** are written once for each going back, in one statement and with its number. If they are there with the same number, they stay as they are.

  If they are there with an older one, they come from an earlier going back, since the database has kept them like everything else. Then new ones take their place.

- **If the app isn't open yet,** the next job goes on with those two values.

- **If it is open already,** people may have written since. Then the job only looks whether the right version answers, and takes the name out. So a click that was done after opening keeps its number, and somebody whose answer got lost still learns that it was done.

Until they are there with the number of this going back, the database isn't opened, since a click from before could be done a second time.

##### When the new version can't go live

**If the new version can't go live with the copy either,** as when it was the reason for going back, the app stays closed. The version before doesn't fit these tables. The name stays in both rows, so no other release can begin.

The going back does the release itself, under its own name: either a mended version for the same tables, or a further change of the tables with its version, through the steps [above](#how-a-release-goes) from the upload on, but for taking the row and closing.

If its job dies, the next one takes the name over as always. Only when a version answers does the name go out.

Then the app is where it was before somebody wanted to go back, and nothing is lost. But it can't go back to that moment any more, since a new database has no past. So whoever still wants something from then copies it by hand out of the old one.

**What has left the app can't be brought back.** A message that was sent stays sent. One that was waiting at that moment can be sent a second time, and [that can happen anyway](backend.md#the-shape-of-a-procedure). A file that was put there since then is deleted later, as one that no row names.

So this is for the first minutes after a release. [Going back to an old Worker](https://developers.cloudflare.com/workers/configuration/versions-and-deployments/) alone doesn't touch the database, and that version would get no answers.

## How the tables are changed

**A table is never built anew.** That is the usual way in SQLite, since it can't change a column in place: [copy all rows into a new table, and drop the old one](https://www.sqlite.org/lang_altertable.html). With a table that others point to it fails. And with `ON DELETE CASCADE`, which makes the database remove parts by itself, it works and silently loses all of them.

So the tables in the database are made like this:

- **The database never removes or clears anything by itself.** What goes along with a row is written out in each batch, as [backend.md](backend.md#what-each-database-has-to-do) says.

- **Columns may be empty and have no limits of their own.** The limits are held by the program, which is proven, and looked at once more at the end of each release. So other limits change no column.

- **Each `unique` is an index of its own, and each `always` a trigger,** a small rule beside the table. Both can be taken off and put back without touching the table. They hold for every write in between, also for one by hand.

  A trigger lets a row through only if its rule comes out as true. SQL also knows "unknown", when a value is missing, and that is refused as well.

### In this order

Then all that is left can be done column by column, in this order and in one file:

1. Look whether this release is at work, the place is written down, the app is closed and the history is right.

2. Take off each `unique` and each `always` of the tables that change. With them on, a column they look at can't be taken away, and two rows can't swap their values.

3. Work out all new values from the old rows, and put them beside.

4. Add columns, fill them, take the old ones away and give the new ones their names. Remove the rows that go, with what goes along.

5. Put each `unique` and each `always` of the new tables on.

6. Look at every row that is left. If one doesn't fit, all of it is undone.

7. Leave the notes and write the new history.

### What was tried

`checks/tests/columns.ts` tries 49 cases of this in SQLite 3.53, which Node brings along:

- what fails with the rules on, what works with them off, and that they hold again afterwards
- that nothing is different after a break in the last line
- that a file stops when its release was pushed aside
- that a whole file run twice changes nothing the second time

It also tries the row:

- two releases that want it at once, and one that dies while it asks for the place
- one that wakes up after going back, and a going back that comes too late
- one that takes the row over from a release whose version doesn't go live

And what else can meet there:

- two decisions about a copy at once, and one by a job that was pushed aside
- a version that isn't under "serves" and writes or opens itself

Each case says which rows have to be there afterwards. What Cloudflare does isn't part of it: which version gets the requests, `release again`, and Time Travel.

## What exists already, and what is left

Looked up on December 31, 2026. Of all this only the SQL in `checks/tests/columns.ts` was run, on this computer. Drizzle Kit, `wrangler` and the D1 at Cloudflare weren't tried.

| Job | Who does it |
| --- | --- |
| Compare the tables and write the SQL for them | [Drizzle Kit](https://orm.drizzle.team/docs/drizzle-kit-generate), with `generate`. Our glue gives it the tables in Drizzle's own form |
| Tell a new name from a removal | Drizzle Kit asks a person. [Version 1](https://orm.drizzle.team/docs/sqlite/v0-v1-changes) can take the answers from a file, with `--hints-file`. The compiler knows them from the `change` and writes that file |
| Change old rows so that they fit | our glue, as SQL in the same file. Drizzle Kit leaves that to [SQL by hand](https://orm.drizzle.team/docs/kit-custom-migrations) |
| See that the file drops nothing else | our glue. The compiler writes down where each old column goes: it stays, it is copied into a new one, or it is lost. A column may be dropped if its new one was filled before, in the same file, just as the plan says, or if `loses:` names it. Any other drop, and a table built anew, stops the release |
| Run the files in order, and keep the list | [`wrangler d1 migrations apply`](https://developers.cloudflare.com/d1/reference/migrations/). It can read Drizzle's folders, with `migrations_pattern` |
| Take back a file that failed | `wrangler` and D1, says Cloudflare |
| Go back to an earlier moment | D1, with Time Travel |
| Each `always` as a trigger | our glue. Drizzle Kit doesn't know them |
| The row that says how things stand, closing and opening, the counting, the order of the steps, and the tiny database | our glue |

### What has to be tried first

These have to be tried first, on the D1 at Cloudflare and with fixed versions of the tools. If one comes out differently, this page changes before anything is built on it:

- **Drizzle Kit 1 isn't finished.** Its docs still call it a release candidate. In the version before it, [people report](https://github.com/drizzle-team/drizzle-orm/issues/5307) that it can't be told a new name without a person at the keyboard.

- **That Drizzle Kit writes columns one by one** for tables kept this way, and never builds one anew.

- **What happens to a file that doesn't go through,** in three cases: it fails in its last line, the connection breaks before it is done, and the answer gets lost after it is done. Each time the tables, the rows, the history and `wrangler`'s own list have to fit together, and doing it again has to be right.

- **That `wrangler` runs exactly the one folder it is told to,** with the first line our glue adds, and takes triggers, which have a `;` inside. And what it does when it is started twice at once.

- **That one can ask Cloudflare which version is live,** what it says while a new one spreads, how late one can still go live after the connection broke, and that a version can read its own number.

### Going live late, and going back once

- **That a wrong version which goes live late does no harm.** On a real Worker: the right one is checked, then the wrong one goes live. It has to answer nobody, write nothing and raise the alarm, and `release again` has to bring the right one back.

- **That going back is done once.** The job is ended in two places: after the note is written and before Cloudflare is asked, and right after it was asked. What the row says then, how late it can still happen, what Cloudflare shows of it, and that our glue asks no second time.

  Then the app moves to a copy in both cases, and every row, `unique` and `always` has to be there. In the second case the old database goes back only after the move, and nobody may notice. All that once with a file that ran and once with one that didn't, and the job is ended before and after each step of the move.

  Whoever goes on then has to open the right database, and only that one.

- **That a function means the same in SQL.** `start` counts code points here. The tests in step 2 are there for that, with texts that hold emoji and other rare signs.

With another database tool, the language on this page stays as it is and the glue is a different one.

## What could be proven

For each `change`, by the compiler, or it doesn't compile:

- Each new row fits its table: limits, `always`, and no field without a value.
- All that can be lost stands behind `loses:`, in other tables too.
- If no `rows` stand there, there are as many rows as before, with the same ids.

For the language, once:

- What points to a row still points to one afterwards.

- A version writes nothing and gives nothing out unless the database names it under "serves". And only versions that fit the tables stand there.

- If a release stops at any step, the database has the old tables with all rows, or the new ones with all rows that were to stay. No version works with tables it wasn't made for.

- Only the release that is named in the row changes anything in the database, and only one is.

**Not proven:** that the SQL does what the `change` says, and that the glue goes through the steps as written. That is tested. And no proof can say whether it was right to cut a title at 100. That is why a person reads it.
