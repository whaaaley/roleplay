# Screens

## Is it worth having a language for them?

That is still open. The numbers say no, at least for now. The 49 pages of two real apps were counted. 17 of them are about signing in and belong to the login library. Of the other 32:

- none fits the sketch below as it is,
- 21 need a part by hand or a word it doesn't have,
- 11 would be mostly by hand.

A language pays off when most pages can be written in it alone. Here that is none of 32. So screens would stay in Vue, and the compiler of the back-end language makes what they need.

## What Vue gets

| What Vue gets | From where | What it saves |
| --- | --- | --- |
| A function for each procedure, with types for its input and each answer it can give | the procedure | looking up what can come back |
| The limits of each input | the parameters of the procedure, which take them from the table | writing them a second time for a form |
| Which rights this person has on each row that was read | `can` on the table | most buttons that are refused when pressed |
| Loading again when something has changed | the notes of each write | thinking of it for each screen |

### Answers and limits

**Answers.** A call gives one value of a type that lists each answer the declarations allow. That includes `Refused` and `SignedOut` where they can come, `AlreadyDone` and "not known" for a write, and "failed" when the server can't be reached. Some may never come in practice: if a function by hand could give a value that leads to `Refused`, then `Refused` is in the list, even if it never gives that value. Each reply is checked against the type before anyone sees it. One that doesn't fit counts as failed, or as not known if it was for a write.

A function `match` comes with it and takes one function for each of them. Leave one out, and TypeScript complains. Who looks at the value without `match` can still forget one.

**Limits.** They are about the form of the input: its type, how long a text is, how large a number, how many in a list. The same steps run as in the back end and in the same order: count the list, drop doubles, cut off spaces, measure.

What counts as a space is one fixed list in the dictionary, and not what JavaScript's `trim` thinks. Whether the input is allowed is another question. `sendShare` can get a list of the right length and still refuse, because one of them is no friend. Only the back end knows that.

### Rights, loading and acting

**Rights.** They come with the row, as it was when it was read, and are only for what to show. A right can be gone when the button is pressed, and some depend on more than this row: whether I may share with a team also depends on that team. The back end asks the table each time.

**Loading and acting are two functions.** `load` takes only procedures without an `only` line. It asks at once, and asks again when something changed. `act` takes all others. It asks once each time our code calls it, and never by itself.

What stays on the screen comes from `load`. A shared archive is read with `load readSharedArchive`, and once it is there, the page calls `act markShareRead`. What `act` gives back is for the moment, such as going to the new bookmark. If a page shows it anyway, it isn't asked for again, since that would do the thing twice. It goes away one time limit after the first notice since it was asked for.

If the answer comes later than that, our code gets it without its content, marked as too old to show. That goes for everything read from the database, also the ids of rows that `AlreadyDone` holds. What kind of answer it is never gets lost: it worked, was `AlreadyDone`, was `Refused` with its fixed text, failed, or is "not known" and still comes with its `again`. The type has both forms, with and without content, for each answer that can carry some.

### Trying again

**Trying again.** Each `act` draws a new request number. If the connection is lost after the request was sent, the answer is "not known", and "failed" only if nothing was sent or the server says so. With "not known" comes a function `again`. It sends the same request, with the same number and input. It belongs to the login it was made with. After another login it sends nothing and says so, since the back end may never have seen the number and couldn't tell that it is somebody else's. So a button "Try again" calls `again`, and what was already written isn't written twice, nor its messages kept twice. After a day the back end refuses it. If the page was closed meanwhile, `again` is gone. Then `load` shows how the rows are now, and that is all one can know. Whether this very click went through can stay open: a share that was there before looks the same either way, and only a second message to the friend would tell.

### Loading again

**Loading again.** A notice doesn't say which table changed or why. The server picks whom to tell, by the tables each `load` reads and those its rights depend on. For what an `act` gave back, it goes by that procedure in the same way, and by the tables it adds rows to, with what their right to read depends on, since `AlreadyDone` holds ids of those. So a change of `TeamMember` reaches everyone who has `listBookmarks` open. The screen then asks all its open loads again. Coming back from being offline counts as a notice too.

The screen says what it is about to ask before it asks, for `load` and for `act`. The server first puts it on the list of those to be told, and only then runs the procedure. So a change that comes between reading and showing is told as well.

If the connection for notices breaks, the screen counts as offline, and says it all again when it is back. A notice that comes before its answer counts for that answer too.

### How long an answer holds

- **Each load has one deadline.** It is one time limit after the first notice that has no answer yet. Later notices don't move it, and it runs on when the screen goes offline.

- **An answer settles a notice** if it was asked for after that notice came, and if it either brings new content or is `NotFound`, `Refused` or `SignedOut`. With "failed", the notice stays open and the deadline runs on, while the screen asks again. If later ones are still open, the deadline is now that of the first of those.

- One request runs at a time. If a notice comes in while it runs, its answer is still shown, since it is newer than what is there, but only before the deadline and without moving it. Another request follows at once.

- When the deadline passes, the content goes away and the screen says that it couldn't load. An answer from before the notice that comes later is dropped. The notice may have been about a lost right, and nobody can tell.

  The price: with a bad connection, something can disappear that one was allowed to see. What somebody is typing stays.

- If the answer is `NotFound`, `Refused` or `SignedOut`, the content goes away at once.

### When the login or the input changes

- An answer for another login, or for input that has changed since, is dropped. When the input of a `load` changes, such as from one share to the next, what it showed goes away at once, so nobody sees one share and saves another. What it shows always comes with the input it was asked with.

  A login is the person and the way they came in, as a session and a token of the same person can have different rights. When any of that changes, everything shown goes away first, also what an `act` gave back.

- **Without an account there are no notices,** as [backend.md](backend.md) says. A page behind a public link is asked for once, and stays until it is closed or loaded anew. So whoever has it open when the link is turned off can go on reading. They could have kept a copy just as well.

- If the screen is offline and no notice is open, the content stays and is marked as old. What was seen once can't be taken back.

## What is proven once, for what Vue gets

1. Every reply that reaches our code is one the type lists.
2. Input has the right form in Vue exactly when it has it in the back end.
3. `load` never changes a row and never sends a message, neither the first time nor again. It may write to the log and use `cache`, and may do so each time.
4. `act` draws one request number for each call, and `again` never a new one.
5. For people with an account: after a notice, each open load is asked again. Content that was asked for before a notice is gone one time limit after it at the latest, also what an `act` gave back.
6. Nothing asked for with one login is shown or sent again with another.

This is about the code the compiler makes, and takes for granted that TypeScript, Vue and the clock do their part. What a screen draws isn't proven, nor when our code calls `act`, nor what our code copies out of an answer and keeps.

## The sketch

Kept for the day when more pages would fit. Nothing here is decided, and it isn't good enough to be built.

```lang
screen notes
  shows: listNotes
  empty: "No notes yet."
  row: title, body

  offers
    createNote form
    updateNote form filled
    deleteNote ask "Delete this note?"

procedure listNotes()
  fails: "Failed to list notes."

  return list Note newest limit 100 pick { id, title, body }

procedure createNote(title: Note.title, body: Note.body)
  fails: "Failed to create the note."
  only: adds Note

  const made = new Note { owner: me, title, body }
  save made
  return made pick { id, title, body }

procedure deleteNote(id: Note.id)
  fails: "Failed to delete the note."
  only: removes Note where { id }

  const found = read Note where { id } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done
```

### What is missing

A form needs no fields written down. `createNote` takes a title and a body, and the table says how long they may be.

What would have to be solved first:

- Sorting, searching, switches, loading a list page by page, and more than one list on a page.
- Fixed text and links to other pages, without any procedure.
- Which of two procedures a field on the page comes from, when a screen shows both.
- What each answer looks like. `empty` is only for a list without rows, and there are also `NotFound`, `Refused` and "not known".
- Where the values for a procedure come from: the row, the address of the page, or a form.
- What happens after an action, such as going to the bookmark that was just saved.
- `ask` would have to be required for everything that can delete, also by `partOf`.
- A part written by hand in Vue can do anything, so nothing would be proven about it.

| Word | What it would mean |
| --- | --- |
| `screen` | One page of the app. |
| `shows` | The procedures it reads, by name. |
| `empty` | What stands there when a list has nothing in it. |
| `row` | What one item of the list shows. |
| `form` | Asks for the inputs of a procedure. |
| `filled` | The form starts with what this item holds. |
| `offers` | What can be done on the screen. |
| `ask` | Asks "are you sure?" first, in these words. |
