# Dictionary

A name is one word. What belongs together is written together, in camel case: `signedIn`, `createNote`. Tables and enums begin with a capital, as in `Note` and `TeamRole`, and so do `Nothing` and the answers, such as `Done` and `NotFound`. A name of our own can't be a word from this list. Only a field and a parameter can, such as `role` in TeamMember, because the place tells which one is meant. That doesn't go for the words that are a value themselves: `me`, `Nothing`, `true`, `false`, `now`, `newSecret`, `Done`, `NotFound`, `Refused`, `SignedOut` and `AlreadyDone` always mean what stands here.

A word gets in when three real procedures need it, except for the basics under Numbers, texts and lists. `copyFiles` and `every` are the exceptions: one procedure each needs them, and nothing else can do it.

## The language

### Tables, roles and callers

| Word | What it means |
| --- | --- |
| `table` | What is stored, with its fields. Every row also has an `id` and a `madeAt`, which nobody sets. |
| `can` | In a table: each right, and who has it. The only place for permissions. |
| `role` | A lookup. A row goes in, and the people with that role come out. |
| `from` | In a role: the table to look in. On top of a file: the file something is taken from. |
| `take` | In a role: the field that holds the people. On top of a file: the names that can be used here, in braces. |
| `caller` | A list of checks on who is asking. All have to hold. |
| `enum` | A list of the values something can have. |
| `use` | Names the tool that does the work of some words. |
| `where` | Which rows: a field and its value for each condition, in braces. All have to hold. Behind `read`, `list` and `count` the caller has to be allowed to read the fields it compares. In a role or behind `only` no right is asked for. |

### Procedures, functions and queries

| Word | What it means |
| --- | --- |
| `procedure` | What a caller can ask for. Each one is a route. |
| `function` | A calculation. It reads and writes nothing, and always ends. Without a body it is written by hand. |
| `query` | A search written by hand in a plug, used by its name. It can't write. |
| `who` | Which caller may run a procedure that touches no table. All others follow the tables. |
| `gives` | What comes back, with its types: from a function by hand or one that calls itself, with a type behind it. In a query one line for each thing, with its name and type. |
| `fails` | What the user reads when a plug fails. |
| `reads` | Which tables a query looks at. |
| `change` | How an old row becomes one of the new table, when a table is different from the last release. Gets the old row and gives the new one, or `Nothing` if the row goes. |
| `keeps` | In a `change`: which of several rows stays when they are the same now in a `unique`. Always `newest`. |

### What a procedure promises

| Word | What it means |
| --- | --- |
| `only` | What the procedure does to the database at most, one line for each promise. Has to be proven, or it doesn't compile. Without it, nothing is written. |
| `adds` | Behind only: at most this many new rows of a table. |
| `edits` | Behind only: at most these rows are changed. |
| `removes` | Behind only: at most these rows, and their parts. |
| `loses` | On top of a `change`: every old field that might not be kept whole, and `rows` if a row can go. |
| `atMost` | How often one person may do what this procedure writes: a number, `each`, and a stretch of time. Counted by the database with the write. |
| `minute` | The last 60 seconds, behind `atMost`. |
| `hour` | The last 60 minutes, behind `atMost`. |
| `day` | The last 24 hours, behind `atMost`. |

### Steps and values

| Word | What it means |
| --- | --- |
| `const` | Gives a value a name. It never changes. |
| `new` | Makes a row with its id, and doesn't store it yet. |
| `with` | A copy of a row with other values in some fields. |
| `pick` | These fields of a row, and no others. Behind `read` and `list` the ones to ask for, and there only a test can leave it out. In a `return` the ones that go out. For a list that is here already it can stand anywhere. |
| `if` | Does its block when the condition holds. The block ends in a return. Only a test about every case has an `if` without one. |
| `return` | Ends the procedure with an answer. |
| `for` | Does its block once for each item of a list, in order. Behind use: for which words. |
| `of` | Stands between the item and its list. |
| `every` | True when the condition holds for each item. For an empty list too. |
| `together` | The writes in the block all happen, or none. |
| `in` | One of a list. In a test also one of the people with a role: `asker.id in editor(article.team)`. |

## Symbols

No word of the language has a space in it. What compares or combines is a symbol, so that a condition can be read without colours.

| What it means | Symbol |
| --- | --- |
| Equal to, and not equal to | `==`, `!=` |
| Smaller and larger, or equal to | `<`, `<=`, `>`, `>=` |
| Both. The second is only looked at when the first is true | `&&` |
| One or both. The second is only looked at when the first is false | `\|\|` |
| The opposite of the parentheses, the check or the `every` behind it | `!` |

## Numbers, texts and lists

These are the basics of programming, and here for that reason. [functions.md](functions.md) says how they work.

| Word | What it means |
| --- | --- |
| `sum` | Works something out for each item of a list and adds it up. |
| `each` | Makes a list with one result for each item. Behind `atMost`: stands between the number and the time. |
| `first` | The first item of a list that isn't empty. |
| `rest` | All items but the first, of a list that isn't empty. |
| `length` | How many code points a text has, or how many items a list. |
| `start` | The first code points of a text, as many as asked for. |
| `asText` | A number written as text, in digits. |

## The layer

Each contract says what the proofs may rely on. Each plug is tested against it.

| Word | Contract |
| --- | --- |
| `read` | The fields named behind `pick` of one row, or in a test the whole row, by its id or by all fields of a `unique`. Gives `Nothing` where there is no such row or the caller may not read one of these fields or of those in the `where`. |
| `list` | The rows that fit and whose fields the caller may read. May miss a change of the last moment. Gives `rows` and `next`. In a test without `limit`: a plain list of all rows that fit. |
| `stream` | A `list` that stays open and up to date. Gives the latest rows, and gives them again each time something about them changes. Takes `steps`, to keep more of them up to date. Asked with `after`, it gives one older page and ends. Stands only behind `return` in a procedure that doesn't write, always with a `limit`. |
| `newest` | Ordered by madeAt, latest first, and with the same time by id, highest first. |
| `limit` | At most this many. Behind `stream` it is how many of the latest rows one step has. Behind `list` the answer says whether there are more, and from where to go on. Outside of tests a `list` without it doesn't compile. |
| `count` | How many rows a list would have, without its limit. May miss a change of the last moment. |

### Writing, and the rights to

| Word | Contract |
| --- | --- |
| `save` | Stores a row made by new or with. Of a changed row only the changed fields. |
| `saveOnce` | Stores a new row, but where one with the same unique fields is there, nothing happens. The rights are asked either way, and the new row has no name to be used by. Only for a table with exactly one `unique`. |
| `to` | Stands between the smallest and the largest. In a right: between a field and the one value it may be set to. |
| `remove` | Deletes a row and its parts. In can the right to do so. |
| `add` | The right to save a new row. In parentheses: only with these values. |
| `edit` | The right to change the fields behind it in parentheses, to any value or only to the one behind `to`. |
| `attach` | The right to make another row point to this one. |

### Everything else outside

| Word | Contract |
| --- | --- |
| `notify` | Sends these users a message about the fields named. Kept with the write and tried until it is out, so it may arrive twice. The plug may send less, never to anyone else. |
| `about` | Stands before the fields a message is made of. |
| `log` | Writes to our log. May get lost. |
| `call` | Asks another Worker's procedure, as the same caller. Only one that writes nothing and calls nobody. |
| `cache` | Keeps a value under a key for a while. It may be old and may be gone. Not in a procedure that writes. |
| `address` | An address for a stored file that works for a short time. Made before the write. |
| `copyFiles` | Copies files before the write and gives the copies. A copy that no row names a day after it was made is deleted. |
| `newSecret` | 32 random bytes as text. Stands only behind the secret of a new row. |
| `now` | When the request came in. |

`now` is the same everywhere in a request. `newSecret` and the id of a new row are drawn for each place in the program, and in a `for` for each item. If the procedure has to start again, the ids stay the same and the secrets are drawn anew.

A list of ids that comes in as a parameter is counted first and then holds each only once. Doubles are dropped.

## Types and answers

| Word | What it means |
| --- | --- |
| `text` | Text with a shortest and a longest length, counted in Unicode code points. Spaces at both ends are cut off as it comes in. |
| `number` | A whole number with a smallest and a largest. Both lie within 9007199254740991 above or below zero, since JavaScript holds each whole number exactly up to there. A sum that could get larger than its place doesn't compile. |
| `boolean` | True or false. |
| `time` | A moment, to the millisecond. |
| `file` | A stored file. It can't be changed, only removed with its row. |
| `optional` | The value, or nothing. If it points to a row that is removed, it becomes nothing. |
| `partOf` | Points to a row and is removed with it. |
| `unique` | No two rows have the same in these fields together. |
| `private` | It can't be logged or sent in a message, and only goes out where a return names it. Sticks to what is made from it. |
| `secret` | A text no other row has, and that is never given to anyone. Whoever sends it is a `holder` of the row and can read the row by it. Doesn't count as a `unique` for saveOnce. A table has one at most, and a row keeps its own. |

### What a text is

The spaces that are cut off at both ends are the 25 characters Unicode 17 calls White_Space, and no others. Nothing else is changed, so two texts are equal when each code point is.

Half a surrogate pair is no text, and neither is one with the character U+0000, which Postgres can't store.

### Values that are always there

| Word | What it means |
| --- | --- |
| `holder` | Whoever sent the secret of a row with this request, whether or not they have an account |
| `User` | The table of everyone with an account. |
| `me` | The caller, if they are signedIn. |
| `rows` | What a `list` or a `stream` found, as a list. |
| `next` | Where a `list` or a `stream` goes on, or Nothing at its end. |
| `after` | Goes on behind a `next`. Each procedure that gives a list or a stream takes it, without naming it. |
| `steps` | How many times its `limit` a stream gives, from 1 to 10. Each procedure with a stream takes it, without naming it. |
| `Nothing` | No value. It has to be ruled out before use, by a comparison that stands alone. |
| `true` | Yes. |
| `false` | No. |

### Answers

| Word | What it means |
| --- | --- |
| `Done` | It worked, and there is nothing to give back. |
| `NotFound` | It isn't there, or you may not see it. The caller can't tell which. |
| `Refused` | Not allowed, with the reason for the user. |
| `SignedOut` | You have to sign in first. |
| `AlreadyDone` | This request has been carried out before. Holds the table and id of each row it added, as far as you may read it. |

## Names from our apps

Each app writes these itself, with `caller`, `enum` and `use`. The examples use those of an app that saves web pages.

| Word | What it means |
| --- | --- |
| `anyone` | Nothing is checked. The only one that is always there. |
| `signedIn` | A known user, from our own site or within the token limit, with the current Terms accepted. |
| `session` | As signedIn, in a browser and not with a token. |
| `member` | As signedIn, and not an anonymous account. |
| `sessionMember` | Both. |
| `ArchiveStatus` | An enum: pending, ready, partial or failed. |
| `TeamRole` | An enum: reader or editor. |
