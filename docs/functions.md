# Functions: numbers, texts and lists

A function works something out from what it is given. It reads no table, stores nothing and sends nothing. The same input always gives the same result, and it always ends, though a request can run out of time before.

```lang
function total(items: { price: number(0 to 1000000), amount: number(1 to 100) }[0 to 100])
  return sum (item of items, item.price * item.amount)

function greeting(name: User.name)
  return "Hello " + name + "!"

function initials(given: text(1 to 100), family: text(1 to 100))
  return start(given, 1) + start(family, 1)

function largest(numbers: number(0 to 100)[0 to 50]) gives number(0 to 100)
  if (numbers == []) return 0

  const other = largest(rest(numbers))
  if (first(numbers) > other) return first(numbers)
  return other
```

In a function one can use its parameters, `const`, `if`, `return`, fixed values, the values of an `enum`, other functions, and the words of this page. Not `now`, `me`, `newSecret`, nor anything of the layer. Who needs the time in it hands it over: `isOld(found.madeAt, now)`.

## Private values and secrets

`private` sticks to all that is made from a value, whatever makes it: `+`, `length`, `start`, `asText`, `sum`, a function, or a list in which one item has the mark. Only a comparison has none, such as `name == ""`: its yes or no could be guessed from the way an `if` went as well. A `private` yes or no that is handed on, also with `!`, `&&` or `||`, keeps it. `length(memo)` is as private as the memo. Only leaving a field out, with `pick`, leaves the mark of that field behind.

A secret is no text, so none of these takes one. It can get a name, stand in a set or a list, be compared with `==` and `!=`, and go into the `where` of a `read`. Whatever holds one never goes out.

## Lists with a mark of their own

A list can have a mark of its own, for which items are in it and how many. A `where` gives the list the marks of everything it compares: of each field, and of each value the field is compared with, also behind `in`. The marks the list had before stay. So `length(names where { name: person.name })` is as private as `person.name`, and `length(notes where { hidden: true })` is as private as `hidden`. `pick`, `limit`, `each`, `first`, `rest` and `+` keep that mark, whatever fields are left out. `every` and `sum` over such a list are private too. It goes for a `read`, a `list` and a `count` from the database as well, for the `limit` of a list, and for each item that a `for` takes from such a list.

A secret belongs to one row, so only the `where` of a `read` compares it. The one behind a `list`, a `count` or a list that is there already doesn't compile with a secret in it, except in a test.

## Going out

**Going out.** A private value goes out only where the `return` names it. A name in the braces of the `return` does that, as in `return { memo: found.memo }`, and so does a `pick` there. For a list it names which items are in it and how many, so `return { few }` may give out a list that was picked by a private field. What is private further in has to be named as well: with `const all = { few }`, `return all` doesn't compile, and `return all pick { few }` does. A set that is private as a whole, such as what a private field points to or what a function made of a private value, is named field by field: `return found pick { box { title } }`, and not `pick { box }`.

`gives` can't take a mark off. What could be guessed from which way an `if` went isn't covered, as everywhere in the language.

## Numbers

All numbers are whole, and money is counted in cents. `/` gives how often one number fits into another, without what is left over, and `%` gives what is left over: `7 / 2` is 3 and `7 % 2` is 1. Below zero both go toward zero, as in Go: `-7 / 2` is -3 and `-7 % 2` is -1.

What binds tighter comes first. In one line it goes from left to right, so `8 / 2 * 2` is 8:

1. `where`, `limit`, `with` and `pick` behind a row or list, from left to right
2. a minus before a single value, and `!`
3. `*`, `/`, `%`
4. `+`, `-`
5. `<`, `<=`, `>`, `>=`, `==`, `!=`, `in`
6. `&&`, `||`, where mixing the two needs parentheses

One can misread `a + b limit 3`, so a `+` beside one of the words from the first line needs parentheses: `(a + b) limit 3` gives at most 3 items, and `a + (b limit 3)` up to 3 more than a. Without them it doesn't compile. Comparisons don't need any, as in `read Note where { id } pick { id } == Nothing`.

### Comparing, and limits

**`==` and `!=` never convert.** Both sides have the same type, and their limits may differ. `1 == "1"` doesn't compile. `Nothing` can be compared with whatever may be nothing, and `[]` with a list. Two rows or two sets of fields are the same when all their fields are. That is only used in tests, and other lists can only be compared there too.

- **The compiler works out the limits of each result.** A price up to 1,000,000 times an amount up to 100 is a number up to 100,000,000. If a result, also one in between, could go past what a number can hold, it doesn't compile.
- **Nothing is divided by zero.** `/` and `%` compile only where the limits of the right side leave zero out, or after an `if` that has ruled it out.

## Limits are part of the type

`number(0 to 100)` is a type of its own, and so is `text(1 to 256)`. Languages call this a refinement type: an ordinary type, with a condition that each of its values keeps.

An `if` narrows it. What was ruled out is gone from the type of that name on the lines below:

```lang
function share(cents: number(0 to 1000000), people: number(0 to 20)) gives number(0 to 1000000)
  if (people == 0) return 0
  return cents / people
```

Without the `if` it doesn't compile, since `people` could be zero. Behind it `people` is a number from 1 to 20.

### What the condition can be

Only limits: how large a number is, how long a text or a list, and whether something may be `Nothing`. A name can also lose the zero, as above.

Other languages take any condition there, such as that a list is sorted, and ask a solver whether it holds. A solver can take long, or not know.

Limits are worked out by a few rules instead, so the answer is always the same and comes at once. Lean checks it again for [each program](file.md#what-fits-in-a-calculation). What limits can't say goes into [a test about every case](tests.md#about-every-case).

## Texts

- `+` puts two texts together. The result is as long as both, so the compiler knows its limits. Nothing is cut off: spaces at the ends are only cut from what a caller sends in, never from a text the program makes, also not when it is stored.
- A number is no text. `asText(amount)` makes one of it, as in `"You have " + asText(amount) + " notes."` It writes the digits, with a `-` in front below zero, and neither commas nor zeros in front.
- `length(name)` counts the code points. `start(name, 1)` gives the first ones, or the whole text where it is shorter, and `start(name, 0)` an empty text. The count can't be below zero, by its limits.

Looking for something inside a text isn't part of the language. Two real cases from an app that imports bookmarks stay functions by hand. The first gives a path up to its last slash, with the slash, and an empty text where there is none.

The second cuts the spaces at both ends of a tag and puts a hyphen for each gap between its words, so `sour  dough` becomes `sour-dough`. It can come out empty, and the procedure that calls it looks at that before it saves:

```lang
function upToLastSlash(path: text(1 to 2048)) gives text(0 to 2048)
function hyphenTag(name: text(1 to 2048)) gives text(0 to 2048)
```

## Lists

`where`, `limit` and `pick` work on a list that is here already, too:

```lang
procedure lookAtNewestShares()
  fails: "Failed to look at what was shared with you."

  const recent = list Share where { receiver: me } newest limit 100 pick { message, readAt }
  const unread = recent.rows where { readAt: Nothing }
  return { unreadOfNewest: length(unread), examples: unread limit 3 pick { message } }
```

`list` always means the database. Without this word nothing is asked there. So this counts among the newest 100 only. To count all of them, one asks the database, as `countUnread` in [shares.md](shares.md) does.

| How long the result is | Of | Works on |
| --- | --- | --- |
| 0 up to as long as before | `where { }` | items with fields |
| the smaller of both | `limit 3` | any list. The count can't be below zero |
| as long as before | `pick { }` | items with fields |
| as long as before | `each (item of items, item.price * 2)` | any list |
| both together, the least and the most | `a + b` | two lists whose items have the same type. Their limits may differ |
| one less | `rest(items)` | a list that isn't empty |

### What works on every list

- `with` changes fields of one set, as in `each (item of items, item with { price: item.price / 10 })`. It adds none, and what is set can have other limits than before.
- All of them keep the order. `[a, b]` is a list, and `length` counts the items.
- **Limits get wide enough for both.** `number(0 to 10)` in one list and `number(10 to 20)` in the other make a list of `number(0 to 20)`. The same goes for `[a, b]`.
- `[]` takes its type from the other side or from where it goes, as in `[] + items`. Where nothing says what would be in it, as in `const none = []`, it doesn't compile.
- `items == []` asks whether a list is empty. Outside of tests nothing else can be compared with a list. After `if (items == []) return 0` the compiler knows that there is at least one. The same goes for a field, such as `found.rows`, and for one that is `Nothing` at times: after `if (note.above == Nothing) return NotFound` it is there.

### Looking at the items

- `first(items)` is the first item, and `rest(items)` all but the first. Both compile only where the list can't be empty.
- `sum (item of items, …)` adds up what is worked out for each item, and `every` asks whether something holds for each. An empty sum is 0. The most items there can be, times the largest and times the smallest value of one, have to fit into a number. Then no sum on the way can go past it either, whatever the order.
- Pages belong to the database. `newest`, `rows`, `next` and a `limit` that must be there go with a `list` in a procedure or query. In a test a `list` may leave out the `limit`, and is then [a plain list of all rows](tests.md#about-every-case). A list made here goes out inside an answer, as `examples` above, and has no `next`.

### Rows stay rows

**Rows stay rows.** A list from the database can go through `where`, `limit`, `first`, `rest` and a name, and each item is still the row it was. It has the fields the `list` named behind `pick`, whose rights were asked there, and no others can be used. More isn't possible with a row: it can't be put into another list with `+` or `[ ]`, can't be the result of `each`, and can't be handed to a function. `pick` makes sets of fields of it first, and those are plain values. In a `pick` on a list that is here already, no other row can be opened, and not on one of its rows either: `first(recent.rows) pick { sender { name } }` doesn't compile. Who wants the sender opens it behind the `list` itself, where the database reads both in the same moment. As before, no row goes out in an answer, and one from a list has to be read again before it is changed.

## A function that calls itself

It compiles when the compiler sees that it ends. Between its own parameter and what it hands on, one of these has to be true, for the same parameter in each call:

- it hands on the `rest` of its list,
- or a number that is smaller by at least 1, while the limits of the parameter or an `if` keep it from going below its smallest.

`largest` hands on the rest each time, and stops at the empty list. If it handed on `numbers`, or had no `if`, it wouldn't compile. Functions can't call each other in a circle.

A function that calls itself says behind `gives` what comes back, since that can't be worked out from itself. The compiler takes it as given for the inner call and has to show it for the outer one. `largest` gives at most 100, because the first number and the other one both are.

### What it can't see

**What it can't see.** Some functions end and have limits, and the compiler can't show it by itself. The product of all numbers from 1 to n is one:

```lang
function product(n: number(0 to 18)) gives number(1 to 6402373705728000)
  if (n == 0) return 1
  return n * product(n - 1)
```

It ends. But for the limits the compiler only knows that n is up to 18 and that the inner result is up to 6402373705728000, and multiplied that is far too much. So it doesn't compile by itself. With a test that says what comes out for each n from 0 to 18, one `expect` after the other, it does:

```lang
test "The product of all numbers up to n"
  expect product(0) == 1
  expect product(1) == 1
  expect product(2) == 2
  // and so on, up to product(18)
```

The compiler takes each line for the inner call and shows the next one with it. So a wrong number doesn't compile. It works for a function with one number, and the test stands in the same file. Lean checks each case too.

With 19 there is no way, not by hand either, since the result doesn't fit into a number any more.

**Ending isn't the same as being quick.** That a function ends is proven, but not in what time. `n` going down from a billion ends too, and takes too long. The limits of time and depth of a request, in [backend.md](backend.md), hold for functions as well: if one is passed, the procedure fails, and nothing is written.

So the language isn't Turing complete, and that is on purpose. In one that is, a program can run forever, and no tool can tell for each program whether it does.

## By hand

A function with `gives` and no body is written in TypeScript, as [backend.md](backend.md) says. It is trusted and not proven.

## Tests

A test can use a function directly. Nobody asks for anything, so there is no `asks` in it:

```lang
test "The largest number is found"
  expect largest([3, 9, 4]) == 9
  expect largest([]) == 0

test "No number is larger than the largest"
  given numbers: number(0 to 100)[0 to 50]

  expect every (item of numbers, item <= largest(numbers))
```

The first is about these numbers, the second about every list. Both work as in [tests.md](tests.md), with these differences:

- **It holds only** `const`, `expect`, `if`, and `given` with a type. There are no rows, no requests, no tools and no time, since a function knows none of them. In a test with fixed values an `if` has to hold, as [elsewhere](tests.md). No condition has a `true` or `false` of its own, as in `if (true)` or `… || true`, since it would be settled before the test runs. Comparing with one is fine: `isOld(then, later) == true`.

- **At least one `expect` compares what a function gives** with something that didn't come from a function: a fixed value, a `given` or one worked out from them. Each `expect` has to be reached. The comparison stands in the `expect` itself, alone or with `&&`, `||`, `!`, `every`, or in front of `==`, `!=` and `in`. One inside a list or behind a name doesn't count, so such a test is refused, and is written plainly instead.

- **It stands in the file of the function,** like every test.

- **A function by hand** runs for real in a test with fixed values. A test about every case can't use one, since nothing is known of it but its type.
