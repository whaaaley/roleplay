# The proof

The design is being proven in Lean before any of it is built. `proofs/` holds a small part of the language: one table with its permissions, and procedures with `read`, `if`, `with`, `save` and `return`. That is enough for `updateBookmark`. `scripts/proofs` checks all of it, and that nothing is left open.

## What is proven

For every program in this small part, whatever it says:

| What it says | Theorem |
| --- | --- |
| Two stores that look the same to a caller give this caller the same answer. So nothing hidden gets out, not even through the way an `if` goes. The one exception: `Refused` tells a caller that they lack a right | `answer_same` |
| A field that is different after a request is one the caller may edit, on the row as it was and as it is now | `writes_need_right` |
| Afterwards the whole write is stored, or everything is as it was | `all_or_nothing` |
| A row that `only` doesn't name is as it was | `only_holds` |
| A program that compiles always gives an answer. It uses no field that its `read` didn't name | `never_stuck` |
| Without `new` and `remove`, no row appears or is gone | `no_row_comes_or_goes` |

Lean can also run the small part. All six people from the first test in [tests.md](tests.md) get the answer that stands there, except that a visitor gets `NotFound`, since `SignedOut` isn't in it yet.

**Not in it yet:** more than one table, `new`, `remove`, several writes, `list`, `for`, functions, `private`, two requests at once, and the types with their limits. Roles are only what they find, not how they look it up. Functions and limits have [a proof of their own](file.md#calculations-proven). Nothing here says that Cloudflare or the later engine do their part.

## When the program itself is proven

The theorems above hold for every program, so they can't know what one is for. This one has a mistake: it writes the new title into the address.

```
const updated = found with { url: newTitle }
```

It compiles, it keeps to `only`, and an editor has the right to change both. So what is missing is a way to say what a procedure is for. Nearly all words for it are there already. A test says it for one example. To say it for all of them, nothing is made in it: `given` with a type stands for anyone and anything of that type.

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
```

[tests.md](tests.md#about-every-case) has a third one, about who is refused and who doesn't find it.

### What came out

So no second word is needed. A test with a typed `given`, such as `given asker: User`, is about every case, and one that makes its rows is about these rows. `proofs/Roleplay/Given.lean` does that with all three:

- **Tried:** Lean makes 500 bookmarks, people and titles. In 237 of them the person may edit, and the first test looks. In the other 263 the second and the third do, and 70 of these people are refused while 193 don't find it. Each of its four `expect` lines is reached: by 59, 167, 11 and 26 of them. The right program passes all three. Both lines with `expect` in the first two tests stand under one `if`, so each case that reaches one reaches the other.
- **Mistakes are found.** Three wrong programs fail in each of the 237: the one above, one that says `Done` and does nothing, and one that finds nothing for anybody. One that refuses the team's editors and works for the owner fails too, wherever an editor asks. One that says `Refused` to strangers fails the third.
- **Proven:** for the right program none of them fails, whatever bookmark is stored, whoever is signed in, whatever the title and whatever the roles find.

Counting what is reached is worth it. The first made-up cases held nobody who could only read, and the next ones nobody who owned the team and nothing else. Both were mistakes in how the cases were made, and the counts showed them.

The first form of this test looked only when the answer was `Worked`. The review showed that a program which refuses every editor passed it. That is why a test now says who has to succeed.

### What this model leaves out

**What this model leaves out:** it has one table, so a user is only a number and a role a list of numbers. That each of them is a row, and each title fits its length, isn't in it. `compiles` in Lean looks at names inside the procedure, and a second check, `namesFields`, whether the table has the fields.

A test about every case is useful before anything can find proofs. The compiler has to say which of the two it did, and in how many cases the test looked at something. A statement about nothing is true, and can be proven.

So a proof isn't enough: a test passes only when some made-up case also reaches each of its `expect` lines.

Rattle, which came out in December 2026, does the same with `requires` and `ensures` at each function, and doesn't build until they are proven. Its statements are written in a language of their own, called AnTT. Ours would be written in the language itself.

### What it takes

What it takes, in this order:

1. **`given` with a type in a test.** Decided on December 31, and in [tests.md](tests.md#about-every-case).

2. **The meaning of every word in Lean.** The small part has a handful of them.

3. **Something that finds the proofs.** A procedure has only a few ways through and no endless loop, so most should be found without help. For `updateBookmark` it took about twenty lines, by hand. No solver is needed for this small part: [one check](#tests-about-every-case-proven) does it.

4. **An engine that is proven,** once for every program. Otherwise the program on paper is proven, and not what runs. [structure.md](structure.md#the-engine) has it, decided on December 31.

5. **The ground.** That D1 stores what it is told stays trusted, and is tested.

6. **A look at the statements.** A proof can't know whether they say what somebody wants, or whether one is empty. A person reads them, and the compiler can break a program on purpose and see whether a proof notices.

## Tests about every case, proven

`scripts/proven` says how far each of the three tests of this kind in `testdata/proven` got. They are about a table of bookmarks where each has only an owner. A second program there has no such test, and counts for nothing. Nobody wrote a proof for them:

```
The owner changes the title, and nothing else: proven for every case
Nobody else changes anything: proven for every case
Every other bookmark stays as it was: tried with 500 cases, 140 of them reached an expect, and not proven, since line 72 looks at a row that isn't the one asked for, and the proofs don't know that yet
```

### How it goes

**How it goes.** `roleplay build <program> <to> <tests>` writes the program to one file, and its tests about every case to another, behind a copy of the first. So no test can be held against another program. For each fact of the table, such as `owner`, it is true of who asks or it isn't. So there are only so many ways through the procedure. Lean goes through each of them with names in place of values, and looks whether each `expect` comes out. On a way where its `if` is false, it isn't looked at.

**Why that is a proof.** `said_proven_holds` in `engine/proofs/Engine/Tests.lean` is proven once, for every program and every test: when this check says proven, each `expect` comes out wherever its conditions are true, whatever is stored, whoever is signed in, whatever the roles find and whatever `given` stands for. What the program does there is the same meaning that the engine is proven to keep to, in [file.md](file.md#what-is-proven).

**Two have to agree.** Lean says nothing about whether a condition is ever true, and a statement about nothing can be proven. So a test is called proven for every case only when Lean proves it and `roleplay test` passes it too, which fails when no made-up case reaches an `expect`. Both look at the same copy of the program, and a new test or file in `testdata/proven` is counted by itself. `Prove.lean` has only the first half, and says "proven wherever its conditions hold".

### What it finds, and what it can't decide

**What it finds.** Ten versions with one change each aren't called proven: four mistakes in the procedure, such as the new title in the address, five tests that say too much, and one whose condition is never true. Lean doesn't prove the first nine, and `roleplay test` fails all ten.

**What it can't decide yet** stays tried with 500 cases, and the line says why:

- a test with a second request, with another row than the one asked for, or about a name or any other field of who asks,
- a condition with a role, such as `asker.id in editor(article.team)`, which comes with [piece 15](pieces.md),
- an `expect` about anything but the whole answer or the whole row, or one that names the text of a `Refused`,
- a table whose rights ask for more than 12 facts, since each more doubles the ways,
- a test that rests on a type, such as that a title is never empty. The check knows no types.

**What it takes for granted:**

- **The step from the text to the two files,** as in file.md. What Lean read is exactly what stands in them, but only the compiler knows that it is what the test says.

- **Lean's own compiler,** which runs the check. The theorem is about the check as it is written.

- **What the two sides of a case are.** Somebody is signed in, and the row they ask for is there. `madeAt` isn't in it.

## Hurdles, and what was made simpler

The first two were decided on December 31, as described here.

**1. What a `read` asks for depended on everything below it.** Each field used later needed its right at the `read`. So the proof had to follow each name through the whole procedure, through every `with` and both ways of each `if`. In the first version that made `never_stuck` the longest proof. It was also hard for a person: one more line at the end could make the `read` at the top say `NotFound` to somebody. Now `read` names its fields as `list` does, and the two are one rule. The language and this proof together went from 448 lines to 292, and the following of names is gone:

```lang
const found = read Bookmark where { id } pick { id, title, url }
if (found == Nothing) return NotFound

const updated = found with { title: newTitle }
save updated
return updated pick { id, title, url }
```

### Conditions, writes and answers

**2. `if (saved == Nothing || saved.owner != me)` needed a rule of its own.** The right side was only allowed because the left one had ruled something out, so the compiler would have had to follow what is known through each `&&`, `||` and `!`. Now `== Nothing` always stands alone in its `if`, and nothing has to be followed. It cost one line more in eleven places of [shares.md](shares.md).

**3. `save` and `return` belong together.** After the write nothing may stand that can fail. In Lean both became one step, so no proof has to deal with something that comes after a write. The language can stay as it is, as long as this rule stays strict.

**4. `Refused` tells something.** Whoever is refused learns that they lack a right, and with it perhaps who has a role. This can't be avoided without giving wrong answers. It is a named exception in the theorem.
