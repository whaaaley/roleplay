# The trial: one procedure as WebAssembly

To see whether the design holds, `updateBookmark` from [teams.md](teams.md) was turned into WebAssembly by hand, the way a compiler would do it, and run and proven. The WebAssembly and its proof are in `core/`, and `scripts/core` checks them. The hooks are glue, so they stand in [backstory](https://github.com/whaaaley/backstory), in `d1/trials/`, with their tests.

## The two parts

| Part | Where | What it does | How it is held |
| --- | --- | --- | --- |
| The core | `core/updateBookmark.wat` | Decides who may do it, what is saved and what the answer is | Proven in Lean |
| The hooks | `d1/trials/hooks/` in backstory | Read from D1 and write to it, and carry the numbers back and forth | Tested in Cloudflare's runtime |

The core never calls a hook. It has one function for each place where the procedure goes on after it asked for something:

```
hooks:  here is bookmark 20, its owner, its team's owner, and the role of who asks
core:   found  -> save this title in row 20
hooks:  stored, or: something had changed meanwhile, or: nobody can tell
core:   saved  -> answer, start again, give up, or say that it isn't known
```

**The core has no memory.** A Worker serves many requests at once. If the core kept something between two calls, one person's request could get mixed up with another's.

So all it needs comes in with each call, and it has no memory, no global and no import. That is proven too, and the program from the project watertight says "sealed".

**It sees a text only as a number.** `updateBookmark` never looks inside a title, so the hooks keep the texts and the core says which one goes where. A procedure that compares or cuts texts will need them in a memory. [The second trial](trial-share.md) has one, for a list.

## What is proven

About one call of `found` and the write that follows it: for everything stored, everyone who asks, every id and every title, the WebAssembly ends, never traps, gives the same answer as the program in roleplay and leaves the same behind. `does_what_the_program_says` in `core/proofs/Core/Theorems.lean` says so. It is about the text of the file and the same `updateBookmark` as in [proof.md](proof.md), so what is proven there for every program holds for this step as well.

**The save comes later than the read,** and in between somebody may have changed something. `a_save_is_what_the_program_says_then` is about that. If the row still has the address that was read, and the caller may change its title at the moment of the save, then what is saved and answered is what the program would do if it ran at that very moment.

The right may hold for another reason by then. An editor may have become the owner.

About `saved`, another theorem says what it gives back for each outcome and each count of tries.

**Not proven is what lies around these calls:** the loop in `drive.ts`, what it does when a save is turned away or its reply gets lost, and that a hook ever comes back. The tests hold the first two. For the third there is only the time limit of the Worker.

### What it takes for granted

It takes for granted:

- **The hook for `read` says what is stored,** all of it from one moment. The proof needs whether the row is there, that it holds its own id, its url, and how the one who asks stands to it: the owner or not, the team's owner or not, reader, editor or neither. `Facts.true_` is this list. Nobody can be reader and editor of the same team, which `UNIQUE (team, user)` sees to.

- **The hook for `save` writes only if the row still has what was read and the right still holds,** and then this title into this row and nothing else. The hook asks for more here than the proof does. `StillSo`, what the proof needs, is that the row still has its id and its address, and that the caller may change its title now. The hook compares the old title as well. Lean doesn't need that. It is there for the rule of the language that a write compares every value that was read, and a test holds it.

- **The glue in `drive.ts` carries each number to its place.** It is about twenty lines. For one step, `carryOut` in Lean says the same thing, and a person has to compare the two.

- **What the file says is what runs.** Lean reads the text of the file, with the decoder from Talos. `wasm-tools` makes the binary from it, and nothing compares the two.

- **The model is smaller than the language,** as [proof.md](proof.md) lists: a visitor gets `NotFound` instead of `SignedOut`, and the length of a title isn't checked.

- **Cloudflare's engine** runs WebAssembly as its specification says.

## What D1 showed

D1 can check and write in one step. The first statement of a batch looks once more at what was read. If something has changed, it puts `NULL` into a column that takes none, and the whole batch is undone.

| What happens between the read and the save | What comes out |
| --- | --- |
| The editor is taken out of the team | not found, nothing written |
| The editor becomes a reader | refused, nothing written |
| The membership is replaced by one with the same id, as a reader | refused, nothing written |
| The bookmark is replaced by one with the same id and another owner | not found for the old owner, nothing written |
| The bookmark leaves the team, or is gone, or the team is | not found, nothing written |
| The title or the address changes | it starts again and works |
| Who owns the team changes, or the editor's membership is replaced, or the bookmark moves to another team they edit | it works at once, since the right still holds |
| Something that was read changes three times | failed, nothing written |

And when the database itself breaks:

| What breaks | What comes out |
| --- | --- |
| It is away at the read, or before the save is sent | failed, nothing written |
| The save is stored and its reply gets lost | not known |

### Values, and the words of an error

**The check compares the values, not version numbers.** The first version compared numbers, and the review broke it: a row that is replaced by another can have the same id and the same number. Comparing what was read needs no trust in whoever else writes.

It compares all that the program reads, the old title too, and asks the right to change it once more, inside the database. At first it also compared the rows the right came from.

Then an editor could fail only because the team changed hands three times, and a review of the second trial found that. The proof needs less than that. It holds even when another title came in between, so that one is noticed only because the language asks for it.

**That it was undone is known from words.** D1 says why a batch failed only in the text of its error. The hook looks for `NOT NULL constraint failed: request.holds` in it, and takes it for granted that the whole batch was undone then. That was seen only with the D1 on this computer. If D1 at Cloudflare said it in other words, the answer would be "not known", and nothing would be tried again.

**An id has to be smaller than 2^53.** From there on JavaScript takes some numbers for their neighbors. The hooks turn such an id away when a caller sends it, and the answer is failed.

A stored one counts as nobody, so it gives no right. The same goes for a stored value of another type than its column says, which SQLite allows.

### Broken rows and request numbers

**A broken row must not give itself away.** At first the read failed over it, before the core had said who may see the row. So a stranger got failed for a broken bookmark and not found for one that isn't there.

The review of the second trial found that. Now the hook for the save looks at it, once the core has said yes.

**The request number is only half there.** A number writes once. When it comes again and gets as far as saving, the trial says that it isn't known. Whoever has lost the right meanwhile is told so before, with refused or not found. The language wants more, `AlreadyDone` for the same request and a refusal for another one with its number, and for that the caller, the procedure and the input have to be stored with it. The trial leaves that out.

Fifteen wrong versions were tried, such as one with title and address swapped, one that lets readers edit, and one for each value that the check leaves out. The tests notice each of them. When the check changed, seven more were tried on it, and those are noticed too.

This ran in Cloudflare's own runtime, but with the D1 on this computer. It hasn't run on D1 at Cloudflare, which would need a database there.

## What it says about a compiler

This was written when a compiler was planned that makes WebAssembly for each program. Since December 31 one [engine](structure.md#the-engine) is planned for all of them. What stands here about the proof and the hooks is part of the reason.

- **The proof came apart into three steps,** and only the second is about this procedure: the text is these instructions, these instructions decide this, and this decision is what the program says.

  A compiler would write the instructions and the decision, and the steps in between look alike for each procedure. Whether they can be found without help for harder ones hasn't been tried.

- **A `for`, a list or a text inside the core** wasn't part of this. They need loops and memory, and that is where proofs about WebAssembly get long.

- **The hooks were written for this one procedure.** The compiler would write them from the table and the `read`, so they are the next thing to look at. Both mistakes that would have let somebody write without the right were in the hooks, none in the core.

- **[backend.md](backend.md#what-each-database-has-to-do) let the check compare row numbers.** Since this trial it compares the values.
