# The second trial: a list, a loop and messages

`updateBookmark` in [the first trial](trial.md) reads one row and changes one. `sendShare` from [shares.md](shares.md) is harder: it reads two tables, asks something of each of up to 50 friends, adds a share for each, and sends each a message. It was turned into WebAssembly by hand in the same way, and run and proven.

**It holds.** For everything stored, everyone who asks, every bookmark and every list of 1 to 50 friends, the WebAssembly decides what the program says. Lean has proven that. That the database then does it is tested. Loops and a memory made the proof about twice as long, and nothing in the language had to change for it.

| Part | Where | How it is held |
| --- | --- | --- |
| What the words mean: several tables, `every`, `new`, `saveOnce`, `for`, several writes, `notify` | `proofs/Roleplay/Several.lean` | Run on ten cases in `Sharing.lean` |
| The core | `core/sendShare.wat` | Proven in Lean |
| The hooks | `shareDatabase.ts` and `shareDrive.ts` in backstory, in `d1/trials/hooks/` | 22 tests in Cloudflare's runtime with the D1 on this computer |

## How a list gets into the core

The first core had no memory. A list needs one:

```
hooks:  here are the friends, one behind the other, each with whether you are friends
core:   goes through them: is one no friend? -> refused
core:   writes one share for each behind them -> add these, and send these
hooks:  stored, or: something had changed meanwhile, or: nobody can tell
```

**One core can serve all requests.** The first trial guessed that each request would need a fresh memory. It doesn't. The proof is about any memory: what it held before makes no difference, apart from the list that was just written.

And nothing waits between writing the list and reading the shares, so no other request gets in between. A test with a pause put there fails.

**The core decides every field of every share,** the sender and the bookmark too, and the hooks only carry them to the database.

## What is proven

`share_does_what_the_program_says` in `core/proofs/Core/Share/Theorems.lean` is about one call of `found` and the write that follows. The WebAssembly ends and never traps. Then Lean works out what follows from what it gave back and wrote into its memory, with a function called `carryOut`: the answer, the shares and the messages. That is the same as what `sendShare` means by `Several.lean`. The memory has to be one page at least, which it always is.

**No SQL, no TypeScript and no database is in the proof.** `carryOut` stands for them. A second theorem says what `saved` gives back, as in the first trial.

### What it takes for granted

It takes for granted what the first trial does, and this:

- **The hook for reading says what is stored:** whether the bookmark is there, whether the caller owns it, its title and address, whether the caller has a full account, and for each friend whether they are one.

- **What is stored is what the columns say:** whole numbers from 1 on and smaller than 2^53 as ids, and texts as texts. SQLite lets other values in. For those the proof says nothing, and the tests hold what the hooks do: a broken id counts as nobody, and a broken title or address fails before anything is written.

- **The hook for writing writes only if all of that is still so,** and then all shares and messages or none. Here one list of facts is enough for the read and the write: the program itself reads who owns the bookmark and each friendship, so all of it is compared, and the full account is asked again.

- **The caller is who they say.** The number of the caller has to come from a sign-in that checks it. The Worker in the tests just takes it from the request, which is fine only there.

- **The database gives each new share an id of its own,** and keeps every reference: no share, friendship or message for a person who isn't there. In the proof the ids simply come from outside.

- **The list is clean.** Doubles are gone, and 1 to 50 are left. `shareDrive.ts` does that before the core is asked, so it is tested and not proven.

### The glue, and a smaller model

- **The glue in `shareDrive.ts` carries each number to its place.** It is longer than in the first trial, since it also writes the list and reads the shares at fixed places in the memory. `carryOut` and `friendIn` in Lean say the same thing, and a person has to compare them.
- **The model is smaller than the language.** A visitor gets `NotFound` instead of `SignedOut`, how long a message is isn't checked, and a new share has no `madeAt`. A column of the table `User` stands for what the sign-in says about a full account.

**What [proof.md](proof.md) proves for every program isn't proven for these words yet,** such as that an answer gives away nothing hidden. `Several.lean` stands beside the smaller model. Both should become one, with the theorems about all of it.

## What D1 showed

Two reads that belong together go in one batch, which D1 runs as one. The write is one batch of three statements, however many friends there are: the check, the shares and the messages.

| What happens between the read and the write | What comes out |
| --- | --- |
| A friendship ends, or the friend is gone altogether | refused, nothing written |
| The bookmark goes, or gets another owner | not found, nothing written |
| The caller's full account ends | refused, nothing written |
| The title or the address changes, or a friendship is replaced by a new one | it starts again and works |
| A friendship with somebody who isn't in the list ends | nothing starts again |
| The title changes three times | failed, nothing written |
| Something goes wrong between the shares and the messages | not known, and in fact neither is written |

### What the tests found

A bookmark whose title or address is broken fails for its owner once the core has said yes. Before that, its owner is refused as usual, such as over somebody who is no friend. Nobody else finds it, as if it weren't there. One whose owner is broken belongs to nobody, so nobody finds it.

A message that is kept doesn't hang on the bookmark. It stays in the queue when the bookmark is replaced or removed.

27 wrong versions were tried. The tests noticed 25 at first. One of the others showed that a test was missing, about whose friendship is checked, and it is there now.

The last one was no mistake: it was the shared core from above. With a real pause in it, the tests notice that one too. A review then found three more mistakes in the hooks and none in the core. With what it added there are 29 wrong versions, and the tests notice all of them.

**Only half of `notify` is here.** The messages are stored together with the shares. Taking them from there, sending them, and trying again until they are out is not part of the trial.

## What a list and a loop cost

| | First trial | This one |
| --- | --- | --- |
| Lines of WebAssembly | 30 | 54 |
| Lines of Lean about it | 272 | 537 |
| Lines of Lean about memory, for any program | 0 | 29 |
| Lines of hooks | 87 | 106 |

Lines are counted without blank ones, with the ones that write the program out once more. The hooks here use a few lines of the first trial's.

- **Each loop took one proof by induction,** and they look alike: one more item, then the rest. A compiler that always writes a loop the same way could write that proof too. That is a guess until it is tried.

- **What a loop writes to the memory** took the most lines that a compiler could share: a write is read back, and everything else stays as it was.

- **The rest is about `sendShare` itself:** who may do what, and that the plan in the memory is the plan of the program.

## What it says about the language

- **The least number in `1 to 50` matters.** Rights are asked for each row that is added. With no friend in the list nothing would be added, so nobody would ask for the full account, and the answer would be `Done`. The proof needs the 1. That is right by the rules, and worth knowing for a list that may be empty.

- **What the answer is when a list is too long** isn't said clearly enough in [backend.md](backend.md). The trial answers failed.

- **Cleaning the input belongs into the core as well.** It is the same for each program, so the [engine](structure.md#the-engine) can do it, proven once.
