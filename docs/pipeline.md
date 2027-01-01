# Pipelines

**A design, not built.** A procedure answers one request and ends at once. A pipeline carries a job to its end, also when that takes days, asks services outside on the way, and goes on where it was after a crash.

## One in full

Someone adds up to 500 bookmarks at once. Each page gets asked for its title, and one that doesn't answer stops nobody.

```text
vendor web
  readTitle(url: Bookmark.url) gives optional { title: Bookmark.title }

pipeline fillTitles(batch: Import.id)
  fails: "Failed to finish the import."
  only: edit Import where { id: batch }

  const pages = list Bookmark where { batch } limit 500 pick { id }
  for (page of pages.rows)
    optional call fillTitle(page.id)

  const import = read Import where { id: batch } pick { id }
  if (import == Nothing) return Done
  save import with { state: ImportState.finished }
  return Done

pipeline fillTitle(id: Bookmark.id)
  fails: "Failed to fetch the title."
  only: edit Bookmark where { id }

  const page = read Bookmark where { id } pick { url }
  if (page == Nothing) return Done
  const answer = call web.readTitle(page.url)
  if (answer == Nothing) return Done

  const fresh = read Bookmark where { id } pick { id }
  if (fresh == Nothing) return Done
  save fresh with { title: answer.title }
  return Done
```

A procedure starts it with `begin`, which stands among its writes. So the import is never stored without its pipeline:

```text
  save made
  begin fillTitles(made.id)
```

## Stretches

**What stands between two calls or waits is a stretch, and each stretch is like a procedure.** It reads, decides, and then its writes all happen or none. So what is proven for a procedure holds for each stretch.

A `call` can take minutes, and a `wait` days. Meanwhile a row can change. So a `save` or `remove` takes only a row that was read in the same stretch. Anything else doesn't compile:

```text
  const answer = call web.readTitle(page.url)
  save page with { title: answer.title }
       ^ page was read before the call, and may have changed since. Read it again
```

What was read earlier can still be used as a value, such as `page.url`. Between two stretches others see what is stored so far.

## Asking something outside

A `vendor` is anything outside the language: a service, files, a process. The program names what it can be asked, with the types of what goes in and comes back. `use` says which code does it.

- **An answer of another type** counts as a failure.
- **No for good is an answer and no failure.** With `gives optional { … }` the vendor says `Nothing`, such as for a page without a title. So it isn't asked again.
- **A failure is tried again** by the tool, which also decides how often and how long apart. The program doesn't say it, so there is no word for it.
- **A call may arrive twice** when its answer gets lost. Each goes out with the number of its step, which stays the same, so that a service can tell.

## Parts

**A pipeline can `call` another one.** It runs as a part of the same job, and what it returns comes back. That answers four questions at once.

### Branches that meet again

An `if` ends in a return, here too. What both ways have in common stands behind the `call`:

```text
pipeline checkClaim(id: Claim.id)
  fails: "Failed to check the claim."
  only: edit Claim where { id }

  const result = call findRisk(id)
  const claim = read Claim where { id } pick { id }
  if (claim == Nothing) return Done
  save claim with { risk: result.risk }
  return Done

pipeline findRisk(id: Claim.id)
  fails: "Failed to find the risk."

  const claim = read Claim where { id } pick { name }
  if (claim == Nothing) return { risk: Nothing }
  const first = call identity.check(claim.name)
  if (first.risk < 50) return { risk: first.risk }

  const second = call provider.check(claim.name)
  return { risk: second.risk }
```

### Going on after a failure

A failed `call` ends the pipeline, and `stopped` runs. With `optional` in front it gives `Nothing` instead, and the next line comes. The word means what it means in a table: this may be missing.

### Passing over one item

A return in the part ends only the part. So `fillTitle` passes over a page without a title, and the loop goes on with the next one.

### Again until it is right

A `for` over numbers says how often at most, and a `return` in it ends the pipeline. This one sends work back up to five times:

```text
pipeline write(id: Draft.id)
  fails: "Failed to write the draft."

  for (round of 1 to 5)
    call writer.work(id, round)
    const review = call reviewer.judge(id)
    if (review.good) return { rounds: round }

  return { rounds: Nothing }
```

## Loops and lists

- **`list` has a `limit`, as in a procedure.** What it gave is remembered, so the loop goes over the same items after a crash, in the same order.
- **Each pass has steps of its own.** They are known by the place in the program and by how many passes came before.
- **One item after the other.** Several at once is left out for now: nothing so far needs it, and the order of the writes would be open.
- **A loop with a write in it has one stretch for each pass** when a call stands in it too. Without one, all passes are one stretch, as in a procedure.

The compiler works out how many steps a pipeline can have at most: 500 passes with a stretch, a call and another stretch are 1,500. A tool says how many it can take, and a pipeline that could need more doesn't get built. On Cloudflare Workflows that is [10,000 unless set higher](https://developers.cloudflare.com/workflows/reference/limits/).

## Waiting

```text
  wait 1 hour
  const report = wait Report where { claim: id } limit 7 days pick { score }
```

The first line lets time pass. The second waits for a row, and gives its fields as soon as it is there.

- A row that is there already counts, so a webhook that comes early isn't lost.
- `limit` says how long at most, from 1 minute to 365 days. Without it the line doesn't compile. When the time is over, the `wait` has failed.
- `where` names an id or all fields of a `unique`, so it is never about two rows.
- The end is stored when the wait begins. A crash doesn't make it longer.

In a test nothing waits. There `wait 7 days` is a line of the test, and moves its clock.

## When it fails

`stopped` is the last block of a pipeline, and runs when something in it failed for good. It is one stretch, without `call` and `wait`:

```text
  stopped
    const claim = read Claim where { id } pick { id }
    if (claim == Nothing) return Done
    save claim with { state: ClaimState.stuck }
    return Done
```

If a part fails, its own `stopped` runs first, then that of whoever called it, unless `optional` stands there.

A pipeline that stopped stays in a list for 30 days. A person can let it go on. It goes on at the step that failed, with all answers from before, so nothing is ordered or paid twice. What `stopped` has written stays until a later step writes something else there.

## What is remembered

For each run:

- which pipeline, what went in, and which version of the program
- for each step that is done: its place, its pass in each loop around it, and its answer
- for a wait: when it ends

A stretch stores its answer together with its writes, in the same write. So it never happens twice. A step gets at most 1 MiB, which the compiler checks from the types.

**Answers are deleted when the run is done**, and 30 days after it stopped. A secret can't go into one, since a secret goes to nothing outside. A private value can, and only to a vendor whose input is marked `private`.

## When the program changes

**A run keeps the steps it began with.** A release keeps the source of each program that still has runs, and compiles it with the new tables. A program is a file of data, so the engine can have both files at once. The old one goes when its last run is done.

Tables and rights are always the new ones. So a right that was taken away is gone for old runs as well.

If an old program doesn't compile with the new tables, the release stops and says which runs are in the way. One can wait for them, stop them, or keep the field a while longer.

## Why it always ends

- A list has a limit, and a `for` over numbers has both ends.
- Each `wait` has a longest time, and each `call` fails after the last try.
- Pipelines can't call or begin each other in a circle.

So there is a longest time for each pipeline.

## What gets proven

- **Proven for every program:** each stretch does what it says with the rights it has. After a crash no stored stretch happens twice, and the run goes on with the answers it has.
- **Taken for granted:** the tool keeps what is stored, and wakes a run.
- **Only tested:** the vendors, and the waking.

## New words

`pipeline`, `vendor`, `begin`, `wait` and `stopped`, and `minutes`, `hours` and `days` beside the `minute`, `hour` and `day` that are there. `call` and `optional` are there already, and keep their meaning. `limit` now goes with a time as well.

## Left out

- **Several steps at once.**
- **Waiting for one of two rows.** A table with a row for either does it.
- **A pipeline that runs by the clock**, such as every night. That begins one, and is about `begin`, not about this.
