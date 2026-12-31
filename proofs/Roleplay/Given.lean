import Roleplay.Programs

/-! Three tests about every case, checked in two ways: tried with made-up cases, and proven for all. They stand in docs/tests.md.

```
test "Whoever may edit a bookmark changes its title, and nothing else"
  given article: bookmark, asker: user, newTitle: bookmark.title
  const answer = asker asks updateBookmark(article.id, newTitle)
  if (asker.id == article.owner || asker.id in editor(article.team))
    expect answer == { id: article.id, title: newTitle, url: article.url }
    expect read bookmark where { id: article.id } == article with { title: newTitle }

test "Nobody else changes a bookmark"
  given article: bookmark, asker: user, newTitle: bookmark.title
  const answer = asker asks updateBookmark(article.id, newTitle)
  if (asker.id != article.owner && !(asker.id in editor(article.team)))
    expect answer != Worked
    expect read bookmark where { id: article.id } == article

test "Who can only read a bookmark is refused, and who can't read it doesn't find it"
```
The third is written out in docs/tests.md.

This model has one table. A user is a number, and what a role finds is a list of such numbers. That each of them has a row of its own isn't in it. -/

namespace Roleplay.Examples

/-- What `given` stands for: everything the tests don't fix. The one who asks is always signed in. -/
structure Given where
  world : World
  asker : Nat
  checks : Name → Bool
  id : Nat
  article : Row
  newTitle : Val

/-- The bookmark is stored, and holds its own id. -/
def Given.valid (g : Given) : Prop := g.world.rows g.id = some g.article ∧ g.article "id" = .ref g.id

def Given.input (g : Given) : Name → Val
  | "id" => .ref g.id
  | "newTitle" => g.newTitle
  | _ => .nothing

def Given.serve (g : Given) (p : Proc) : Option (Reply × World) := p.serve bookmark g.world { id := some g.asker, is := g.checks } g.input

/-- `asker.id == article.owner || asker.id in editor(article.team)` -/
def Given.mayEdit (g : Given) : Bool :=
  g.article "owner" == .ref g.asker || match g.article "team" with
    | .ref team => (g.world.roles "editor" team).contains g.asker
    | _ => false

/-- `asker.id in reader(article.team)`, or the one who owns the team. Here a team's owner is found like a role. -/
def Given.mayRead (g : Given) : Bool :=
  match g.article "team" with
    | .ref team => (g.world.roles "teamOwner" team).contains g.asker || (g.world.roles "reader" team).contains g.asker
    | _ => false

/-- `asker.id in reader(article.team)` alone. -/
def Given.isReader (g : Given) : Bool :=
  match g.article "team" with
    | .ref team => (g.world.roles "reader" team).contains g.asker
    | _ => false

/-- `asker.id == design.owner` alone. -/
def Given.ownsTeam (g : Given) : Bool :=
  match g.article "team" with
    | .ref team => (g.world.roles "teamOwner" team).contains g.asker
    | _ => false

/-- `design != Nothing` -/
def Given.hasTeam (g : Given) : Bool :=
  match g.article "team" with
    | .ref _ => true
    | _ => false

theorem Given.mayRead_is (g : Given) : g.mayRead = (g.isReader || g.ownsTeam) := by
  unfold mayRead isReader ownsTeam; cases g.article "team" <;> simp [Bool.or_comm]

/-- What comes out of a test: it failed, its `if` was false, or it held where it looked. A program that gives no answer at all has failed. -/
inductive Outcome where
  | failed
  | skipped
  | held
  deriving DecidableEq

def look (reached holds : Bool) : Outcome := if !reached then .skipped else if holds then .held else .failed

def Reply.worked : Reply → Bool
  | .done | .fields _ => true
  | _ => false

/-- The row as it is afterwards is this one, in every field. -/
def storedIs (after : World) (n : Nat) (row : Row) : Bool :=
  match after.rows n with
  | some new => bookmark.fields.all fun f => new f == row f
  | none => false

def editorsTest (p : Proc) (g : Given) : Outcome :=
  match g.serve p with
  | none => .failed
  | some (reply, after) => look g.mayEdit <|
      reply == .fields [("id", .ref g.id), ("title", g.newTitle), ("url", g.article "url")] &&
      storedIs after g.id (g.article.with [("title", g.newTitle)])

def othersTest (p : Proc) (g : Given) : Outcome :=
  match g.serve p with
  | none => .failed
  | some (reply, after) => look (!g.mayEdit) <| !Reply.worked reply && storedIs after g.id g.article

def isRefused : Reply → Bool
  | .refused _ => true
  | _ => false

def toldTest (p : Proc) (g : Given) : Outcome :=
  match g.serve p with
  | none => .failed
  | some (reply, _) => look (!g.mayEdit) <| if g.mayRead then isRefused reply else reply == .notFound

/-- Where each of the four lines with `expect` in the third test stands, from top to bottom. -/
def toldPlaces : List (Given → Bool) := [
  fun g => !g.mayEdit && g.isReader,
  fun g => !g.mayEdit && !g.isReader && !g.hasTeam,
  fun g => !g.mayEdit && !g.isReader && g.hasTeam && g.ownsTeam,
  fun g => !g.mayEdit && !g.isReader && g.hasTeam && !g.ownsTeam]

/-! ## Tried

In the first two tests both lines with `expect` stand under the same `if`, so a case that reaches one reaches the other, and one count is enough. The third has four, each under conditions of its own, and each is counted. -/

/-- A number made from another one, always the same way, so a case that fails can be found again. -/
def mix (seed salt : Nat) : Nat := ((seed * 48271 + salt * 69621 + 12345) % 2147483647) * 16807 % 2147483647

def someCase (seed : Nat) : Given :=
  let person salt := mix seed salt % 4 + 1
  let article : Row := fun
    | "id" => .ref 20
    | "owner" => .ref (person 1)
    | "team" => if mix seed 2 % 3 = 0 then .nothing else .ref 10
    | "url" => .text s!"https://{mix seed 3}.example"
    | "title" => .text s!"Old {mix seed 4}"
    | _ => .nothing
  { world := {
      rows := fun n => if n = 20 then some article else none
      roles := fun name team => if team = 10 then [if name = "teamOwner" then seed / 7 % 4 + 1 else person (10 + (name.toList.map Char.toNat).sum)] else [] }
    asker := person 6, checks := fun _ => true
    id := 20, article, newTitle := .text s!"New {mix seed 7}" }

def cases : List Given := (List.range 500).map someCase

def count (test : Given → Outcome) (o : Outcome) : Nat := (cases.filter (test · = o)).length

/-- A test passes when it fails nowhere and has looked at something. -/
def passes (test : Given → Outcome) : Bool := count test .failed = 0 && count test .held > 0

#guard passes (editorsTest updateBookmark) && passes (othersTest updateBookmark) && passes (toldTest updateBookmark)
-- One of the two looks at each case.
#guard count (editorsTest updateBookmark) .held = 237
#guard count (othersTest updateBookmark) .held = 500 - 237
#guard count (toldTest updateBookmark) .held = 500 - 237
-- Each `expect` of the third is reached, and each case that gets so far reaches one of them.
#guard (toldPlaces.map fun place => (cases.filter place).length) = [59, 167, 11, 26]
#guard 59 + 167 + 11 + 26 = count (toldTest updateBookmark) .held

/-! Programs with a mistake. Each fails wherever the test looks, or in a good part of it. -/

-- the new title goes into the address
#guard count (editorsTest wrong) .failed = 237
-- it says Done and does nothing
#guard count (editorsTest (.ret .done)) .failed = 237
#guard !passes (othersTest (.ret .done))
-- it finds nothing for anyone
#guard count (editorsTest (.ret .notFound)) .failed = 237
-- it works for the owner alone, and refuses the team's editors
def ownersOnly : Proc :=
  .read "found" (.param "id") ["id", "owner", "title", "url"] <|
  .ifNothing "found" (.ret .notFound) <|
  .ifHolds (.not (.equal (.field "found" "owner") .me)) (.ret (.refused "Only for its owner.")) <|
  .change "updated" "found" [("title", .param "newTitle")] <|
  .save "updated" (.pick "updated" ["id", "title", "url"])
#guard ownersOnly.compiles && !passes (editorsTest ownersOnly) && passes (othersTest ownersOnly)

-- it says Refused where nothing is found, so to somebody who can't read the bookmark. That is the wrong answer
def tells : Proc :=
  .read "found" (.param "id") ["id", "title", "url"] <|
  .ifNothing "found" (.ret (.refused "You may not do this.")) <|
  .change "updated" "found" [("title", .param "newTitle")] <|
  .save "updated" (.pick "updated" ["id", "title", "url"])
#guard tells.compiles && passes (editorsTest tells) && passes (othersTest tells) && !passes (toldTest tells)

/-! ## Proven -/

/-- What `updateBookmark` does, worked out once for both tests. -/
theorem served (g : Given) (ok : g.valid) :
    ∃ reply after, g.serve updateBookmark = some (reply, after) ∧
      (g.mayEdit = true → reply = .fields [("id", .ref g.id), ("title", g.newTitle), ("url", g.article "url")] ∧
        after.rows g.id = some (g.article.with [("title", g.newTitle)])) ∧
      (g.mayEdit = false → Reply.worked reply = false ∧ after = g.world ∧ (if g.mayRead then isRefused reply else reply == .notFound) = true) := by
  obtain ⟨there, named⟩ := ok
  have edits : ∀ v, bookmark.mayEdit g.world { id := some g.asker, is := g.checks } g.article "title" = g.mayEdit ∧
      bookmark.mayEdit g.world { id := some g.asker, is := g.checks } (g.article.with [("title", v)]) "title" = g.mayEdit := by
    have right (row : Row) (owner : row "owner" = g.article "owner") (team : row "team" = g.article "team") :
        bookmark.mayEdit g.world { id := some g.asker, is := g.checks } row "title" = g.mayEdit := by
      simp only [Table.mayEdit, bookmark, or_true, ite_true, List.any_cons, List.any_nil, Bool.or_false, Given.mayEdit]
      unfold Who.has; rw [owner, team]
      have same (a b : Nat) : (Val.ref a == Val.ref b) = (a == b) := by rw [Bool.eq_iff_iff]; simp
      cases g.article "owner" <;> cases g.article "team" <;> simp [same]
    exact fun v => ⟨right _ rfl rfl, right _ (by simp [Row.with, List.lookup]) (by simp [Row.with, List.lookup])⟩
  have now := (edits .nothing).1
  have reads : ∀ f, g.mayEdit = true → bookmark.mayRead g.world { id := some g.asker, is := g.checks } g.article f = true := by
    intro f may
    rw [← (edits .nothing).1] at may
    simp only [Table.mayEdit, bookmark, or_true, ite_true, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at may
    simp only [Table.mayRead, bookmark, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
    rcases may with h | h <;> simp [h]
  have readsAll : ∀ f, bookmark.mayRead g.world { id := some g.asker, is := g.checks } g.article f = (g.mayEdit || g.mayRead) := by
    intro f
    simp only [Table.mayRead, bookmark, List.any_cons, List.any_nil, Bool.or_false, Given.mayEdit, Given.mayRead]
    unfold Who.has
    have same (a b : Nat) : (Val.ref a == Val.ref b) = (a == b) := by rw [Bool.eq_iff_iff]; simp
    have nothing (b : Nat) : (Val.nothing == Val.ref b) = false := by rw [beq_eq_false_iff_ne]; simp
    have text (s : String) (b : Nat) : (Val.text s == Val.ref b) = false := by rw [beq_eq_false_iff_ne]; simp
    have number (n : Int) (b : Nat) : (Val.number n == Val.ref b) = false := by rw [beq_eq_false_iff_ne]; simp
    cases g.article "owner" <;> cases g.article "team" <;> simp [same, nothing, text, number, Bool.or_assoc, Bool.or_comm]
  have input : g.input "id" = .ref g.id := rfl
  have title : g.input "newTitle" = g.newTitle := rfl
  cases found : bookmark.look g.world { id := some g.asker, is := g.checks } g.id ["id", "title", "url"] with
  | none =>
    refine ⟨.notFound, g.world, by simp [Given.serve, Proc.serve, updateBookmark, Proc.run, Expr.eval, input, found, Env.set, Answer.eval], ?_, ?_⟩
    rotate_left
    · intro may
      cases can : g.mayRead
      · exact ⟨rfl, rfl, rfl⟩
      · have sees : ∀ f, bookmark.sees g.world { id := some g.asker, is := g.checks } g.id f = some (g.article f) := by
          intro f; simp [Table.sees, there, readsAll, can]
        have : bookmark.knows g.world { id := some g.asker, is := g.checks } g.id = true := by
          unfold Table.knows; rw [List.any_eq_true]; exact ⟨"id", by simp [bookmark], by simp [sees]⟩
        simp [Table.look, this, sees] at found
    intro may
    have sees : ∀ f, bookmark.sees g.world { id := some g.asker, is := g.checks } g.id f = some (g.article f) := by
      intro f; simp [Table.sees, there, reads f may]
    have : bookmark.knows g.world { id := some g.asker, is := g.checks } g.id = true := by
      unfold Table.knows; rw [List.any_eq_true]; exact ⟨"id", by simp [bookmark], by simp [sees]⟩
    simp [Table.look, this, sees] at found
  | some r =>
    have all : r = { id := g.id, asked := fun f => if f ∈ ["id", "title", "url"] then some (g.article f) else none, sets := [] } := by
      unfold Table.look at found
      split at found
      · rename_i h
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        simp only [Option.some.injEq] at found
        rw [← found]; congr 1; funext f
        by_cases m : f ∈ ["id", "title", "url"]
        · have := h.2 f m
          simp only [Table.sees, there] at this ⊢
          split at this <;> simp_all
        · simp only [m, ite_false]
      · cases found
    have can : g.mayEdit = false → g.mayRead = true := by
      intro no
      unfold Table.look at found
      split at found
      · rename_i h
        have := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) "id" (by simp)
        simpa [Table.sees, there, readsAll, no] using this
      · cases found
    subst all
    cases may : g.mayEdit
    · refine ⟨.refused "You may not do this.", g.world, ?_, by simp, fun _ => ⟨rfl, rfl, by simp [can may, isRefused]⟩⟩
      simp [Given.serve, Proc.serve, updateBookmark, Proc.run, Expr.eval, input, found, Env.set, Answer.eval, evalSets, getAll, Found.get, List.lookup,
        Table.allows, there, edits, may]
    · refine ⟨_, g.world.apply { id := g.id, sets := [("title", g.newTitle)] }, ?_, fun _ => ⟨rfl, by simp [World.apply, there]⟩, by simp⟩
      simp [Given.serve, Proc.serve, updateBookmark, Proc.run, Expr.eval, input, title, found, Env.set, Answer.eval, evalSets, getAll, Found.get, List.lookup,
        Table.allows, there, now, (edits _).2, may, named]

theorem editorsTest_proven (g : Given) (ok : g.valid) : editorsTest updateBookmark g ≠ .failed := by
  obtain ⟨reply, after, run, may, _⟩ := served g ok
  unfold editorsTest look; rw [run]
  cases h : g.mayEdit
  · simp
  · obtain ⟨rfl, now⟩ := may h; simp [storedIs, now]

theorem othersTest_proven (g : Given) (ok : g.valid) : othersTest updateBookmark g ≠ .failed := by
  obtain ⟨reply, after, run, _, others⟩ := served g ok
  unfold othersTest look; rw [run]
  cases h : g.mayEdit
  · obtain ⟨no, rfl, _⟩ := others h; simp [storedIs, no, ok.1]
  · simp

theorem toldTest_proven (g : Given) (ok : g.valid) : toldTest updateBookmark g ≠ .failed := by
  obtain ⟨reply, after, run, _, others⟩ := served g ok
  unfold toldTest look; rw [run]
  cases h : g.mayEdit
  · simp [(others h).2.2]
  · simp

end Roleplay.Examples
