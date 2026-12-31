import Core.Machine
import Roleplay.Examples

/-! What is proven about the trial. These statements are the ones to read. -/

namespace Core
open Wasm Wasm.SmallStep Roleplay Roleplay.Examples

/-- What the hook for `read` brings, as numbers. -/
structure Facts where
  there : UInt32
  owner : UInt64
  teamOwner : UInt64
  role : UInt32
  url : UInt32

/-- Whom a number stands for. 0 is nobody. -/
def person (me : UInt64) : Option Nat := if me = 0 then none else some me.toNat

def inRole (w : World) (row : Row) (role : Name) (n : Nat) : Prop := ∃ team, row "team" = .ref team ∧ n ∈ w.roles role team

/-- The promise of the hook for `read`, and no more than the proof needs: whether the row is there, its own id, its url, and how the one who asks stands to it. `text` says which text a number stands for.
Of an owner it only says whether it is the one who asks. There is one number for the role, so nobody can be reader and editor of a team at once. In the database `UNIQUE (team, user)` sees to that, and for a world where somebody is both, no facts keep this promise. -/
def Facts.true_ (f : Facts) (w : World) (me : UInt64) (id : UInt64) (text : UInt32 → Val) : Prop :=
  match w.rows id.toNat with
  | none => f.there = 0
  | some row => f.there ≠ 0 ∧ row "id" = .ref id.toNat ∧ text f.url = row "url" ∧
      (me ≠ 0 → (f.owner = me ↔ row "owner" = .ref me.toNat) ∧ (f.teamOwner = me ↔ inRole w row "teamOwner" me.toNat) ∧
        (f.role = 1 ↔ inRole w row "reader" me.toNat) ∧ (f.role = 2 ↔ inRole w row "editor" me.toNat))

/-- What the glue does with a decision: give the answer, or have the hook for `save` store one title and then give the answer. -/
def carryOut (w : World) (text : UInt32 → Val) : UInt32 × UInt64 × UInt32 × UInt32 → Reply × World
  | (code, id, title, url) =>
    if code = 0 then (.notFound, w)
    else if code = 1 then (.refused "You may not do this.", w)
    else (.fields [("id", .ref id.toNat), ("title", text title), ("url", text url)], w.apply { id := id.toNat, sets := [("title", text title)] })

theorem has_field {w : World} {c : Caller} {row : Row} {f : Field} :
    (Who.field f).has w c row = true ↔ ∃ n, c.id = some n ∧ row f = .ref n := by
  unfold Who.has; cases row f <;> cases c.id <;> simp

theorem has_role {w : World} {c : Caller} {row : Row} {name : Name} :
    (Who.role name "team").has w c row = true ↔ ∃ n, c.id = some n ∧ inRole w row name n := by
  unfold Who.has inRole; cases row "team" <;> cases c.id <;> simp

/-- The rights that count for `updateBookmark`, asked with the numbers the hook brought. -/
theorem rights {w : World} {c : Caller} {row : Row} {me : UInt64} {f : Facts} (who : c.id = person me)
    (told : me ≠ 0 → (f.owner = me ↔ row "owner" = .ref me.toNat) ∧ (f.teamOwner = me ↔ inRole w row "teamOwner" me.toNat) ∧
      (f.role = 1 ↔ inRole w row "reader" me.toNat) ∧ (f.role = 2 ↔ inRole w row "editor" me.toNat)) :
    (∀ g, bookmark.mayRead w c row g = decide (me ≠ 0 ∧ ((f.owner = me ∨ f.role = 2) ∨ f.teamOwner = me ∨ f.role = 1))) ∧
      bookmark.mayEdit w c row "title" = decide (me ≠ 0 ∧ (f.owner = me ∨ f.role = 2)) := by
  by_cases z : me = 0
  · have : ∀ p : Nat → Prop, (∃ n, c.id = some n ∧ p n) ↔ False := by intro p; simp [who, person, z]
    constructor
    · intro g; rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [Table.mayRead, bookmark, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, has_field, has_role, this, z]; simp
    · rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [Table.mayEdit, bookmark, or_true, ite_true, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, has_field, has_role, this, z]; simp
  · have : ∀ p : Nat → Prop, (∃ n, c.id = some n ∧ p n) ↔ p me.toNat := by intro p; simp [who, person, z]
    obtain ⟨a, b, d, e⟩ := told z
    constructor
    · intro g; rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [Table.mayRead, bookmark, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, has_field, has_role, this, a, b, d, e]
      constructor
      · rintro (h | h | h | h) <;> simp [z, h]
      · rintro ⟨_, (h | h) | h | h⟩ <;> simp [h]
    · rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [Table.mayEdit, bookmark, or_true, ite_true, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, has_field, has_role, this, a, e]
      simp [z]

/-- The program in WebAssembly does what `updateBookmark` says, for everything stored, everyone who asks, every id and every title: it ends, never traps, gives the same answer and leaves the same behind. `w` is one moment, at which all that was read is true. For a save that comes later, `a_save_is_what_the_program_says_then` says the rest. This is about one call of `found` and one write that goes through. What `drive.ts` does when a save is turned away, gets lost or never comes back isn't in it. -/
theorem does_what_the_program_says {α : Type} {m : Module} (hm : Decoder.Wat.decode source = .ok m)
    {instance_ : ModuleInstance α} (h : instance_.module = m) (store : Store α)
    (w : World) (c : Caller) (input : Name → Val) (text : UInt32 → Val) (me id : UInt64) (newTitle : UInt32) (f : Facts)
    (who : c.id = person me) (which : input "id" = .ref id.toNat) (what : input "newTitle" = text newTitle)
    (promise : f.true_ w me id text) :
    ∃ d, Runs instance_ 0 store
        [.i32 f.url, .i32 f.role, .i64 f.teamOwner, .i64 f.owner, .i32 f.there, .i32 newTitle, .i64 id, .i64 me] (results d) ∧
      updateBookmark.serve bookmark w c input = some (carryOut w text d) := by
  obtain rfl : m = program := Except.ok.inj (hm.symm.trans program_is_source)
  refine ⟨_, found_runs h store _ _ _ _ _ _ _ _, ?_⟩
  have run : updateBookmark.serve bookmark w c input =
      match bookmark.look w c id.toNat ["id", "title", "url"] with
      | none => some (.notFound, w)
      | some r => (updateBookmark.serve bookmark w c input) := by
    cases found : bookmark.look w c id.toNat ["id", "title", "url"] with
    | some r => rfl
    | none => simp [Proc.serve, updateBookmark, Proc.run, Expr.eval, which, found, Env.set, Answer.eval]
  rw [run]
  unfold Facts.true_ at promise
  cases stored : w.rows id.toNat with
  | none =>
    simp only [stored] at promise
    have : bookmark.look w c id.toNat ["id", "title", "url"] = none := by simp [Table.look, Table.knows, Table.sees, stored]
    simp [this, decision, promise, carryOut]
  | some row =>
    simp only [stored] at promise
    obtain ⟨there, named, url, told⟩ := promise
    obtain ⟨reads, edits⟩ := rights who told
    by_cases may : me ≠ 0 ∧ ((f.owner = me ∨ f.role = 2) ∨ f.teamOwner = me ∨ f.role = 1)
    · have reads : ∀ g, bookmark.mayRead w c row g = true := fun g => (reads g).trans (decide_eq_true may)
      have sees : ∀ g, bookmark.sees w c id.toNat g = some (row g) := by intro g; simp [Table.sees, stored, reads]
      have knows : bookmark.knows w c id.toNat = true := by
        unfold Table.knows; rw [List.any_eq_true]; exact ⟨"title", by simp [bookmark], by simp [sees]⟩
      have found : bookmark.look w c id.toNat ["id", "title", "url"] =
          some { id := id.toNat, asked := fun g => if g ∈ ["id", "title", "url"] then some (row g) else none, sets := [] } := by
        simp [Table.look, knows, sees]
      have editsNew : ∀ v, bookmark.mayEdit w c (row.with [("title", v)]) "title" = bookmark.mayEdit w c row "title" := by
        intro v; simp [Table.mayEdit, bookmark, Who.has, Row.with, List.lookup]
      simp only [found]
      by_cases edit : f.owner = me ∨ f.role = 2
      · have edits : bookmark.mayEdit w c row "title" = true := edits.trans (decide_eq_true ⟨may.1, edit⟩)
        have : decision me id newTitle f.there f.owner f.teamOwner f.role f.url = (2, id, newTitle, f.url) := by
          simp [decision, may.1, there, edit]
        simp [this, carryOut, Proc.serve, updateBookmark, Proc.run, Expr.eval, which, found, Env.set, Answer.eval, evalSets, getAll, Found.get,
          List.lookup, Table.allows, stored, editsNew, edits, what, url, named]
      · have edits : bookmark.mayEdit w c row "title" = false := edits.trans (decide_eq_false fun h => edit h.2)
        have : decision me id newTitle f.there f.owner f.teamOwner f.role f.url = (1, 0, 0, 0) := by
          unfold decision; rw [ite_eq_right (not_or.mpr ⟨may.1, there⟩), ite_eq_right edit, ite_eq_left (may.2.resolve_left edit)]
        simp [this, carryOut, Proc.serve, updateBookmark, Proc.run, Expr.eval, which, found, Env.set, Answer.eval, evalSets, getAll, Found.get,
          List.lookup, Table.allows, stored, editsNew, edits]
    · have reads : ∀ g, bookmark.mayRead w c row g = false := fun g => (reads g).trans (decide_eq_false may)
      have : bookmark.look w c id.toNat ["id", "title", "url"] = none := by simp [Table.look, Table.knows, Table.sees, stored, reads]
      have : decision me id newTitle f.there f.owner f.teamOwner f.role f.url = (0, 0, 0, 0) := by
        unfold decision
        by_cases z : me = 0
        · rw [ite_eq_left (.inl z)]
        · have none := fun h => may ⟨z, h⟩
          rw [ite_eq_right (not_or.mpr ⟨z, there⟩), ite_eq_right fun h => none (.inl h), ite_eq_right fun h => none (.inr h)]
      simp only [*]; simp [carryOut]

/-- The promise of the hook for `save`, about what is stored at the moment it writes: the row still has the url that was read, and who asks may change its title. It says nothing about why they may. The reason can be another one than when it was read. -/
structure StillSo (w : World) (c : Caller) (id : UInt64) (url : Val) : Prop where
  row : ∃ row, w.rows id.toNat = some row ∧ row "id" = .ref id.toNat ∧ row "url" = url ∧ bookmark.mayEdit w c row "title" = true

/-- When the core says to save, and the hook does because all of this is still so, then the program itself, run at that very moment, gives the same answer and leaves the same behind. What was read before the save, and what happened in between, doesn't matter any more. -/
theorem a_save_is_what_the_program_says_then {w : World} {c : Caller} {input : Name → Val} {text : UInt32 → Val} {me id : UInt64} {newTitle : UInt32} {f : Facts}
    (which : input "id" = .ref id.toNat) (what : input "newTitle" = text newTitle)
    (saves : (decision me id newTitle f.there f.owner f.teamOwner f.role f.url).1 = 2) (still : StillSo w c id (text f.url)) :
    updateBookmark.serve bookmark w c input = some (carryOut w text (decision me id newTitle f.there f.owner f.teamOwner f.role f.url)) := by
  obtain ⟨row, stored, named, url, edits⟩ := still
  have decided : decision me id newTitle f.there f.owner f.teamOwner f.role f.url = (2, id, newTitle, f.url) := by
    unfold decision at saves ⊢; split_ifs at saves ⊢ <;> simp_all
  -- Whoever may change the title may read all of it.
  have reads : ∀ g, bookmark.mayRead w c row g = true := by
    intro g
    simp only [Table.mayEdit, bookmark, or_true, ite_true, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at edits
    simp only [Table.mayRead, bookmark, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
    rcases edits with h | h <;> simp [h]
  have sees : ∀ g, bookmark.sees w c id.toNat g = some (row g) := by intro g; simp [Table.sees, stored, reads]
  have knows : bookmark.knows w c id.toNat = true := by
    unfold Table.knows; rw [List.any_eq_true]; exact ⟨"title", by simp [bookmark], by simp [sees]⟩
  have found : bookmark.look w c id.toNat ["id", "title", "url"] =
      some { id := id.toNat, asked := fun g => if g ∈ ["id", "title", "url"] then some (row g) else none, sets := [] } := by
    simp [Table.look, knows, sees]
  have editsNew : ∀ v, bookmark.mayEdit w c (row.with [("title", v)]) "title" = bookmark.mayEdit w c row "title" := by
    intro v; simp [Table.mayEdit, bookmark, Who.has, Row.with, List.lookup]
  simp [decided, carryOut, Proc.serve, updateBookmark, Proc.run, Expr.eval, which, found, Env.set, Answer.eval, evalSets, getAll, Found.get,
    List.lookup, Table.allows, stored, editsNew, edits, what, url, named]

/-- It can still be so for another reason: Ana was an editor when it was read, and at the save she owns the bookmark, which has left the team. -/
example : StillSo { world with rows := fun n => if n = article then some (stored.with [("owner", .ref ana), ("team", .nothing)]) else none }
    { id := some ana, is := fun _ => false } 20 (.text "https://a.example") where
  row := ⟨stored.with [("owner", .ref ana), ("team", .nothing)], by simp [article], by simp [Row.with, stored, article, List.lookup], by simp [Row.with, stored, List.lookup],
    by simp [Table.mayEdit, bookmark, Who.has, Row.with, List.lookup]⟩

/-- The promise can be kept: for Ana, who edits, in the store from docs/tests.md, these are the facts. So the theorem isn't about nothing. -/
example : Facts.true_ { there := 1, owner := 1, teamOwner := 4, role := 2, url := 1 } world 2 20
    (fun n => if n = 1 then .text "https://a.example" else .text "New") := by
  simp [Facts.true_, world, article, stored, inRole, mia, ana, ben, cleo, design]

/-- After a `save`: answer when it is stored, start again when something had changed, fail when that was the third time, and say that it isn't known otherwise. This is about one call. That the loop in `drive.ts` counts right is tested, not proven. -/
theorem starts_again_or_ends {α : Type} {m : Module} (hm : Decoder.Wat.decode source = .ok m)
    {instance_ : ModuleInstance α} (h : instance_.module = m) (store : Store α) (outcome tries : UInt32) :
    Runs instance_ 1 store [.i32 tries, .i32 outcome]
      [.i32 (if outcome = 0 then 0 else if outcome = 1 ∧ tries < 3 then 1 else if outcome = 1 then 2 else 3)] := by
  obtain rfl : m = program := Except.ok.inj (hm.symm.trans program_is_source)
  exact saved_runs h store outcome tries

end Core
