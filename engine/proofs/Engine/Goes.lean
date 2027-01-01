import Engine.Digits
import Engine.Divides
import Engine.Joins
import Engine.Means
import Engine.Stands
import Engine.Texts

/-! From one step to the next: what holds between two steps, and what each step leaves as it was. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places)

variable {α : Type} (base : MachineStore α)

/-- What never changes while it runs: the file, and how far what stood there before the stack and what is kept go. -/
structure Ground where
  words : List Nat
  front : Nat
  end_ : Nat

structure Fine (g : Ground) (s : Now) : Prop where
  low : s.frame ≤ s.top
  fits : s.top ≤ s.heap
  left : s.left < 2 ^ 32
  front : g.front ≤ s.frame
  file : 4 * g.words.length ≤ g.front
  heap : s.heap ≤ g.end_
  inside : g.end_ ≤ s.mem.pages * 65536
  small : g.end_ ≤ 2 ^ 31
  even : s.frame % 8 = 0 ∧ s.top % 8 = 0
  holds : Has s.mem 0 (numbers g.words)

def Ground.area (g : Ground) (s : Now) : Area := ⟨g.front, s.heap, g.end_⟩

/-- From `s` to `t` the stack stayed as it was between the first `n` names and `level`, and so did everything in front of the names and all that was kept. -/
structure Did (g : Ground) (n level : Nat) (s t : Now) : Prop where
  fine : Fine g t
  frame : t.frame = s.frame
  heap : t.heap ≤ s.heap
  before : Same s.mem t.mem 0 s.frame
  between : Same s.mem t.mem (s.frame + 8 * n) level
  behind : Same s.mem t.mem s.heap g.end_

theorem Did.still {g : Ground} {n level : Nat} {s t : Now} (f : Fine g s) (d : Did g n level s t) : Still s.mem t.mem (g.area s) (g.area t) where
  front := rfl
  end_ := rfl
  heap := d.heap
  small := by have := f.small; have := f.front; have := f.low; have := f.fits; have := f.heap; exact ⟨by dsimp only [Ground.area]; omega, by dsimp only [Ground.area]; omega⟩
  before := d.before.within (le_refl _) f.front
  behind := d.behind

theorem Did.refl {g : Ground} {s : Now} (f : Fine g s) (n level : Nat) : Did g n level s s := ⟨f, rfl, le_refl _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Did.trans {g : Ground} {n level level' : Nat} {s t u : Now} (a : Did g n level s t) (b : Did g n level' t u) (h : level ≤ level') : Did g n level s u where
  fine := b.fine
  frame := b.frame.trans a.frame
  heap := b.heap.trans a.heap
  before := a.before.trans (a.frame ▸ b.before)
  between := a.between.trans ((a.frame ▸ b.between).within (le_refl _) h)
  behind := a.behind.trans (b.behind.within a.heap (le_refl _))

theorem Did.weak {g : Ground} {n level level' : Nat} {s t : Now} (a : Did g n level s t) (h : level' ≤ level) : Did g n level' s t :=
  { a with between := a.between.within (le_refl _) h }

/-- What leaves the names alone too. -/
theorem Did.names {g : Ground} {level : Nat} {s t : Now} (d : Did g 0 level s t) (n : Nat) : Did g n level s t :=
  { d with between := d.between.within (by omega) (le_refl _) }

theorem Did.held {g : Ground} {level : Nat} {s t : Now} {p : Places} (f : Fine g s) (d : Did g 0 level s t) (ours : s.frame + 8 * p.length ≤ level) (few : level < 2 ^ 32)
    (h : Held s.mem (g.area s) s.frame p) : Held t.mem (g.area t) t.frame p := by
  rw [d.frame]
  exact h.still (d.still f) (by omega) (d.between.within (by omega) ours)

/-- It gives up, or it comes to the next step with this being so. -/
def Ends (c : Config α) (so : Now → Prop) : Prop := (∃ m, Reaches c (gaveUp base m)) ∨ ∃ t j, Reaches c (head base t j) ∧ so t

theorem Ends.now {c : Config α} {so : Now → Prop} {t : Now} {j : Junk} (r : Reaches c (head base t j)) (is : so t) : Ends base c so := .inr ⟨t, j, r, is⟩

theorem Ends.stop {c : Config α} {so : Now → Prop} {m : Mem} (r : Reaches c (gaveUp base m)) : Ends base c so := .inl ⟨m, r⟩

theorem Ends.then {c : Config α} {so then_ : Now → Prop} (a : Ends base c so) (b : ∀ t j, so t → Ends base (head base t j) then_) : Ends base c then_ := by
  rcases a with a | ⟨t, j, r, is⟩
  · exact .inl a
  · rcases b t j is with ⟨m, r'⟩ | ⟨u, k, r', is'⟩
    · exact .inl ⟨m, r.trans r'⟩
    · exact .inr ⟨u, k, r.trans r', is'⟩

theorem Ends.weaken {c : Config α} {so then_ : Now → Prop} (a : Ends base c so) (b : ∀ t, so t → then_ t) : Ends base c then_ :=
  a.then base fun t _ is => .now base ⟨_, .refl _⟩ (b t is)

/-- This code stands in the file from byte `a` on. -/
def At (g : Ground) (a : Nat) (code : List Nat) : Prop := ∃ front behind, g.words = front ++ code ++ behind ∧ a = 4 * front.length

theorem At.append {g : Ground} {a : Nat} {one two : List Nat} (h : At g a (one ++ two)) : At g a one ∧ At g (a + 4 * one.length) two := by
  obtain ⟨x, y, is, at_⟩ := h
  exact ⟨⟨x, two ++ y, by simp [is], at_⟩, ⟨x ++ one, y, by simp [is], by rw [List.length_append]; omega⟩⟩

theorem At.behind {g : Ground} {a w : Nat} {more : List Nat} (h : At g a (w :: more)) : At g (a + 4) more := (At.append (one := [w]) h).2

theorem At.fits {g : Ground} {a : Nat} {code : List Nat} (h : At g a code) : a + 4 * code.length ≤ 4 * g.words.length := by
  obtain ⟨x, y, is, rfl⟩ := h; rw [is]; simp; omega

theorem At.word {g : Ground} {a w : Nat} {more : List Nat} (h : At g a (w :: more)) {s : Now} (f : Fine g s) : at32 s.mem a = .ofNat w := by
  obtain ⟨x, y, is, rfl⟩ := h
  have := f.holds
  rw [is, numbers, List.map_append, List.map_append, Has.append, Has.append] at this
  have := this.1.2
  simp only [List.map_cons, List.length_map, Nat.zero_add, Has] at this
  exact this.2.2.1

/-- A step begins: it gives up, or there is room for one more value and it finds which step it is. -/
theorem begins_ {g : Ground} {s : Now} {j : Junk} (f : Fine g s) {k : Nat} {more : List Nat} (h : At g s.next (k :: more)) :
    Reaches (head base s j) (gaveUp base s.mem) ∨
      Now.Good { s with next := s.next + 4, left := s.left - 1 } ∧ Reaches (head base s j) (within base { s with next := s.next + 4, left := s.left - 1 } { j with op := .ofNat k } dispatch) := by
  have fits := h.fits
  have := f.small; have := f.front; have := f.low; have := f.fits; have := f.heap; have := f.file; have inside := f.inside
  rw [List.length_cons] at fits
  have r := readies base s j (by omega) (by omega) f.left (by omega) (by omega) dispatch
  rw [← workBody_is] at r
  by_cases stop : s.left = 0 ∨ s.heap < s.top + 8
  · rw [ite_eq_left stop] at r
    exact .inl r
  · rw [ite_eq_right stop, h.word f] at r
    exact .inr ⟨⟨f.low, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, r⟩

theorem starts {g : Ground} {s : Now} {j : Junk} {so : Now → Prop} (f : Fine g s) {k : Nat} {more : List Nat} (h : At g s.next (k :: more))
    (goes : Now.Good { s with next := s.next + 4, left := s.left - 1 } → Ends base (within base { s with next := s.next + 4, left := s.left - 1 } { j with op := .ofNat k } dispatch) so) :
    Ends base (head base s j) so := by
  rcases begins_ base f h with r | ⟨good, r⟩
  · exact .stop base r
  · rcases goes good with ⟨m, r'⟩ | ⟨t, k, r', is⟩
    · exact .inl ⟨m, r.trans r'⟩
    · exact .inr ⟨t, k, r.trans r', is⟩

theorem Fine.code {g : Ground} {s : Now} (f : Fine g s) {a : Nat} {code : List Nat} (h : At g a code) : a + 4 * code.length < 2 ^ 32 ∧ a + 4 * code.length ≤ s.mem.pages * 65536 := by
  have := h.fits; have := f.small; have := f.front; have := f.low; have := f.fits; have := f.heap; have := f.file; have := f.inside
  omega

theorem holds_same {m n : Mem} : ∀ {l : List UInt32} {a : Nat}, n.pages = m.pages → Same m n a (a + 4 * l.length) → Has m a l → Has n a l
  | [], _, _, _, _ => by rw [Has]; trivial
  | w :: more, a, pages, same, h => by
    rw [Has] at *
    rw [List.length_cons] at same
    refine ⟨h.1, pages ▸ h.2.1, ?_, holds_same pages (same.within (by omega) (by omega)) h.2.2.2⟩
    exact ((same.within (le_refl _) (by omega)).at32 (by omega)).trans h.2.2.1

/-- The file still stands when nothing in front of the names was changed. -/
theorem Fine.file_holds {g : Ground} {s : Now} (f : Fine g s) {n : Mem} (pages : n.pages = s.mem.pages) (same : Same s.mem n 0 s.frame) : Has n 0 (numbers g.words) :=
  holds_same pages (same.within (le_refl _) (by rw [numbers, List.length_map]; have := f.file; have := f.front; omega)) f.holds

/-- What was written at `place` and into the room behind everything that is kept, with the end of the stack right behind `place`. -/
theorem puts {g : Ground} {s t : Now} (f : Fine g s) {m : Mem} {place : Nat} {v : UInt64} (l : t.left < 2 ^ 32) (frame : t.frame = s.frame) (top : t.top = place + 8)
    (heap : t.heap ≤ s.heap) (mem : t.mem = m.write64 (.ofNat place) v) (pages : m.pages = s.mem.pages) (low : s.frame ≤ place) (fits : place + 8 ≤ t.heap) (even : place % 8 = 0)
    (before : Same s.mem m 0 t.heap) (behind : Same s.mem m s.heap g.end_) : Did g 0 place s t ∧ at64 t.mem place = v := by
  have small := f.small; have inHeap := f.heap
  have writes : ∀ {low high}, high ≤ place ∨ place + 8 ≤ low → Same m t.mem low high := fun h => mem ▸ write64_same _ (by omega) _ h
  have first : Same s.mem t.mem 0 s.frame := (before.within (le_refl _) (by omega)).trans (writes (.inl low))
  refine ⟨⟨⟨by omega, by omega, l, by have := f.front; omega, f.file, by omega, by rw [mem]; simp only [write64_pages]; rw [pages]; exact f.inside, small, ⟨by rw [frame]; exact f.even.1, by omega⟩,
      f.file_holds (by rw [mem]; exact pages) first⟩,
    frame, heap, first, (before.within (by omega) (by omega)).trans (writes (.inl (le_refl _))), behind.trans (writes (.inr (by omega)))⟩, by rw [mem]; exact at64_write64 ..⟩

/-- A step leaves this value at `place`, where the stack now ends, and goes on at `next`. -/
structure Gives (g : Ground) (n : Nat) (s : Now) (next place : Nat) (w : Worth) (t : Now) : Prop where
  next : t.next = next
  top : t.top = place + 8
  did : Did g n place s t
  is : Stands t.mem (g.area t) w (at64 t.mem place)

theorem ofNat_back (v : UInt64) : UInt64.ofNat v.toNat = v := UInt64.ofNat_toNat

end Engine
