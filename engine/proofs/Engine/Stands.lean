import Engine.Calls
import Engine.Moves
import Roleplay.Worth

/-! How a value stands in the memory, and that it still does when nothing there was changed. -/

namespace Engine
open Wasm
open Roleplay.File (Worth Places)

/-- Where a text or a list may lie: in front of the stack, or behind it, where things are kept. -/
structure Area where
  front : Nat
  heap : Nat
  end_ : Nat

def Area.has (r : Area) (low high : Nat) : Prop := high ≤ r.front ∨ r.heap ≤ low ∧ high ≤ r.end_

mutual
def Stands (m : Mem) (r : Area) : Worth → UInt64 → Prop
  | .number b, x => x = b
  | .text l, x => ∃ p, x = slice l.length p ∧ r.has p (p + 4 * l.length) ∧ ∀ i (h : i < l.length), at32 m (p + 4 * i) = l[i]
  | .list l, x => ∃ p, x = slice l.length p ∧ r.has p (p + 8 * l.length) ∧ AllStand m r l p
/-- One behind the other from there on. -/
def AllStand (m : Mem) (r : Area) : List Worth → Nat → Prop
  | [], _ => True
  | w :: more, p => Stands m r w (at64 m p) ∧ AllStand m r more (p + 8)
end

theorem allStand_iff {m : Mem} {r : Area} : ∀ {l : List Worth} {p : Nat}, AllStand m r l p ↔ ∀ i (h : i < l.length), Stands m r l[i] (at64 m (p + 8 * i)) := by
  intro l
  induction l with
  | nil => intro p; simp [AllStand]
  | cons w more ih =>
    intro p
    rw [AllStand, ih]
    constructor
    · rintro ⟨a, b⟩ i h
      cases i with
      | zero => simpa using a
      | succ i => have := b i (by simpa using h); rw [show p + 8 + 8 * i = p + 8 * (i + 1) by omega] at this; simpa using this
    · intro h
      refine ⟨h 0 (by simp), fun i l => ?_⟩
      have := h (i + 1) (by simpa using l); rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega] at this; simpa using this

/-- What the memory kept: everything a value may lie in. More may have been put in front of what was kept there. -/
structure Still (m n : Mem) (r q : Area) : Prop where
  front : q.front = r.front
  end_ : q.end_ = r.end_
  heap : q.heap ≤ r.heap
  small : r.front < 2 ^ 32 ∧ r.end_ < 2 ^ 32
  before : Same m n 0 r.front
  behind : Same m n r.heap r.end_

theorem Still.same {m n : Mem} {r q : Area} (s : Still m n r q) {low high : Nat} (h : r.has low high) : Same m n low high := by
  rcases h with h | ⟨h, k⟩
  · exact s.before.within (by omega) h
  · exact s.behind.within h k

theorem Still.has {m n : Mem} {r q : Area} (s : Still m n r q) {low high : Nat} (h : r.has low high) : q.has low high := by
  have := s.heap; have := s.front; have := s.end_
  unfold Area.has at *; omega

theorem Area.small {r : Area} (s : r.front < 2 ^ 32 ∧ r.end_ < 2 ^ 32) {low high : Nat} (h : r.has low high) : high < 2 ^ 32 := by
  unfold Area.has at h; omega

mutual
theorem Stands.still {m n : Mem} {r q : Area} (s : Still m n r q) : ∀ {w : Worth} {x : UInt64}, Stands m r w x → Stands n q w x
  | .number b, x, h => by rw [Stands] at *; exact h
  | .text l, x, h => by
    rw [Stands] at *
    obtain ⟨p, is, lies, letters⟩ := h
    have := Area.small s.small lies
    exact ⟨p, is, s.has lies, fun i k => (((s.same lies).within (by omega) (by omega)).at32 (by omega)).trans (letters i k)⟩
  | .list l, x, h => by
    rw [Stands] at *
    obtain ⟨p, is, lies, items⟩ := h
    have := Area.small s.small lies
    exact ⟨p, is, s.has lies, AllStand.still s this (s.same lies) items⟩
theorem AllStand.still {m n : Mem} {r q : Area} (s : Still m n r q) : ∀ {l : List Worth} {p : Nat}, p + 8 * l.length < 2 ^ 32 → Same m n p (p + 8 * l.length) → AllStand m r l p → AllStand n q l p
  | [], _, _, _, _ => by rw [AllStand]; trivial
  | w :: more, p, few, same, h => by
    rw [AllStand] at *
    rw [List.length_cons] at few same
    refine ⟨?_, AllStand.still s (by omega) (same.within (by omega) (by omega)) h.2⟩
    rw [(same.within (le_refl _) (by omega)).at64 (by omega)]
    exact Stands.still s h.1
end

/-- The items of a list stand where they were copied to. -/
theorem AllStand.moved {m n : Mem} {r q : Area} (s : Still m n r q) {l : List Worth} {from_ to_ : Nat} (sf : from_ + 8 * l.length < 2 ^ 32) (st : to_ + 8 * l.length < 2 ^ 32)
    (moved : Moved m n from_ to_ (8 * l.length)) (h : AllStand m r l from_) : AllStand n q l to_ := by
  rw [allStand_iff] at *
  intro i k
  rw [(moved.part (8 * i) 8 (by omega)).at64 (by omega) (by omega)]
  exact (h i k).still s

theorem AllStand.append {m : Mem} {r : Area} {k l : List Worth} {p : Nat} (a : AllStand m r k p) (b : AllStand m r l (p + 8 * k.length)) : AllStand m r (k ++ l) p := by
  rw [allStand_iff] at *
  intro i h
  by_cases early : i < k.length
  · rw [List.getElem_append_left early]; exact a i early
  · rw [List.getElem_append_right (by omega)]
    have := b (i - k.length) (by rw [List.length_append] at h; omega)
    rwa [show p + 8 * k.length + 8 * (i - k.length) = p + 8 * i by omega] at this

theorem AllStand.take {m : Mem} {r : Area} {l : List Worth} {p : Nat} (k : Nat) (h : AllStand m r l p) : AllStand m r (l.take k) p := by
  rw [allStand_iff] at *
  intro i few
  rw [List.getElem_take]
  exact h i (by rw [List.length_take] at few; omega)

/-- Every name that has a value has it at its place. -/
def Held (m : Mem) (r : Area) (frame : Nat) (p : Places) : Prop := ∀ i w, p.worth i = some w → Stands m r w (at64 m (frame + 8 * i))

theorem worth_within {p : Places} {i : Nat} {w : Worth} (h : p.worth i = some w) : i < p.length := by
  unfold Places.worth at h
  by_contra far
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

theorem Held.still {m n : Mem} {r q : Area} (s : Still m n r q) {frame : Nat} {p : Places} (small : frame + 8 * p.length < 2 ^ 32)
    (same : Same m n frame (frame + 8 * p.length)) (h : Held m r frame p) : Held n q frame p := by
  intro i w is
  have := worth_within is
  rw [(same.within (by omega) (by omega)).at64 (by omega)]
  exact (h i w is).still s

theorem put_is {p q : Places} {i : Nat} {w : Worth} (h : p.put i w = some q) : i < p.length ∧ q = p.set i (some w) := by
  unfold Places.put at h; split at h
  · exact ⟨‹_›, (Option.some.inj h).symm⟩
  · cases h

theorem put_length {p q : Places} {i : Nat} {w : Worth} (h : p.put i w = some q) : q.length = p.length := by rw [(put_is h).2, List.length_set]

/-- A name gets a value, and the others keep theirs. -/
theorem Held.put {m n : Mem} {r q : Area} (s : Still m n r q) {frame : Nat} {p p' : Places} {i : Nat} {w : Worth} (small : frame + 8 * p.length < 2 ^ 32)
    (before : Same m n frame (frame + 8 * i)) (behind : Same m n (frame + 8 * i + 8) (frame + 8 * p.length)) (is : Stands n q w (at64 n (frame + 8 * i)))
    (h : Held m r frame p) (did : p.put i w = some p') : Held n q frame p' := by
  obtain ⟨few, rfl⟩ := put_is did
  intro k v has
  have near := worth_within has
  rw [List.length_set] at near
  by_cases this_ : k = i
  · subst this_
    simp [Places.worth, few] at has
    exact has ▸ is
  · have old : p.worth k = some v := by rw [← has]; simp [Places.worth, List.getElem?_set_ne (Ne.symm this_)]
    rcases lt_or_gt_of_ne this_ with l | g
    · rw [(before.within (by omega) (by omega)).at64 (by omega)]; exact (h k v old).still s
    · rw [(behind.within (by omega) (by omega)).at64 (by omega)]; exact (h k v old).still s

end Engine
