import Engine.Pairs

/-! Comparing two texts, and putting two texts or two lists together, give what the calculation says they do. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places truth nothing)

variable {α : Type} (base : MachineStore α)

/-- What the number of a text says: so many letters at this place, or `Nothing`. -/
def Spells (m : Mem) (r : Area) (v : UInt64) (n p : Nat) : Prop := v = slice n p ∧ (n = 2 ^ 31 ∧ p = 0 ∨ r.has p (p + 4 * n))

theorem same_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [22]) {n k x y : Nat}
    (sa : Spells s.mem (g.area s) (at64 s.mem (s.top - 16)) n x) (sb : Spells s.mem (g.area s) (at64 s.mem (s.top - 8)) k y) (one_ : ¬ (n = 2 ^ 31 ∧ k = 2 ^ 31))
    (v : UInt64) (yes : n = k ∧ Alike s.mem n x y → v = 1) (no : ¬ (n = k ∧ Alike s.mem n x y) → v = 0) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (.number v)) := by
  have left := f.left; have small := f.small; have low := f.low; have heap := f.heap; have front := f.front
  have short : ∀ {n p : Nat}, (g.area s).has p (p + 4 * n) → p + 4 * n ≤ 2 ^ 31 ∧ p + 4 * n ≤ s.mem.pages * 65536 ∧ (p + 4 * n ≤ s.top - 16 ∨ s.heap ≤ p) := fun h => by
    have := f.lies h
    refine ⟨this.1, this.2, ?_⟩
    unfold Area.has Ground.area at h; dsimp only at h; omega
  have bounds : n ≤ 2 ^ 31 ∧ k ≤ 2 ^ 31 ∧ x ≤ 2 ^ 31 ∧ y ≤ 2 ^ 31 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases sa.2 with ⟨h, _⟩ | h <;> first | omega | (have := (short h).1; omega)
    · rcases sb.2 with ⟨h, _⟩ | h <;> first | omega | (have := (short h).1; omega)
    · rcases sa.2 with ⟨_, h⟩ | h <;> first | omega | (have := (short h).1; omega)
    · rcases sb.2 with ⟨_, h⟩ | h <;> first | omega | (have := (short h).1; omega)
  refine starts base f code fun good => ?_
  have fits : s.top + 8 ≤ s.heap := good.fits
  have r := same_step base { s with next := s.next + 4, left := s.left - 1 } j good (show 16 ≤ s.top by omega) (show s.left - 1 < 2 ^ 32 by omega) sa.1 sb.1 (by omega) (by omega)
    (fun e => by
      have hx : (g.area s).has x (x + 4 * n) := by
        rcases sa.2 with ⟨h, _⟩ | h
        · rcases sb.2 with ⟨h', _⟩ | h'
          · exact absurd ⟨h, h'⟩ one_
          · have := (short h').1; omega
        · exact h
      have hy : (g.area s).has y (y + 4 * k) := by
        rcases sb.2 with ⟨h, _⟩ | h
        · rcases sa.2 with ⟨h', _⟩ | h'
          · exact absurd ⟨h', h⟩ one_
          · have := (short h').1; omega
        · exact h
      have a := short hx; have b := short hy
      exact ⟨by omega, ⟨a.2.1, b.2.1⟩, by dsimp only; omega, by dsimp only; omega⟩) v yes no
  rcases r with ⟨m, r⟩ | ⟨j', left', less, r⟩
  · exact .stop base r
  · have less : left' ≤ s.left - 1 := less
    exact .now base r (folds f some_ v (show left' < 2 ^ 32 by omega) fits)

/-- Two texts or two lists were copied one behind the other. What it says of the two copies is enough for both. -/
theorem join_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) {wide : Nat} (code : At g s.next [23, wide]) {n k x y : Nat}
    (sa : at64 s.mem (s.top - 16) = slice n x) (sb : at64 s.mem (s.top - 8) = slice k y) (sn : n < 2 ^ 31) (sk : k < 2 ^ 31)
    (la : (g.area s).has x (x + 4 * (wide * n))) (lb : (g.area s).has y (y + 4 * (wide * k))) :
    Ends base (head base s j) (fun t => t.next = s.next + 8 ∧ t.top = s.top - 16 + 8 ∧ Did g 0 (s.top - 16) s t ∧ ∃ p, at64 t.mem (s.top - 16) = slice (n + k) p ∧
      p + 4 * (wide * n) + 4 * (wide * k) ≤ 2 ^ 31 ∧ (g.area t).has p (p + 4 * (wide * n) + 4 * (wide * k)) ∧ Moved s.mem t.mem x p (4 * (wide * n)) ∧ Moved s.mem t.mem y (p + 4 * (wide * n)) (4 * (wide * k))) := by
  have left := f.left; have small := f.small; have low := f.low; have heap := f.heap; have front := f.front; have even := f.even
  have a := f.lies la; have b := f.lies lb
  refine starts base f code fun good => ?_
  have fits : s.top + 8 ≤ s.heap := good.fits
  have more := code.behind
  obtain ⟨j', r⟩ := join_step base { s with next := s.next + 4, left := s.left - 1 } j good (show 16 ≤ s.top by omega) (f.code more) (show at32 s.mem (s.next + 4) = .ofNat wide from more.word f) sa sb (by omega)
    (by omega) (by omega) a.2 b.2
  generalize hp : wide * n = p at *
  generalize hq : wide * k = q at *
  by_cases full : s.heap < s.top + 4 * (p + q)
  · exact .stop base (r.trans (Reaches.of_eq (ite_eq_left full)))
  · have r := r.trans (Reaches.of_eq (ite_eq_right full))
    refine .now base r ?_
    have to_ : joinAt s.heap (p + q) + 4 * p + 4 * q ≤ s.heap ∧ s.top - 8 ≤ joinAt s.heap (p + q) := by unfold joinAt; omega
    have apart : ∀ {z c}, (g.area s).has z (z + 4 * c) → z + 4 * c ≤ joinAt s.heap (p + q) ∨ s.heap ≤ z := fun h => by
      unfold Area.has Ground.area at h; dsimp only at h; omega
    obtain ⟨before, behind, one, two⟩ := joined (m := s.mem) to_.1 (by omega) (apart la) (apart lb) a.1 b.1
    obtain ⟨did, put⟩ := puts (t := joins { s with next := s.next + 4, left := s.left - 1 } p q x y n k) f (place := s.top - 16) (v := slice (n + k) (joinAt s.heap (p + q)))
      (show s.left - 1 < 2 ^ 32 by omega) rfl (show s.top - 8 = _ by omega) (show joinAt s.heap (p + q) ≤ s.heap by omega) rfl (by rw [copies32_pages, copies32_pages]) (by omega)
      (show s.top - 16 + 8 ≤ joinAt s.heap (p + q) by omega) (by omega) before (behind _)
    have keeps : Same (copies32 q (copies32 p s.mem x (joinAt s.heap (p + q))) y (joinAt s.heap (p + q) + 4 * p)) (joins { s with next := s.next + 4, left := s.left - 1 } p q x y n k).mem (joinAt s.heap (p + q)) (2 ^ 31) :=
      write64_same _ (a := s.top - 16) (by omega) _ (.inr (by omega))
    refine ⟨rfl, show s.top - 8 = _ by omega, did, joinAt s.heap (p + q), put, by omega, .inr ⟨le_refl _, show _ ≤ g.end_ by omega⟩, fun i l => ?_, fun i l => ?_⟩
    · exact (keeps _ (by omega) (by omega)).trans (one i l)
    · exact (keeps _ (by omega) (by omega)).trans (two i l)

end Engine
