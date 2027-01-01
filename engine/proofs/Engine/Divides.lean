import Engine.Twos

/-! Dividing, which gives up on zero, and the first ones of a text or a list. -/

namespace Engine
open Wasm Wasm.SmallStep

variable {α : Type} (base : MachineStore α)

theorem not_zero {v : UInt64} (h : v ≠ 0) : (if v = 0 then (1 : UInt32) else 0) = 0 := ite_eq_right h

theorem div_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) (zero : s.two ≠ 0) (fits_ : s.two = 0xFFFFFFFFFFFFFFFF → s.one ≠ 0x8000000000000000) :
    ∃ j', Reaches (within base s { j with op := 17 } dispatch)
      (head base (fold s (Int64.ofInt (Int.tdiv s.one.toInt64.toInt s.two.toInt64.toInt)).toUInt64) j') := by
  refine ⟨{ j with op := 17, a := s.one, b := s.two }, ?_⟩
  unfold dispatch
  finds2 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within divStep
  dsimp only
  walks
  refine Reaches.head (Step.iff (ite_eq_right (by rw [not_zero zero]; decide)).symm) ?_
  walks
  refine Reaches.head (Step.divSI64 zero fits_) ?_
  rw [eight_off (by omega)]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)

theorem mod_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) (zero : s.two ≠ 0) :
    ∃ j', Reaches (within base s { j with op := 18 } dispatch)
      (head base (fold s (Int64.ofInt (Int.tmod s.one.toInt64.toInt s.two.toInt64.toInt)).toUInt64) j') := by
  refine ⟨{ j with op := 18, a := s.one, b := s.two }, ?_⟩
  unfold dispatch
  finds2 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within modStep
  dsimp only
  walks
  refine Reaches.head (Step.iff (ite_eq_right (by rw [not_zero zero]; decide)).symm) ?_
  walks
  refine Reaches.head (Step.remSI64 zero) ?_
  rw [eight_off (by omega)]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)

/-- No more than so many from the front. What is shorter stays whole. -/
theorem first_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) :
    ∃ j', Reaches (within base s { j with op := 21 } dispatch)
      (head base (if s.two.toInt64 < (s.one >>> (32 % 64)).toInt64 then fold s (s.two <<< (32 % 64) ||| s.one.toUInt32.toUInt64) else { s with top := s.top - 8 }) j') := by
  refine ⟨{ j with op := 21, a := s.one, b := s.two }, ?_⟩
  unfold dispatch
  finds2 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within firstStep
  dsimp only
  walks
  by_cases less : s.two.toInt64 < (s.one >>> (32 % 64)).toInt64
  · refine Reaches.head (Step.iff (ite_eq_left (by rw [ite_eq_left less]; decide)).symm) ?_
    walks
    rw [eight_off (by omega)]
    stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
    walks
    refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
    rw [ite_eq_left less]
    rfl
  · refine Reaches.head (Step.iff (ite_eq_right (by rw [ite_eq_right less]; decide)).symm) ?_
    walks
    refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
    rw [ite_eq_right less]
    rfl

end Engine
