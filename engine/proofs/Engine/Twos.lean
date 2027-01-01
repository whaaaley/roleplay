import Engine.Ones

/-! The steps that work on the two values on top of the stack. -/

namespace Engine
open Wasm Wasm.SmallStep

variable {α : Type} (base : MachineStore α)

/-- Two values are read before all steps from the fourteenth on. The stack gets one shorter here. -/
theorem takes_two (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) (rest : Wasm.Program) :
    Reaches (within base s j (takesTwo ++ rest))
      (within base { s with top := s.top - 8 } { j with a := at64 s.mem (s.top - 16), b := j.a } rest) := by
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within takesTwo
  dsimp only
  simp only [List.cons_append, List.nil_append]
  walks
  rw [eight_off (by omega), eight_off (by omega)]
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  exact ⟨_, .refl _⟩

/-- Finds a step behind the place where two values are read. -/
macro "finds2" good:term:max some_:term:max : tactic => `(tactic| (
  repeat refine Reaches.trans (skips _ _ _ _ _ _ (by dsimp only; decide)) ?_
  refine Reaches.trans (takes_one _ _ _ $good (le_trans (by decide) $some_) _) ?_
  repeat refine Reaches.trans (skips _ _ _ _ _ _ (by dsimp only; decide)) ?_
  refine Reaches.trans (takes_two _ _ _ $good $some_ _) ?_
  repeat refine Reaches.trans (skips _ _ _ _ _ _ (by dsimp only; decide)) ?_
  refine Reaches.trans (enters _ _ _ _ _ _ rfl) ?_))

/-- One value takes the place of two. -/
def fold (s : Now) (v : UInt64) : Now := { s with top := s.top - 8, mem := s.mem.write64 (.ofNat (s.top - 16)) v }

/-- The two that are worked on, the left one first. -/
abbrev Now.one (s : Now) : UInt64 := at64 s.mem (s.top - 16)
abbrev Now.two (s : Now) : UInt64 := at64 s.mem (s.top - 8)

theorem eq_bit (p : Prop) [Decidable p] : (if p then (1 : UInt32) else 0).toUInt64 = if p then 1 else 0 := by split <;> rfl

theorem add_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) :
    ∃ j', Reaches (within base s { j with op := 14 } dispatch) (head base (fold s (s.one + s.two)) j') := by
  refine ⟨{ j with op := 14, a := s.one, b := s.two }, ?_⟩
  unfold dispatch
  finds2 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within addStep
  dsimp only
  walks
  rw [eight_off (by omega)]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)

theorem sub_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) :
    ∃ j', Reaches (within base s { j with op := 15 } dispatch) (head base (fold s (s.one - s.two)) j') := by
  refine ⟨{ j with op := 15, a := s.one, b := s.two }, ?_⟩
  unfold dispatch
  finds2 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within subStep
  dsimp only
  walks
  rw [eight_off (by omega)]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)

theorem mul_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) :
    ∃ j', Reaches (within base s { j with op := 16 } dispatch) (head base (fold s (s.one * s.two)) j') := by
  refine ⟨{ j with op := 16, a := s.one, b := s.two }, ?_⟩
  unfold dispatch
  finds2 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within mulStep
  dsimp only
  walks
  rw [eight_off (by omega)]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)

theorem equal_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) :
    ∃ j', Reaches (within base s { j with op := 19 } dispatch) (head base (fold s (if s.one = s.two then 1 else 0)) j') := by
  refine ⟨{ j with op := 19, a := s.one, b := s.two }, ?_⟩
  unfold dispatch
  finds2 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within equalStep
  dsimp only
  walks
  rw [eight_off (by omega)]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  rw [eq_bit]
  rfl

theorem less_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) :
    ∃ j', Reaches (within base s { j with op := 20 } dispatch) (head base (fold s (if s.one.toInt64 < s.two.toInt64 then 1 else 0)) j') := by
  refine ⟨{ j with op := 20, a := s.one, b := s.two }, ?_⟩
  unfold dispatch
  finds2 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within lessStep
  dsimp only
  walks
  rw [eight_off (by omega)]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  rw [eq_bit]
  rfl

end Engine
