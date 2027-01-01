import Engine.Steps

/-! The steps that work on the value on top of the stack. -/

namespace Engine
open Wasm Wasm.SmallStep

variable {α : Type} (base : MachineStore α)

/-- The value on top is read before all steps from the ninth on. -/
theorem takes_one (s : Now) (j : Junk) (good : s.Good) (some_ : 8 ≤ s.top) (rest : Wasm.Program) :
    Reaches (within base s j (takesOne ++ rest)) (within base s { j with a := at64 s.mem (s.top - 8) } rest) := by
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within takesOne
  simp only [List.cons_append, List.nil_append]
  walks
  rw [eight_off some_]
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  exact ⟨_, .refl _⟩

/-- Finds a step behind the place where the value on top is read. -/
macro "finds1" good:term:max some_:term:max : tactic => `(tactic| (
  repeat refine Reaches.trans (skips _ _ _ _ _ _ (by dsimp only; decide)) ?_
  refine Reaches.trans (takes_one _ _ _ $good $some_ _) ?_
  repeat refine Reaches.trans (skips _ _ _ _ _ _ (by dsimp only; decide)) ?_
  refine Reaches.trans (enters _ _ _ _ _ _ rfl) ?_))

/-- The value on top becomes another one. -/
def swap (s : Now) (v : UInt64) : Now := { s with mem := s.mem.write64 (.ofNat (s.top - 8)) v }

theorem eqz_bit (v : UInt64) : (if v = 0 then (1 : UInt32) else 0).toUInt64 = if v = 0 then 1 else 0 := by split <;> rfl

theorem not_step (s : Now) (j : Junk) (good : s.Good) (some_ : 8 ≤ s.top) :
    ∃ j', Reaches (within base s { j with op := 9 } dispatch) (head base (swap s (if at64 s.mem (s.top - 8) = 0 then 1 else 0)) j') := by
  refine ⟨{ j with op := 9, a := at64 s.mem (s.top - 8) }, ?_⟩
  unfold dispatch
  finds1 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within notStep
  walks
  rw [eight_off some_]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  rw [eqz_bit]
  rfl

theorem long_step (s : Now) (j : Junk) (good : s.Good) (some_ : 8 ≤ s.top) :
    ∃ j', Reaches (within base s { j with op := 10 } dispatch) (head base (swap s (at64 s.mem (s.top - 8) >>> (32 % 64))) j') := by
  refine ⟨{ j with op := 10, a := at64 s.mem (s.top - 8) }, ?_⟩
  unfold dispatch
  finds1 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within longStep
  walks
  rw [eight_off some_]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)

theorem part_step (s : Now) (j : Junk) (good : s.Good) (some_ : 8 ≤ s.top) (code : s.code 4) {i place : Nat} (is : at32 s.mem s.next = .ofNat i)
    (there : (at64 s.mem (s.top - 8)).toUInt32 = .ofNat place) (ours : place + 8 * i + 8 ≤ s.mem.pages * 65536) (few : place + 8 * i < 2 ^ 32) :
    ∃ j', Reaches (within base s { j with op := 11 } dispatch)
      (head base { swap s (at64 s.mem (place + 8 * i)) with next := s.next + 4 } j') := by
  refine ⟨{ j with op := 11, a := at64 s.mem (s.top - 8) }, ?_⟩
  unfold dispatch
  finds1 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within partStep
  walks
  rw [eight_off some_]
  loads32 code.1 code.2
  rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat s.next) = .ofNat i from is]
  walks
  rw [times8, there, add_ofNat]
  loads64 few (show _ ≤ s.mem.pages * 65536 by omega)
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  rw [four_on]
  rfl

theorem rest_step (s : Now) (j : Junk) (good : s.Good) (some_ : 8 ≤ s.top) :
    ∃ j', Reaches (within base s { j with op := 12 } dispatch) (head base (swap s (at64 s.mem (s.top - 8) - 4294967288)) j') := by
  refine ⟨{ j with op := 12, a := at64 s.mem (s.top - 8) }, ?_⟩
  unfold dispatch
  finds1 good some_
  obtain ⟨low, fits, inside, small⟩ := good
  unfold within restStep
  walks
  rw [eight_off some_]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)

end Engine
