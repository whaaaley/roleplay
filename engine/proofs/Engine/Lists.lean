import Engine.Calls
import Engine.Moves

/-! A list is made from the values on the stack. -/

namespace Engine
open Wasm Wasm.SmallStep

variable {α : Type} (base : MachineStore α)

/-- A loop inside a step, with what comes behind it. -/
def loopIn (body after : Wasm.Program) : ControlFrame := ⟨.loop, 0, 0, body, after, []⟩

theorem not_none {n : Nat} (h : n < 2 ^ 32) (some_ : 0 < n) : UInt32.ofNat n ≠ 0 := by
  intro z; have := congrArg UInt32.toNat z; rw [small32 h] at this; simp at this; omega

def listBody : Wasm.Program := [.localGet 6, .iff 0 0 [.localGet 6, .const 1, .sub, .localSet 6, .localGet 4, .const 8, .sub, .localSet 4, .localGet 2, .const 8, .sub, .localSet 2, .localGet 2, .localGet 4, .load64 0, .store64 0, .br 1] [] [] []]

/-- So many values went from the stack to where things are kept. -/
def moves (s : Now) (n : Nat) : Now := { s with top := s.top - 8 * n, heap := s.heap - 8 * n, mem := copies n s.mem s.top s.heap }

theorem list_loop (after : Wasm.Program) (c : ControlFrame) : ∀ (n : Nat) (s : Now) (j : Junk), n < 2 ^ 32 → 8 * n ≤ s.top → s.top + 8 * n ≤ s.heap → s.heap < 2 ^ 32 → s.heap ≤ s.mem.pages * 65536 →
    Reaches (within base s { j with n := .ofNat n } listBody [] [loopIn listBody after, c]) (within base (moves s n) { j with n := 0 } after [] [c]) := by
  intro n
  induction n with
  | zero =>
    intro s j _ _ _ _ _
    unfold within listBody
    walks
    refine Reaches.head (Step.iff (ite_eq_right (by dsimp only; decide)).symm) ?_
    walks
    exact ⟨_, .refl _⟩
  | succ n more =>
    intro s j few ours room small inside
    refine Reaches.trans ?_ (more { s with top := s.top - 8, heap := s.heap - 8, mem := s.mem.write64 (.ofNat (s.heap - 8)) (at64 s.mem (s.top - 8)) } j
      (by omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by simp only [write64_pages]; omega) |>.trans (Reaches.of_eq ?_))
    · unfold within
      rw [show listBody = [.localGet 6, .iff 0 0 [.localGet 6, .const 1, .sub, .localSet 6, .localGet 4, .const 8, .sub, .localSet 4, .localGet 2, .const 8, .sub, .localSet 2, .localGet 2, .localGet 4, .load64 0, .store64 0, .br 1] [] [] []] from rfl]
      walks
      refine Reaches.head (Step.iff (ite_eq_left (not_none few (by omega))).symm) ?_
      walks
      rw [eight_off (by omega), eight_off (by omega), one_off (by omega)]
      loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
      stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
      exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)
    · unfold moves
      dsimp only [copies]
      rw [show s.top - 8 - 8 * n = s.top - 8 * (n + 1) by omega, show s.heap - 8 - 8 * n = s.heap - 8 * (n + 1) by omega]

/-- The values, the first one deepest, become a list that stands where things are kept. -/
def lists (s : Now) (n : Nat) : Now :=
  let top := s.top - 8 - 8 * n
  let heap := s.heap - 8 * n
  { s with top := top + 8, heap := heap, mem := (copies n s.mem (s.top - 8) s.heap).write64 (.ofNat top) (slice n heap) }

theorem high_only {n : Nat} (h : n < 2 ^ 32) : UInt64.ofNat n <<< ((32 : UInt64) % 64) = (UInt32.ofNat n).toUInt64 <<< ((32 : UInt64) % 64) := by
  congr 1; apply UInt64.toNat_inj.mp; rw [UInt32.toNat_toUInt64, small32 h, UInt64.toNat_ofNat']; omega

theorem list_step (s : Now) (j : Junk) (good : s.Good) {n : Nat} (few : n < 2 ^ 32) (is : at64 s.mem (s.top - 8) = .ofNat n) (ours : 8 + 8 * n ≤ s.top)
    (small : s.top + 8 * n < 2 ^ 32) :
    ∃ j', Reaches (within base s { j with op := 8 } dispatch)
      (if s.heap < s.top - 8 + 8 * n then gaveUp base s.mem else head base (lists s n) j') := by
  refine ⟨{ j with op := 8, n := 0, a := .ofNat n <<< ((32 : UInt64) % 64) }, ?_⟩
  obtain ⟨low, fits, inside, small'⟩ := good
  unfold dispatch
  finds
  unfold within listStep
  dsimp only
  walks
  rw [eight_off (by omega)]
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  rw [show (storeOf base s.mem).wasm.mem.read64 (UInt32.ofNat (s.top - 8)) = .ofNat n from is]
  walks
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  rw [show (storeOf base s.mem).wasm.mem.read64 (UInt32.ofNat (s.top - 8)) = .ofNat n from is]
  walks
  rw [ofNat_wrap few, times8, add_ofNat]
  by_cases full : s.heap < s.top - 8 + 8 * n
  · rw [ite_eq_left full]
    refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
    · rw [ite_eq_left ((gt_ofNat (by omega) small').mpr full)]; decide
    walks
    exact ⟨_, .single .returnFromFunction⟩
  · rw [ite_eq_right full]
    refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
    · rw [ite_eq_right (fun h => full ((gt_ofNat (by omega) small').mp h))]; decide
    walks
    refine Reaches.head Step.loop ?_
    refine Reaches.trans (list_loop base _ _ n { s with top := s.top - 8 } { j with op := 8, a := .ofNat n <<< ((32 : UInt64) % 64) }
      few (by dsimp only; omega) (by dsimp only; omega) small' inside) ?_
    unfold within moves
    dsimp only
    walks
    rw [high_only few, slice_is (by omega) few]
    stores64 (by omega) (show _ ≤ (copies n s.mem (s.top - 8) s.heap).pages * 65536 by rw [copies_pages]; omega)
    walks
    refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
    rw [eight_on]
    rfl

end Engine
