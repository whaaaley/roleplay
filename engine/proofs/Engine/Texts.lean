import Engine.Lists
import Engine.Twos

/-! Two texts are the same when they have as many letters and each letter is the same. -/

namespace Engine
open Wasm Wasm.SmallStep

variable {α : Type} (base : MachineStore α)

def sameBody : Wasm.Program := [.localGet 6, .iff 0 0 [.localGet 7, .load32 0, .localGet 8, .load32 0, .ne, .br_if 3, .localGet 6, .const 1, .sub, .localSet 6, .localGet 7, .const 4, .add, .localSet 7, .localGet 8, .const 4, .add, .localSet 8, .br 1] [] [] []]

/-- The letters from `x` on and those from `y` on are the same, so many of them. -/
def Alike (m : Mem) (n x y : Nat) : Prop := ∀ i, i < n → at32 m (x + 4 * i) = at32 m (y + 4 * i)

theorem same_loop (after : Wasm.Program) (d : Wasm.Program) (r : Wasm.Program) : ∀ (n : Nat) (s : Now) (j : Junk) (x y : Nat), n < 2 ^ 32 →
    x + 4 * n < 2 ^ 32 → y + 4 * n < 2 ^ 32 → x + 4 * n ≤ s.mem.pages * 65536 → y + 4 * n ≤ s.mem.pages * 65536 →
    (Alike s.mem n x y → ∃ j', Reaches (within base s { j with n := .ofNat n, source := .ofNat x, target := .ofNat y } sameBody [] [loopIn sameBody after, blockControl d r]) (within base s j' after [] [blockControl d r])) ∧
    (¬ Alike s.mem n x y → ∃ j', Reaches (within base s { j with n := .ofNat n, source := .ofNat x, target := .ofNat y } sameBody [] [loopIn sameBody after, blockControl d r]) (head base s j')) := by
  intro n
  induction n with
  | zero =>
    intro s j x y _ _ _ _ _
    refine ⟨fun _ => ⟨{ j with n := .ofNat 0, source := .ofNat x, target := .ofNat y }, ?_⟩, fun h => absurd (fun i l => by omega) h⟩
    unfold within sameBody
    walks
    refine Reaches.head (Step.iff (ite_eq_right (by dsimp only; decide)).symm) ?_
    walks
    exact ⟨_, .refl _⟩
  | succ n more =>
    intro s j x y few sx sy rx ry
    by_cases one : at32 s.mem x = at32 s.mem y
    · have goes : Reaches (within base s { j with n := .ofNat (n + 1), source := .ofNat x, target := .ofNat y } sameBody [] [loopIn sameBody after, blockControl d r])
          (within base s { j with n := .ofNat n, source := .ofNat (x + 4), target := .ofNat (y + 4) } sameBody [] [loopIn sameBody after, blockControl d r]) := by
        unfold within
        rw [show sameBody = [.localGet 6, .iff 0 0 [.localGet 7, .load32 0, .localGet 8, .load32 0, .ne, .br_if 3, .localGet 6, .const 1, .sub, .localSet 6, .localGet 7, .const 4, .add, .localSet 7, .localGet 8, .const 4, .add, .localSet 8, .br 1] [] [] []] from rfl]
        walks
        refine Reaches.head (Step.iff (ite_eq_left (not_none few (by omega))).symm) ?_
        walks
        loads32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
        walks
        loads32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
        walks
        rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat x) = (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat y) from one, ite_eq_right (fun h => h rfl)]
        refine Reaches.head Step.brIfZero ?_
        walks
        rw [one_off (by omega), four_on, four_on]
        exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)
      have step : Alike s.mem (n + 1) x y ↔ Alike s.mem n (x + 4) (y + 4) := by
        constructor
        · intro h i l; have := h (i + 1) (by omega); rwa [show x + 4 * (i + 1) = x + 4 + 4 * i by omega, show y + 4 * (i + 1) = y + 4 + 4 * i by omega] at this
        · intro h i l
          cases i with
          | zero => exact one
          | succ i => have := h i (by omega); rwa [show x + 4 * (i + 1) = x + 4 + 4 * i by omega, show y + 4 * (i + 1) = y + 4 + 4 * i by omega]
      obtain ⟨yes, no⟩ := more s j (x + 4) (y + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [step]
      exact ⟨fun h => let ⟨j', r⟩ := yes h; ⟨j', goes.trans r⟩, fun h => let ⟨j', r⟩ := no h; ⟨j', goes.trans r⟩⟩
    · refine ⟨fun h => absurd (h 0 (by omega)) one, fun _ => ⟨{ j with n := .ofNat (n + 1), source := .ofNat x, target := .ofNat y }, ?_⟩⟩
      unfold within sameBody
      walks
      refine Reaches.head (Step.iff (ite_eq_left (not_none few (by omega))).symm) ?_
      walks
      loads32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
      walks
      loads32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
      walks
      rw [ite_eq_left (show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat x) ≠ (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat y) from one)]
      exact Reaches.head (Step.brIf (by decide) rfl) (Reaches.of_eq rfl)

/-- It looks at no letter when both are one and the same, or when one has more letters. -/
theorem same_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) (left : s.left < 2 ^ 32) {n k x y : Nat} (one : s.one = slice n x) (two : s.two = slice k y)
    (few : n < 2 ^ 32 ∧ k < 2 ^ 32) (sx : x + 4 * n < 2 ^ 32) (sy : y + 4 * k < 2 ^ 32) (rx : x + 4 * n ≤ s.mem.pages * 65536) (ry : y + 4 * k ≤ s.mem.pages * 65536)
    (apart : x + 4 * n ≤ s.top - 16 ∨ s.top - 8 ≤ x) (apart' : y + 4 * k ≤ s.top - 16 ∨ s.top - 8 ≤ y) :
    (∃ m, Reaches (within base s { j with op := 22 } dispatch) (gaveUp base m)) ∨ ∃ j' left', left' ≤ s.left ∧
      ((n = k ∧ Alike s.mem n x y → Reaches (within base s { j with op := 22 } dispatch) (head base { fold s 1 with left := left' } j')) ∧
      (¬ (n = k ∧ Alike s.mem n x y) → Reaches (within base s { j with op := 22 } dispatch) (head base { fold s 0 with left := left' } j'))) := by
  sorry

end Engine
