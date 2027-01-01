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

theorem slice_inj {n k x y : Nat} (sn : n < 2 ^ 32) (sk : k < 2 ^ 32) (sx : x < 2 ^ 32) (sy : y < 2 ^ 32) (same : slice n x = slice k y) : n = k ∧ x = y := by
  have := congrArg UInt64.toNat same
  rw [slice_toNat sx sn, slice_toNat sy sk] at this
  omega

/-- It looks at no letter when both are one and the same, or when one has more letters. So one of them may also be `Nothing`, which looks like a text with more letters than any. -/
theorem same_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) (left : s.left < 2 ^ 32) {n k x y : Nat} (one : s.one = slice n x) (two : s.two = slice k y)
    (few : n < 2 ^ 32 ∧ k < 2 ^ 32) (places : x < 2 ^ 32 ∧ y < 2 ^ 32)
    (lie : n = k → (x + 4 * n < 2 ^ 32 ∧ y + 4 * k < 2 ^ 32) ∧ (x + 4 * n ≤ s.mem.pages * 65536 ∧ y + 4 * k ≤ s.mem.pages * 65536) ∧
      (x + 4 * n ≤ s.top - 16 ∨ s.top - 8 ≤ x) ∧ (y + 4 * k ≤ s.top - 16 ∨ s.top - 8 ≤ y))
    (v : UInt64) (yes : n = k ∧ Alike s.mem n x y → v = 1) (no : ¬ (n = k ∧ Alike s.mem n x y) → v = 0) :
    (∃ m, Reaches (within base s { j with op := 22 } dispatch) (gaveUp base m)) ∨
      ∃ j' left', left' ≤ s.left ∧ Reaches (within base s { j with op := 22 } dispatch) (head base { fold s v with left := left' } j') := by
  have begins : Reaches (within base s { j with op := 22 } dispatch)
      (within base { s with top := s.top - 8 } { j with op := 22, a := s.one, b := s.two } sameStep [] [blockControl sameStep (step 23 joinStep)]) := by
    unfold dispatch
    finds2 good some_
    exact ⟨_, .refl _⟩
  obtain ⟨low, fits, inside, small⟩ := good
  by_cases same : s.one = s.two
  · have both := slice_inj few.1 few.2 (by omega) (by omega) (one.symm.trans (same.trans two))
    obtain ⟨rfl, rfl⟩ := both
    rw [yes ⟨rfl, fun _ _ => rfl⟩]
    refine .inr ⟨{ j with op := 22, n := .ofNat n, source := .ofNat x, target := .ofNat x, a := s.one, b := s.two }, s.left, le_refl _, begins.trans ?_⟩
    unfold within sameStep
    dsimp only
    walks
    rw [eight_off (by omega)]
    stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
    walks
    rw [ite_eq_left same]
    refine Reaches.head (Step.brIf (by decide) rfl) (Reaches.of_eq ?_)
    rw [one, two, slice_high (by omega) few.1, slice_low (by omega) few.1, ofNat_wrap few.1]
    rfl
  · have zeros : Reaches (within base s { j with op := 22 } dispatch)
        (within base { s with top := s.top - 8, mem := s.mem.write64 (.ofNat (s.top - 16)) 0 } { j with op := 22, n := .ofNat n, source := .ofNat x, target := .ofNat y, a := s.one, b := s.two }
          (sameStep.drop 31) [.i32 (if UInt32.ofNat n ≠ .ofNat k then 1 else 0)] [blockControl sameStep (step 23 joinStep)]) := by
      refine begins.trans ?_
      unfold within sameStep
      dsimp only [List.drop]
      walks
      rw [eight_off (by omega)]
      stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
      walks
      rw [ite_eq_right same]
      refine Reaches.head Step.brIfZero ?_
      walks
      rw [eight_off (by omega)]
      stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
      walks
      refine Reaches.of_eq ?_
      rw [one, two, slice_high (by omega) few.1, slice_low (by omega) few.1, slice_low (by omega) few.2, slice_high (by omega) few.2, ofNat_wrap few.1, ofNat_wrap few.2]
      rw [← write64_twice s.mem (.ofNat (s.top - 16)) 1 0]
      rfl
    have keeps : Same s.mem (s.mem.write64 (.ofNat (s.top - 16)) 0) 0 (s.top - 16) := write64_same _ (by omega) _ (.inl (by omega))
    have keeps' : ∀ high, Same s.mem (s.mem.write64 (.ofNat (s.top - 16)) 0) (s.top - 8) high := fun high => write64_same _ (by omega) _ (.inr (by omega))
    have reads : ∀ z c, z + 4 * c < 2 ^ 32 → (z + 4 * c ≤ s.top - 16 ∨ s.top - 8 ≤ z) → ∀ i, i < c →
        at32 (s.mem.write64 (.ofNat (s.top - 16)) 0) (z + 4 * i) = at32 s.mem (z + 4 * i) := fun z c sz away i l => by
      rcases away with away | away
      · exact (keeps.within (by omega) (by omega)).at32 (by omega)
      · exact ((keeps' _).within (by omega) (le_refl _)).at32 (by omega)
    by_cases long : n = k
    · subst long
      obtain ⟨⟨sx, sy⟩, ⟨rx, ry⟩, apart, apart'⟩ := lie rfl
      have alike : Alike (s.mem.write64 (.ofNat (s.top - 16)) 0) n x y ↔ Alike s.mem n x y := by
        constructor
        · intro h i l; rw [← reads x n sx apart i l, ← reads y n sy apart' i l]; exact h i l
        · intro h i l; rw [reads x n sx apart i l, reads y n sy apart' i l]; exact h i l
      by_cases stop : s.left ≤ n
      · refine .inl ⟨s.mem.write64 (.ofNat (s.top - 16)) 0, zeros.trans ?_⟩
        unfold within sameStep
        dsimp only [List.drop]
        rw [ite_eq_right (fun h => h rfl)]
        refine Reaches.head Step.brIfZero ?_
        walks
        refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
        · rw [ite_eq_left (UInt32.le_iff_toNat_le.mpr (by rw [small32 left, small32 few.1]; exact stop))]; decide
        walks
        exact ⟨_, .single .returnFromFunction⟩
      · have runs : Reaches (within base s { j with op := 22 } dispatch)
            (within base { s with top := s.top - 8, left := s.left - n, mem := s.mem.write64 (.ofNat (s.top - 16)) 0 } { j with op := 22, n := .ofNat n, source := .ofNat x, target := .ofNat y, a := s.one, b := s.two }
              sameBody [] [loopIn sameBody [.localGet 4, .const 8, .sub, .constI64 1, .store64 0, .br 1], blockControl sameStep (step 23 joinStep)]) := by
          refine zeros.trans ?_
          unfold within sameStep
          dsimp only [List.drop]
          rw [ite_eq_right (fun h => h rfl)]
          refine Reaches.head Step.brIfZero ?_
          walks
          refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
          · rw [ite_eq_right (fun h => stop (by have := UInt32.le_iff_toNat_le.mp h; rwa [small32 left, small32 few.1] at this))]; decide
          walks
          refine Reaches.head Step.loop (Reaches.of_eq ?_)
          rw [sub_ofNat (by omega)]
          rfl
        obtain ⟨equal, other⟩ := same_loop base [.localGet 4, .const 8, .sub, .constI64 1, .store64 0, .br 1] sameStep (step 23 joinStep) n
          { s with top := s.top - 8, left := s.left - n, mem := s.mem.write64 (.ofNat (s.top - 16)) 0 } { j with op := 22, a := s.one, b := s.two } x y few.1 sx sy rx ry
        by_cases is : Alike s.mem n x y
        · obtain ⟨j', r⟩ := equal (alike.mpr is)
          rw [yes ⟨rfl, is⟩]
          refine .inr ⟨j', s.left - n, by omega, (runs.trans r).trans ?_⟩
          unfold within
          dsimp only
          walks
          rw [eight_off (by omega)]
          stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
          refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
          unfold fold
          rw [← write64_twice s.mem (.ofNat (s.top - 16)) 0 1]
          rfl
        · obtain ⟨j', r⟩ := other (fun h => is (alike.mp h))
          rw [no (fun h => is h.2)]
          exact .inr ⟨j', s.left - n, by omega, runs.trans r⟩
    · rw [no (fun h => long h.1)]
      refine .inr ⟨{ j with op := 22, n := .ofNat n, source := .ofNat x, target := .ofNat y, a := s.one, b := s.two }, s.left, le_refl _, zeros.trans ?_⟩
      unfold within sameStep
      dsimp only [List.drop]
      rw [ite_eq_left (fun h => long (by have := congrArg UInt32.toNat h; rwa [small32 few.1, small32 few.2] at this))]
      exact Reaches.head (Step.brIf (by decide) rfl) (Reaches.of_eq rfl)

end Engine
