import Engine.Lists
import Engine.Twos

/-! Two texts or two lists one behind the other. -/

namespace Engine
open Wasm Wasm.SmallStep

variable {α : Type} (base : MachineStore α)

/-- Copies as many numbers as this local says. -/
def copyBody (i : Nat) : Wasm.Program := [.localGet i, .iff 0 0 [.localGet 8, .localGet 7, .load32 0, .store32 0, .localGet i, .const 1, .sub, .localSet i, .localGet 7, .const 4, .add, .localSet 7, .localGet 8, .const 4, .add, .localSet 8, .br 1] [] [] []]

macro "stores32" small:term:max room:term:max : tactic => `(tactic| (refine Reaches.head (Step.store32 rfl (reads32 $small $room)) ?_; rw [UInt32.add_zero]))

theorem copy_left (after : Wasm.Program) (c : ControlFrame) : ∀ (n : Nat) (s : Now) (j : Junk) (x y : Nat), x + 4 * n < 2 ^ 32 → y + 4 * n < 2 ^ 32 →
    x + 4 * n ≤ s.mem.pages * 65536 → y + 4 * n ≤ s.mem.pages * 65536 →
    Reaches (within base s { j with n := .ofNat n, source := .ofNat x, target := .ofNat y } (copyBody 6) [] [loopIn (copyBody 6) after, c])
      (within base { s with mem := copies32 n s.mem x y } { j with n := 0, source := .ofNat (x + 4 * n), target := .ofNat (y + 4 * n) } after [] [c]) := by
  intro n
  induction n with
  | zero =>
    intro s j x y _ _ _ _
    unfold within copyBody
    walks
    refine Reaches.head (Step.iff (ite_eq_right (by dsimp only; decide)).symm) ?_
    walks
    exact ⟨_, .refl _⟩
  | succ n more =>
    intro s j x y sx sy rx ry
    refine Reaches.trans ?_ (more { s with mem := s.mem.write32 (.ofNat y) (at32 s.mem x) } j (x + 4) (y + 4)
      (by omega) (by omega) (by simp only [write32_pages]; omega) (by simp only [write32_pages]; omega) |>.trans (Reaches.of_eq ?_))
    · unfold within
      rw [show copyBody 6 = [.localGet 6, .iff 0 0 [.localGet 8, .localGet 7, .load32 0, .store32 0, .localGet 6, .const 1, .sub, .localSet 6, .localGet 7, .const 4, .add, .localSet 7, .localGet 8, .const 4, .add, .localSet 8, .br 1] [] [] []] from rfl]
      walks
      refine Reaches.head (Step.iff (ite_eq_left (not_none (by omega) (by omega))).symm) ?_
      walks
      loads32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
      stores32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
      walks
      rw [one_off (by omega), four_on, four_on]
      exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)
    · rw [show x + 4 + 4 * n = x + 4 * (n + 1) by omega, show y + 4 + 4 * n = y + 4 * (n + 1) by omega]
      rfl

theorem copy_right (after : Wasm.Program) (c : ControlFrame) : ∀ (n : Nat) (s : Now) (j : Junk) (x y : Nat), x + 4 * n < 2 ^ 32 → y + 4 * n < 2 ^ 32 →
    x + 4 * n ≤ s.mem.pages * 65536 → y + 4 * n ≤ s.mem.pages * 65536 →
    Reaches (within base s { j with op := .ofNat n, source := .ofNat x, target := .ofNat y } (copyBody 5) [] [loopIn (copyBody 5) after, c])
      (within base { s with mem := copies32 n s.mem x y } { j with op := 0, source := .ofNat (x + 4 * n), target := .ofNat (y + 4 * n) } after [] [c]) := by
  intro n
  induction n with
  | zero =>
    intro s j x y _ _ _ _
    unfold within copyBody
    walks
    refine Reaches.head (Step.iff (ite_eq_right (by dsimp only; decide)).symm) ?_
    walks
    exact ⟨_, .refl _⟩
  | succ n more =>
    intro s j x y sx sy rx ry
    refine Reaches.trans ?_ (more { s with mem := s.mem.write32 (.ofNat y) (at32 s.mem x) } j (x + 4) (y + 4)
      (by omega) (by omega) (by simp only [write32_pages]; omega) (by simp only [write32_pages]; omega) |>.trans (Reaches.of_eq ?_))
    · unfold within
      rw [show copyBody 5 = [.localGet 5, .iff 0 0 [.localGet 8, .localGet 7, .load32 0, .store32 0, .localGet 5, .const 1, .sub, .localSet 5, .localGet 7, .const 4, .add, .localSet 7, .localGet 8, .const 4, .add, .localSet 8, .br 1] [] [] []] from rfl]
      walks
      refine Reaches.head (Step.iff (ite_eq_left (not_none (by omega) (by omega))).symm) ?_
      walks
      loads32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
      stores32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
      walks
      rw [one_off (by omega), four_on, four_on]
      exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)
    · rw [show x + 4 + 4 * n = x + 4 * (n + 1) by omega, show y + 4 + 4 * n = y + 4 * (n + 1) by omega]
      rfl

/-- Where what is joined begins: so many numbers before the end, at a place that 8 divides. -/
def joinAt (heap numbers : Nat) : Nat := (heap - 4 * numbers) / 8 * 8

def joins (s : Now) (one two x y n k : Nat) : Now :=
  let heap := joinAt s.heap (one + two)
  { s with next := s.next + 4, top := s.top - 8, heap := heap,
           mem := (copies32 two (copies32 one s.mem x heap) y (heap + 4 * one)).write64 (.ofNat (s.top - 16)) (slice (n + k) heap) }

theorem extend_ofNat {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toUInt64 = .ofNat n := by
  apply UInt64.toNat_inj.mp; rw [UInt32.toNat_toUInt64, small32 h, UInt64.toNat_ofNat']; omega

theorem gt_ofNat64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : UInt64.ofNat a > UInt64.ofNat b ↔ b < a := by
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem times4_64 {n : Nat} (_ : 4 * n < 2 ^ 64) : UInt64.ofNat n <<< ((2 : UInt64) % 64) = .ofNat (4 * n) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_ofNat', show ((2 : UInt64) % 64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq]; omega

/-- `wide` is how many numbers one letter or one item takes. -/
theorem join_step (s : Now) (j : Junk) (good : s.Good) (some_ : 16 ≤ s.top) (code : s.code 4) {wide n k x y : Nat} (is : at32 s.mem s.next = .ofNat wide)
    (one : s.one = slice n x) (two : s.two = slice k y) (few : n < 2 ^ 32 ∧ k < 2 ^ 32 ∧ n + k < 2 ^ 32) (sx : x + 4 * (wide * n) < 2 ^ 32) (sy : y + 4 * (wide * k) < 2 ^ 32)
    (rx : x + 4 * (wide * n) ≤ s.mem.pages * 65536) (ry : y + 4 * (wide * k) ≤ s.mem.pages * 65536) :
    ∃ j', Reaches (within base s { j with op := 23 } dispatch)
      (if s.heap < s.top + 4 * (wide * n + wide * k) then gaveUp base s.mem else head base (joins s (wide * n) (wide * k) x y n k) j') := by
  refine ⟨{ j with op := 0, n := 0, source := .ofNat (y + 4 * (wide * k)), target := .ofNat (joinAt s.heap (wide * n + wide * k) + 4 * (wide * n) + 4 * (wide * k)), a := slice n x, b := slice k y }, ?_⟩
  unfold dispatch
  finds2 good some_
  rw [show at64 s.mem (s.top - 16) = slice n x from one, show at64 s.mem (s.top - 8) = slice k y from two]
  obtain ⟨low, fits, inside, small⟩ := good
  generalize hp : wide * n = p at *
  generalize hq : wide * k = q at *
  unfold within joinStep
  dsimp only
  walks
  loads32 code.1 code.2
  rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat s.next) = .ofNat wide from is]
  walks
  rw [slice_high (by omega) few.1, slice_high (by omega) few.2.1, ofNat_wrap few.1, ofNat_wrap few.2.1,
    show UInt32.ofNat n * UInt32.ofNat wide = .ofNat p by rw [← hp, Nat.mul_comm, UInt32.ofNat_mul],
    show UInt32.ofNat k * UInt32.ofNat wide = .ofNat q by rw [← hq, Nat.mul_comm, UInt32.ofNat_mul],
    eight_on, extend_ofNat (by omega), extend_ofNat (by omega), extend_ofNat (by omega), extend_ofNat small, ← UInt64.ofNat_add, times4_64 (by omega), ← UInt64.ofNat_add]
  by_cases full : s.heap < s.top + 4 * (p + q)
  · rw [ite_eq_left full]
    refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
    · rw [ite_eq_left ((gt_ofNat64 (by omega) (by omega)).mpr (by omega))]; decide
    walks
    exact ⟨_, .single .returnFromFunction⟩
  · rw [ite_eq_right full]
    refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
    · rw [ite_eq_right (fun h => full (by have := (gt_ofNat64 (by omega) (by omega)).mp h; omega))]; decide
    walks
    have place : (UInt32.ofNat s.heap - (UInt32.ofNat q + UInt32.ofNat p) <<< ((2 : UInt32) % 32)) &&& 4294967288 = .ofNat (joinAt s.heap (p + q)) := by
      rw [add_ofNat, times4, sub_ofNat (by omega), evens (by omega)]; rfl
    have starts : joinAt s.heap (p + q) + 4 * p + 4 * q ≤ s.heap := by unfold joinAt; omega
    rw [four_on, place, slice_low (by omega) few.1]
    refine Reaches.head Step.loop ?_
    refine Reaches.trans (copy_left base _ _ p { s with next := s.next + 4, top := s.top - 8, heap := joinAt s.heap (p + q) } { j with op := .ofNat q, a := slice n x, b := slice k y }
      x (joinAt s.heap (p + q)) (by omega) (by omega) rx (by dsimp only; omega)) ?_
    unfold within
    dsimp only
    walks
    rw [slice_low (by omega) few.2.1]
    refine Reaches.head Step.loop ?_
    refine Reaches.trans (copy_right base _ _ q { s with next := s.next + 4, top := s.top - 8, heap := joinAt s.heap (p + q), mem := copies32 p s.mem x (joinAt s.heap (p + q)) } { j with n := 0, a := slice n x, b := slice k y }
      y (joinAt s.heap (p + q) + 4 * p) (by omega) (by omega) (by simp only [copies32_pages]; omega) (by simp only [copies32_pages]; omega)) ?_
    unfold within
    dsimp only
    walks
    rw [eight_off (by omega), slice_high (by omega) few.1, slice_high (by omega) few.2.1, ← UInt64.ofNat_add, high_only few.2.2, slice_is (by omega) few.2.2]
    stores64 (by omega) (show _ ≤ (copies32 _ (copies32 _ _ _ _) _ _).pages * 65536 by rw [copies32_pages, copies32_pages]; omega)
    exact Reaches.head (Step.br rfl) (Reaches.of_eq rfl)

end Engine
