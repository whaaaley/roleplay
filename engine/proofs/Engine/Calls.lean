import Engine.Ones

/-! Calling a function and coming back from it. -/

namespace Engine
open Wasm Wasm.SmallStep

variable {α : Type} (base : MachineStore α)

theorem slice_toNat {many place : Nat} (h : place < 2 ^ 32) (k : many < 2 ^ 32) : (slice many place).toNat = many * 2 ^ 32 + place := by
  unfold slice; rw [UInt64.toNat_ofNat']; omega

theorem slice_low {many place : Nat} (h : place < 2 ^ 32) (k : many < 2 ^ 32) : (slice many place).toUInt32 = .ofNat place := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, slice_toNat h k, small32 h]; omega

theorem slice_high {many place : Nat} (h : place < 2 ^ 32) (k : many < 2 ^ 32) : slice many place >>> ((32 : UInt64) % 64) = .ofNat many := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, slice_toNat h k, UInt64.toNat_ofNat', show ((32 : UInt64) % 64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]; omega

theorem ofNat_wrap {n : Nat} (h : n < 2 ^ 32) : (UInt64.ofNat n).toUInt32 = .ofNat n := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat', small32 h]; omega

theorem gt_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : UInt32.ofNat a > UInt32.ofNat b ↔ b < a := lt_ofNat hb ha

/-- The names of the function begin where its inputs lie, and behind its names stands where to go on. -/
def calls (s : Now) (goal takes names : Nat) : Now :=
  let frame := s.top - 8 * takes
  let top := frame + 8 * names
  { s with next := goal + 8, frame := frame, top := top + 8, mem := s.mem.write64 (.ofNat top) (slice s.frame (s.next + 4)) }

theorem call_step (s : Now) (j : Junk) (good : s.Good) (code : s.code 4) {goal takes names : Nat} (is : at32 s.mem s.next = .ofNat goal)
    (there : goal + 8 < 2 ^ 32 ∧ goal + 8 ≤ s.mem.pages * 65536) (one : at32 s.mem goal = .ofNat takes) (two : at32 s.mem (goal + 4) = .ofNat names)
    (given_ : 8 * takes ≤ s.top) (few : s.top - 8 * takes + 8 * names + 8 < 2 ^ 32) :
    ∃ j', Reaches (within base s { j with op := 6 } dispatch)
      (if s.heap < s.top - 8 * takes + 8 * names + 8 then gaveUp base s.mem else head base (calls s goal takes names) j') := by
  refine ⟨{ j with op := 6, n := .ofNat goal, a := slice s.frame (s.next + 4) }, ?_⟩
  obtain ⟨low, fits, inside, small⟩ := good
  unfold dispatch
  finds
  unfold within callStep
  dsimp only
  walks
  loads32 code.1 code.2
  rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat s.next) = .ofNat goal from is]
  walks
  rw [four_on, slice_is (by have := code.1; omega) (by omega)]
  loads32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat goal) = .ofNat takes from one]
  walks
  rw [times8, sub_ofNat given_]
  refine Reaches.head (Step.load32 rfl (by
    rw [small32 (by omega)]; show goal + 4 + 4 ≤ s.mem.pages * 65536; omega)) ?_
  rw [show UInt32.ofNat goal + 4 = .ofNat (goal + 4) from by rw [UInt32.add_comm]; exact four_on goal]
  rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat (goal + 4)) = .ofNat names from two]
  walks
  rw [times8, add_ofNat, eight_on]
  by_cases full : s.heap < s.top - 8 * takes + 8 * names + 8
  · rw [ite_eq_left full]
    refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
    · rw [ite_eq_left ((gt_ofNat few small).mpr full)]; decide
    walks
    exact ⟨_, .single .returnFromFunction⟩
  · rw [ite_eq_right full]
    refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
    · rw [ite_eq_right (fun h => full ((gt_ofNat few small).mp h))]; decide
    walks
    stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
    walks
    refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
    rw [eight_on, eight_on]
    rfl

/-- The result takes the place of the first input. -/
def backs (s : Now) (frame next : Nat) : Now :=
  { s with next := next, frame := frame, top := s.frame + 8, mem := s.mem.write64 (.ofNat s.frame) (at64 s.mem (s.top - 8)) }

theorem back_step (s : Now) (j : Junk) (good : s.Good) (code : s.code 4) {names frame next : Nat} (is : at32 s.mem s.next = .ofNat names)
    (ours : s.frame + 8 * names + 8 ≤ s.top) (stood : at64 s.mem (s.frame + 8 * names) = slice frame next)
    (some_ : 0 < next) (smalls : next < 2 ^ 32 ∧ frame < 2 ^ 32) :
    ∃ j', Reaches (within base s { j with op := 7 } dispatch) (head base (backs s frame next) j') := by
  refine ⟨{ j with op := 7, a := slice frame next, b := at64 s.mem (s.top - 8) }, ?_⟩
  obtain ⟨low, fits, inside, small⟩ := good
  unfold dispatch
  finds
  unfold within backStep
  dsimp only
  walks
  rw [eight_off (by omega)]
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  loads32 code.1 code.2
  rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat s.next) = .ofNat names from is]
  walks
  rw [times8, add_ofNat]
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  rw [show (storeOf base s.mem).wasm.mem.read64 (UInt32.ofNat (s.frame + 8 * names)) = slice frame next from stood]
  walks
  refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
  · rw [ite_eq_right (fun z => by have := congrArg UInt64.toNat z; rw [slice_toNat smalls.1 smalls.2] at this; simp at this; omega)]; decide
  walks
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  rw [eight_on, slice_low smalls.1 smalls.2, slice_high smalls.1 smalls.2, ofNat_wrap smalls.2]
  rfl

/-- Nothing is left to go back to, and this is the answer. -/
theorem ends_step (s : Now) (j : Junk) (good : s.Good) (code : s.code 4) {names : Nat} (is : at32 s.mem s.next = .ofNat names)
    (ours : s.frame + 8 * names + 8 ≤ s.top) (stood : at64 s.mem (s.frame + 8 * names) = 0) :
    Reaches (within base s { j with op := 7 } dispatch) ⟨.done [.i64 (at64 s.mem (s.top - 8)), .i32 1], storeOf base s.mem⟩ := by
  obtain ⟨low, fits, inside, small⟩ := good
  unfold dispatch
  finds
  unfold within backStep
  dsimp only
  walks
  rw [eight_off (by omega)]
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  loads32 code.1 code.2
  rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat s.next) = .ofNat names from is]
  walks
  rw [times8, add_ofNat]
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  rw [show (storeOf base s.mem).wasm.mem.read64 (UInt32.ofNat (s.frame + 8 * names)) = 0 from stood]
  walks
  refine Reaches.head (Step.iff (ite_eq_left (by decide)).symm) ?_
  walks
  exact ⟨_, .single .returnFromFunction⟩

end Engine
