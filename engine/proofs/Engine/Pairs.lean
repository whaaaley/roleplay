import Engine.Ops

/-! Each step that works something out of two values gives what the calculation says it does. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places truth nothing)

variable {α : Type} (base : MachineStore α)

theorem nothing_is : nothing = slice (2 ^ 31) 0 := by decide

theorem slice_some {n p : Nat} (h : p < 2 ^ 32) (k : n < 2 ^ 31) : slice n p ≠ nothing := fun z => by
  rw [nothing_is] at z
  have := slice_inj (by omega) (by decide) h (by decide) z
  omega

theorem signed_lt {k : UInt64} {n : Nat} (up : ¬ k.toInt64 < 0) (few : n < 2 ^ 63) : k.toInt64 < (UInt64.ofNat n).toInt64 ↔ k.toNat < n := by
  have kk := k.toNat_lt
  have a : k.toInt64.toInt = (k.toNat : Int).bmod (2 ^ 64) := by
    show k.toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_bmod]; rfl
  have b : (UInt64.ofNat n).toInt64.toInt = (n : Int).bmod (2 ^ 64) := by
    show (UInt64.ofNat n).toBitVec.toInt = _
    rw [BitVec.toInt_eq_toNat_bmod, show (UInt64.ofNat n).toBitVec.toNat = n from by show (UInt64.ofNat n).toNat = n; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]]
  rw [Int64.lt_iff_toInt_lt] at up ⊢
  rw [a] at up
  rw [a, b]
  have z : (0 : Int64).toInt = 0 := rfl
  rw [z] at up
  simp only [Int.bmod] at *
  split at up <;> split <;> omega

/-- The stack got shorter, and nothing else changed. -/
theorem drops {g : Ground} {s t : Now} (f : Fine g s) (level : Nat) (l : t.left < 2 ^ 32) (frame : t.frame = s.frame) (heap : t.heap = s.heap) (mem : t.mem = s.mem)
    (low : s.frame ≤ t.top) (fits : t.top ≤ s.top) (even : t.top % 8 = 0) : Did g 0 level s t := by
  have := f.fits
  exact ⟨⟨by omega, by omega, l, by rw [frame]; exact f.front, f.file, by rw [heap]; exact f.heap, by rw [mem]; exact f.inside, f.small, ⟨by rw [frame]; exact f.even.1, even⟩, by rw [mem]; exact f.holds⟩,
    frame, by omega, by rw [mem]; exact fun _ _ _ => rfl, by rw [mem]; exact fun _ _ _ => rfl, by rw [mem]; exact fun _ _ _ => rfl⟩

theorem joined {m : Mem} {x y to_ p q : Nat} {stop : Nat} (fits : to_ + 4 * p + 4 * q ≤ stop) (small : stop ≤ 2 ^ 31) (ax : x + 4 * p ≤ to_ ∨ stop ≤ x) (ay : y + 4 * q ≤ to_ ∨ stop ≤ y)
    (sx : x + 4 * p ≤ 2 ^ 31) (sy : y + 4 * q ≤ 2 ^ 31) :
    let n := copies32 q (copies32 p m x to_) y (to_ + 4 * p)
    Same m n 0 to_ ∧ (∀ high, Same m n stop high) ∧ Moved m n x to_ (4 * p) ∧ Moved m n y (to_ + 4 * p) (4 * q) := by
  intro n
  have one : ∀ low high, high ≤ to_ ∨ stop ≤ low → Same m (copies32 p m x to_) low high := fun low high h => copies32_same p m x to_ low high (by omega) (by omega)
  have two : ∀ low high, high ≤ to_ + 4 * p ∨ stop ≤ low → Same (copies32 p m x to_) n low high := fun low high h => copies32_same q _ y _ low high (by omega) (by omega)
  refine ⟨(one _ _ (.inl (le_refl _))).trans (two _ _ (.inl (by omega))), fun high => (one _ _ (.inr (le_refl _))).trans (two _ _ (.inr (le_refl _))), fun i l => ?_, fun i l => ?_⟩
  · rw [two to_ (to_ + 4 * p) (.inl (le_refl _)) _ (by omega) (by omega)]
    exact copies32_moved p m x to_ (by omega) (by omega) (by omega) i l
  · rw [copies32_moved q (copies32 p m x to_) y (to_ + 4 * p) (by omega) (by omega) (by omega) i l]
    exact one y (y + 4 * q) (by omega) _ (by omega) (by omega)

/-- One number takes the place of two values. -/
theorem folds {g : Ground} {s : Now} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) {next left : Nat} (v : UInt64) (l : left < 2 ^ 32) (fits : s.top + 8 ≤ s.heap) :
    Gives g 0 s next (s.top - 16) (.number v) { s with next := next, left := left, top := s.top - 8, mem := s.mem.write64 (.ofNat (s.top - 16)) v } := by
  have small := f.small; have low := f.low; have heap := f.heap; have even := f.even
  obtain ⟨did, put⟩ := puts (t := { s with next := next, left := left, top := s.top - 8, mem := s.mem.write64 (.ofNat (s.top - 16)) v }) f (m := s.mem) (place := s.top - 16) (v := v) l rfl
    (show s.top - 8 = _ by omega) (le_refl _) rfl rfl (by omega) (show s.top - 16 + 8 ≤ s.heap by omega) (by omega) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  exact ⟨rfl, show s.top - 8 = _ by omega, did, by rw [Stands, put]⟩

theorem add_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [14]) {a b : UInt64} (sa : at64 s.mem (s.top - 16) = a) (sb : at64 s.mem (s.top - 8) = b) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (.number (a + b))) := by
  have left := f.left
  refine starts base f code fun good => ?_
  obtain ⟨j', r⟩ := add_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega)
  subst sa; subst sb
  exact .now base r (folds f some_ _ (show s.left - 1 < 2 ^ 32 by omega) good.fits)

theorem sub_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [15]) {a b : UInt64} (sa : at64 s.mem (s.top - 16) = a) (sb : at64 s.mem (s.top - 8) = b) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (.number (a - b))) := by
  have left := f.left
  refine starts base f code fun good => ?_
  obtain ⟨j', r⟩ := sub_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega)
  subst sa; subst sb
  exact .now base r (folds f some_ _ (show s.left - 1 < 2 ^ 32 by omega) good.fits)

theorem mul_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [16]) {a b : UInt64} (sa : at64 s.mem (s.top - 16) = a) (sb : at64 s.mem (s.top - 8) = b) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (.number (a * b))) := by
  have left := f.left
  refine starts base f code fun good => ?_
  obtain ⟨j', r⟩ := mul_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega)
  subst sa; subst sb
  exact .now base r (folds f some_ _ (show s.left - 1 < 2 ^ 32 by omega) good.fits)

theorem equal_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [19]) {a b : UInt64} (sa : at64 s.mem (s.top - 16) = a) (sb : at64 s.mem (s.top - 8) = b) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (.number (if a = b then 1 else 0))) := by
  have left := f.left
  refine starts base f code fun good => ?_
  obtain ⟨j', r⟩ := equal_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega)
  subst sa; subst sb
  exact .now base r (folds f some_ _ (show s.left - 1 < 2 ^ 32 by omega) good.fits)

theorem less_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [20]) {a b : UInt64} (sa : at64 s.mem (s.top - 16) = a) (sb : at64 s.mem (s.top - 8) = b) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (.number (if a.toInt64 < b.toInt64 then 1 else 0))) := by
  have left := f.left
  refine starts base f code fun good => ?_
  obtain ⟨j', r⟩ := less_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega)
  subst sa; subst sb
  exact .now base r (folds f some_ _ (show s.left - 1 < 2 ^ 32 by omega) good.fits)

theorem div_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [17]) {a b : UInt64} (sa : at64 s.mem (s.top - 16) = a) (sb : at64 s.mem (s.top - 8) = b)
    (fine : ¬ (b = 0 ∨ (b = 0xFFFFFFFFFFFFFFFF ∧ a = nothing))) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (.number (Int64.ofInt (a.toInt64.toInt.tdiv b.toInt64.toInt)).toUInt64)) := by
  have left := f.left
  refine starts base f code fun good => ?_
  subst sa; subst sb
  obtain ⟨j', r⟩ := div_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega) (fun z => fine (.inl z)) (fun z w => fine (.inr ⟨z, w⟩))
  exact .now base r (folds f some_ _ (show s.left - 1 < 2 ^ 32 by omega) good.fits)

theorem mod_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [18]) {a b : UInt64} (sa : at64 s.mem (s.top - 16) = a) (sb : at64 s.mem (s.top - 8) = b) (fine : b ≠ 0) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (.number (Int64.ofInt (a.toInt64.toInt.tmod b.toInt64.toInt)).toUInt64)) := by
  have left := f.left
  refine starts base f code fun good => ?_
  subst sa; subst sb
  obtain ⟨j', r⟩ := mod_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega) fine
  exact .now base r (folds f some_ _ (show s.left - 1 < 2 ^ 32 by omega) good.fits)

/-- The first ones of what stands at `p`. What is asked for more than there is stays whole. -/
theorem first_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [21]) {n p : Nat} {k : UInt64} (sa : at64 s.mem (s.top - 16) = slice n p) (sb : at64 s.mem (s.top - 8) = k)
    (up : ¬ k.toInt64 < 0) (sn : n < 2 ^ 31) (sp : p < 2 ^ 32) :
    Ends base (head base s j) (fun t => t.next = s.next + 4 ∧ t.top = s.top - 16 + 8 ∧ Did g 0 (s.top - 16) s t ∧ at64 t.mem (s.top - 16) = slice (min k.toNat n) p) := by
  have left := f.left; have small := f.small; have low := f.low; have heap := f.heap; have even := f.even
  refine starts base f code fun good => ?_
  obtain ⟨j', r⟩ := first_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega)
  have one : at64 s.mem (s.top - 16) >>> ((32 : UInt64) % 64) = .ofNat n := by rw [sa]; exact slice_high sp (by omega)
  have low_ : (at64 s.mem (s.top - 16)).toUInt32 = .ofNat p := by rw [sa]; exact slice_low sp (by omega)
  have fits : s.top + 8 ≤ s.heap := good.fits
  have asks : (at64 s.mem (s.top - 8)).toInt64 < (at64 s.mem (s.top - 16) >>> ((32 : UInt64) % 64)).toInt64 ↔ k.toNat < n := by rw [one, sb]; exact signed_lt up (by omega)
  by_cases less : k.toNat < n
  · have is : at64 s.mem (s.top - 8) <<< ((32 : UInt64) % 64) ||| (at64 s.mem (s.top - 16)).toUInt32.toUInt64 = slice (min k.toNat n) p := by
      rw [low_, sb, Nat.min_eq_left (by omega), ← slice_is sp (by omega), ← high_only (by omega), ofNat_back]
    have r := r.trans (Reaches.of_eq (congrArg (fun t => head base t j') (ite_eq_left (asks.mpr less))))
    refine .now base r ?_
    have := folds f some_ (next := s.next + 4) (left := s.left - 1) (slice (min k.toNat n) p) (show s.left - 1 < 2 ^ 32 by omega) fits
    have at_ := this.is
    rw [Stands] at at_
    unfold fold
    dsimp only
    rw [is]
    exact ⟨rfl, this.top, this.did, at_⟩
  · have r := r.trans (Reaches.of_eq (congrArg (fun t => head base t j') (ite_eq_right (fun h => less (asks.mp h)))))
    refine .now base r ⟨rfl, show s.top - 8 = _ by omega, drops f _ (show s.left - 1 < 2 ^ 32 by omega) rfl rfl rfl (show s.frame ≤ s.top - 8 by omega) (show s.top - 8 ≤ s.top by omega) (show (s.top - 8) % 8 = 0 by omega), ?_⟩
    rw [Nat.min_eq_right (by omega)]
    exact sa

end Engine
