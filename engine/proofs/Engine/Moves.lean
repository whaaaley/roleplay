import Engine.Memory

/-! Copying within the memory, and what is the same afterwards. -/

namespace Engine
open Wasm

/-- The bytes from `to_` on are in `n` what those from `from_` on are in `m`. -/
def Moved (m n : Mem) (from_ to_ bytes : Nat) : Prop := ∀ i, i < bytes → n.bytes (to_ + i) = m.bytes (from_ + i)

theorem Moved.at64 {m n : Mem} {a b : Nat} (h : Moved m n a b 8) (sa : a < 2 ^ 32) (sb : b < 2 ^ 32) : at64 n b = at64 m a := by
  unfold Engine.at64 Mem.read64
  rw [small32 sa, small32 sb]
  have h0 := h 0 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem Moved.at32 {m n : Mem} {a b : Nat} (h : Moved m n a b 4) (sa : a < 2 ^ 32) (sb : b < 2 ^ 32) : at32 n b = at32 m a := by
  unfold Engine.at32 Mem.read32
  rw [small32 sa, small32 sb]
  have h0 := h 0 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega)]

theorem Moved.part {m n : Mem} {a b bytes : Nat} (h : Moved m n a b bytes) (at_ few : Nat) (fits : at_ + few ≤ bytes) : Moved m n (a + at_) (b + at_) few := by
  intro i l
  have := h (at_ + i) (by omega)
  rwa [← Nat.add_assoc, ← Nat.add_assoc] at this

theorem write64_twice (m : Mem) (a : UInt32) (v w : UInt64) : (m.write64 a v).write64 a w = m.write64 a w := by
  unfold Mem.write64
  simp only [Mem.mk.injEq, true_and]
  funext i
  split_ifs <;> rfl

theorem write64_moved (m : Mem) {a b : Nat} (sa : a < 2 ^ 32) (sb : b < 2 ^ 32) : Moved m (m.write64 (.ofNat b) (at64 m a)) a b 8 := by
  intro i l
  unfold at64 Mem.write64 Mem.read64
  simp only [small32 sa, small32 sb]
  interval_cases i <;> simp <;> (apply UInt8.toBitVec_inj.mp; ext k hk; simp; interval_cases k <;> simp)

theorem write32_moved (m : Mem) {a b : Nat} (sa : a < 2 ^ 32) (sb : b < 2 ^ 32) : Moved m (m.write32 (.ofNat b) (at32 m a)) a b 4 := by
  intro i l
  unfold at32 Mem.write32 Mem.read32
  simp only [small32 sa, small32 sb]
  interval_cases i <;> simp <;> (apply UInt8.toBitVec_inj.mp; ext k hk; simp; interval_cases k <;> simp)

/-- The last of so many values of 64 bits is copied first. Both places are those behind the end. -/
def copies : Nat → Mem → Nat → Nat → Mem
  | 0, m, _, _ => m
  | n + 1, m, from_, to_ => copies n (m.write64 (.ofNat (to_ - 8)) (at64 m (from_ - 8))) (from_ - 8) (to_ - 8)

theorem copies_pages (n : Nat) : ∀ m from_ to_, (copies n m from_ to_).pages = m.pages := by
  induction n with
  | zero => intros; rfl
  | succ n more => intros; exact (more _ _ _).trans (write64_pages _ _ _)

theorem copies_same (n : Nat) : ∀ m from_ to_ low high, to_ < 2 ^ 32 → 8 * n ≤ to_ → high ≤ to_ - 8 * n ∨ to_ ≤ low → Same m (copies n m from_ to_) low high := by
  induction n with
  | zero => intros; exact fun _ _ _ => rfl
  | succ n more =>
    intro m from_ to_ low high small room apart
    exact (write64_same m (by omega) _ (by omega)).trans (more _ _ _ _ _ (by omega) (by omega) (by omega))

theorem copies_moved (n : Nat) : ∀ m from_ to_, from_ < 2 ^ 32 → to_ < 2 ^ 32 → 8 * n ≤ from_ → from_ + 8 * n ≤ to_ →
    Moved m (copies n m from_ to_) (from_ - 8 * n) (to_ - 8 * n) (8 * n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ i l; omega
  | succ n more =>
    intro m from_ to_ sf st rf apart i l
    unfold copies
    by_cases last : i < 8 * n
    · have h := more (m.write64 (.ofNat (to_ - 8)) (at64 m (from_ - 8))) (from_ - 8) (to_ - 8) (by omega) (by omega) (by omega) (by omega) i last
      rw [show from_ - 8 - 8 * n = from_ - 8 * (n + 1) by omega, show to_ - 8 - 8 * n = to_ - 8 * (n + 1) by omega] at h
      rw [h]
      exact write64_same m (by omega) _ (low := 0) (high := to_ - 8) (.inl (by omega)) _ (by omega) (by omega)
    · rw [copies_same n _ _ _ (to_ - 8) to_ (by omega) (by omega) (.inr (by omega)) _ (by omega) (by omega)]
      have h := write64_moved m (a := from_ - 8) (b := to_ - 8) (by omega) (by omega) (i - 8 * n) (by omega)
      rwa [show to_ - 8 + (i - 8 * n) = to_ - 8 * (n + 1) + i by omega, show from_ - 8 + (i - 8 * n) = from_ - 8 * (n + 1) + i by omega] at h

/-- So many numbers of 32 bits are copied, the first one first. -/
def copies32 : Nat → Mem → Nat → Nat → Mem
  | 0, m, _, _ => m
  | n + 1, m, from_, to_ => copies32 n (m.write32 (.ofNat to_) (at32 m from_)) (from_ + 4) (to_ + 4)

theorem copies32_pages (n : Nat) : ∀ m from_ to_, (copies32 n m from_ to_).pages = m.pages := by
  induction n with
  | zero => intros; rfl
  | succ n more => intros; exact (more _ _ _).trans (write32_pages _ _ _)

theorem copies32_same (n : Nat) : ∀ m from_ to_ low high, to_ + 4 * n < 2 ^ 32 → high ≤ to_ ∨ to_ + 4 * n ≤ low → Same m (copies32 n m from_ to_) low high := by
  induction n with
  | zero => intros; exact fun _ _ _ => rfl
  | succ n more =>
    intro m from_ to_ low high small apart
    exact (write32_same m (by omega) _ (by omega)).trans (more _ _ _ _ _ (by omega) (by omega))

theorem copies32_moved (n : Nat) : ∀ m from_ to_, from_ + 4 * n < 2 ^ 32 → to_ + 4 * n < 2 ^ 32 → from_ + 4 * n ≤ to_ ∨ to_ + 4 * n ≤ from_ →
    Moved m (copies32 n m from_ to_) from_ to_ (4 * n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ i l; omega
  | succ n more =>
    intro m from_ to_ sf st apart i l
    unfold copies32
    by_cases first : i < 4
    · rw [copies32_same n _ _ _ 0 (to_ + 4) (by omega) (.inl (by omega)) _ (by omega) (by omega)]
      exact write32_moved m (by omega) (by omega) i first
    · have h := more (m.write32 (.ofNat to_) (at32 m from_)) (from_ + 4) (to_ + 4) (by omega) (by omega) (by omega) (i - 4) (by omega)
      rw [show to_ + 4 + (i - 4) = to_ + i by omega, show from_ + 4 + (i - 4) = from_ + i by omega] at h
      rw [h]
      exact write32_same m (by omega) _ (low := from_ + 4) (high := from_ + 4 * (n + 1)) (by omega) _ (by omega) (by omega)

/-- Down to the next place that 8 divides. -/
theorem evens {n : Nat} (h : n < 2 ^ 32) : UInt32.ofNat n &&& 4294967288 = .ofNat (n / 8 * 8) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, small32 h, small32 (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show n / 8 * 8 = (n >>> 3) <<< 3 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases big : 32 ≤ i
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) big))]
    simp only [Bool.false_and]
    rw [show 3 + (i - 3) = i by omega, Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) big))]; simp
  · have : i < 32 := by omega
    interval_cases i <;> simp <;> (intro _; decide)

end Engine
