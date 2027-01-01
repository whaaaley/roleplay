import Mathlib.Tactic
import Interpreter.Wasm.SmallStep

/-! What is written into the memory is what is read again, and everything beside it stays. Places are natural numbers here. -/

namespace Engine
open Wasm

/-- The number of 64 or 32 bits that begins at this byte. -/
def at64 (m : Mem) (a : Nat) : UInt64 := m.read64 (.ofNat a)
def at32 (m : Mem) (a : Nat) : UInt32 := m.read32 (.ofNat a)

/-- Both are the same from `low` up to `high`. -/
def Same (m n : Mem) (low high : Nat) : Prop := ∀ i, low ≤ i → i < high → n.bytes i = m.bytes i

theorem Same.refl (m : Mem) (low high : Nat) : Same m m low high := fun _ _ _ => rfl
theorem Same.trans {m n o : Mem} {low high : Nat} (a : Same m n low high) (b : Same n o low high) : Same m o low high :=
  fun i l h => (b i l h).trans (a i l h)
theorem Same.within {m n : Mem} {low high low' high' : Nat} (a : Same m n low high) (l : low ≤ low') (h : high' ≤ high) : Same m n low' high' :=
  fun i x y => a i (l.trans x) (y.trans_le h)

theorem small32 {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by simp [UInt32.toNat_ofNat']; omega

theorem Same.at64 {m n : Mem} {a : Nat} (small : a < 2 ^ 32) (same : Same m n a (a + 8)) : at64 n a = at64 m a := by
  unfold Engine.at64 Mem.read64
  rw [small32 small]
  simp only [same a (by omega) (by omega), same (a + 1) (by omega) (by omega), same (a + 2) (by omega) (by omega), same (a + 3) (by omega) (by omega),
    same (a + 4) (by omega) (by omega), same (a + 5) (by omega) (by omega), same (a + 6) (by omega) (by omega), same (a + 7) (by omega) (by omega)]

theorem Same.at32 {m n : Mem} {a : Nat} (small : a < 2 ^ 32) (same : Same m n a (a + 4)) : at32 n a = at32 m a := by
  unfold Engine.at32 Mem.read32
  rw [small32 small]
  simp only [same a (by omega) (by omega), same (a + 1) (by omega) (by omega), same (a + 2) (by omega) (by omega), same (a + 3) (by omega) (by omega)]

theorem write64_same (m : Mem) {a : Nat} (small : a < 2 ^ 32) (v : UInt64) {low high : Nat} (apart : high ≤ a ∨ a + 8 ≤ low) :
    Same m (m.write64 (.ofNat a) v) low high := by
  intro i l h
  unfold Mem.write64
  simp only [small32 small]
  repeat rw [ite_eq_right (by omega)]

theorem write32_same (m : Mem) {a : Nat} (small : a < 2 ^ 32) (v : UInt32) {low high : Nat} (apart : high ≤ a ∨ a + 4 ≤ low) :
    Same m (m.write32 (.ofNat a) v) low high := by
  intro i l h
  unfold Mem.write32
  simp only [small32 small]
  repeat rw [ite_eq_right (by omega)]

/-- The first eight bits are those of the lowest byte. -/
theorem low_byte {n i : Nat} (v : BitVec n) (h : i < n) (eight : i < 8) (wide : 8 < n) : (v % 256#n)[i] = v[i] := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_umod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 256 < 2 ^ n from lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) wide)), show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  simp [eight]

theorem at64_write64 (m : Mem) (a : Nat) (v : UInt64) : at64 (m.write64 (.ofNat a) v) a = v := by
  unfold at64 Mem.read64 Mem.write64
  simp
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp
  interval_cases i <;> simp [low_byte]

theorem at32_write32 (m : Mem) (a : Nat) (v : UInt32) : at32 (m.write32 (.ofNat a) v) a = v := by
  unfold at32 Mem.read32 Mem.write32
  simp
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp
  interval_cases i <;> simp [low_byte]

@[simp] theorem write64_pages (m : Mem) (a : UInt32) (v : UInt64) : (m.write64 a v).pages = m.pages := rfl
@[simp] theorem write32_pages (m : Mem) (a : UInt32) (v : UInt32) : (m.write32 a v).pages = m.pages := rfl

end Engine
