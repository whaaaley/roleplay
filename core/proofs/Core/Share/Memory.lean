import Mathlib.Tactic
import Interpreter.Wasm.Mem

/-! What is written to the memory is read back, and what is written elsewhere changes nothing. Any program with a list could use these. -/

namespace Core
open Wasm

theorem read32_congr {m n : Mem} {a : UInt32} (h : ∀ i < 4, m.bytes (a.toNat + i) = n.bytes (a.toNat + i)) : m.read32 a = n.read32 a := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp_all [Mem.read32]

theorem read64_congr {m n : Mem} {a : UInt32} (h : ∀ i < 8, m.bytes (a.toNat + i) = n.bytes (a.toNat + i)) : m.read64 a = n.read64 a := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp_all [Mem.read64]

theorem write32_bytes {m : Mem} {a v : UInt32} {i : Nat} (h : i < a.toNat ∨ a.toNat + 4 ≤ i) : (m.write32 a v).bytes i = m.bytes i := by
  simp only [Mem.write32]; repeat rw [ite_eq_right (by omega)]

theorem write64_bytes {m : Mem} {a : UInt32} {v : UInt64} {i : Nat} (h : i < a.toNat ∨ a.toNat + 8 ≤ i) : (m.write64 a v).bytes i = m.bytes i := by
  simp only [Mem.write64]; repeat rw [ite_eq_right (by omega)]

theorem low_byte {w : Nat} (h : 8 < w) (x : BitVec w) (i : Nat) (hi : i < w) : (x % 256#w)[i] = (decide (i < 8) && x[i]) := by
  have small : 256 % 2 ^ w = 2 ^ 8 := Nat.mod_eq_of_lt (show 2 ^ 8 < 2 ^ w from Nat.pow_lt_pow_right (by omega) h)
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_umod, BitVec.toNat_ofNat, small]
  exact Nat.testBit_mod_two_pow x.toNat 8 i

theorem read32_write32 (m : Mem) (a v : UInt32) : (m.write32 a v).read32 a = v := by
  simp [Mem.read32, Mem.write32]
  apply UInt32.toBitVec_inj.mp; ext i hi
  interval_cases i <;> simp [low_byte]

set_option maxHeartbeats 2000000 in
theorem read64_write64 (m : Mem) (a : UInt32) (v : UInt64) : (m.write64 a v).read64 a = v := by
  simp [Mem.read64, Mem.write64]
  apply UInt64.toBitVec_inj.mp; ext i hi
  interval_cases i <;> simp [low_byte]

end Core
