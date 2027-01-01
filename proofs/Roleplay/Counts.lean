import Roleplay.Limits

/-! Numbers of 64 bits count like whole numbers as long as they stay within the limits of the language, and what is worked out for each sign has room for all that can come of it. -/

namespace Roleplay.File

theorem int_range (a : UInt64) : -2 ^ 63 ≤ int a ∧ int a < 2 ^ 63 := ⟨a.toInt64.le_toInt, a.toInt64.toInt_lt⟩

theorem int_inj {a b : UInt64} (h : int a = int b) : a = b := by
  have := Int64.toInt_inj.mp h
  simpa using congrArg Int64.toUInt64 this

theorem int_nothing : int nothing = -2 ^ 63 := by decide

theorem not_nothing {a : UInt64} (h : -2 ^ 63 < int a) : a ≠ nothing := by
  rintro rfl
  rw [int_nothing] at h; omega

theorem above_nothing {a : UInt64} (h : a ≠ nothing) : -2 ^ 63 < int a := by
  have := (int_range a).1
  by_cases is : int a = -2 ^ 63
  · exact absurd (int_inj (is.trans int_nothing.symm)) h
  · omega

theorem small {v : Int} (low : -2 ^ 63 ≤ v) (high : v < 2 ^ 63) : v.bmod (2 ^ 64) = v := by
  apply Int.bmod_eq_of_le <;> omega

theorem int_of {v : Int} (low : -2 ^ 63 ≤ v) (high : v < 2 ^ 63) : int (Int64.ofInt v).toUInt64 = v := by
  simp only [int, Int64.toInt64_toUInt64, Int64.toInt_ofInt]
  exact small low high

theorem int_add {a b : UInt64} (low : -2 ^ 63 ≤ int a + int b) (high : int a + int b < 2 ^ 63) : int (a + b) = int a + int b := by
  have : int (a + b) = (int a + int b).bmod (2 ^ 64) := by simp [int]
  rw [this, small low high]

theorem int_sub {a b : UInt64} (low : -2 ^ 63 ≤ int a - int b) (high : int a - int b < 2 ^ 63) : int (a - b) = int a - int b := by
  have : int (a - b) = (int a - int b).bmod (2 ^ 64) := by simp [int]
  rw [this, small low high]

theorem int_mul {a b : UInt64} (low : -2 ^ 63 ≤ int a * int b) (high : int a * int b < 2 ^ 63) : int (a * b) = int a * int b := by
  have : int (a * b) = (int a * int b).bmod (2 ^ 64) := by simp [int]
  rw [this, small low high]

theorem int_nat (a : UInt64) : int a = (a.toNat : Int).bmod (2 ^ 64) := by
  simp [int, UInt64.toInt64, Int64.toInt, BitVec.toInt_eq_toNat_bmod]
  rfl

theorem int_count {n : Nat} (h : n < 2 ^ 63) : int (.ofNat n) = n := by
  rw [int_nat, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
  exact small (by omega) (by omega)

theorem nat_int {a : UInt64} (h : 0 ≤ int a) : (a.toNat : Int) = int a := by
  have := a.toNat_lt
  have e := int_nat a
  rw [Int.bmod_def] at e
  split at e <;> omega

theorem int_zero {a : UInt64} : int a = 0 ↔ a = 0 := ⟨fun h => int_inj (by rw [h]; decide), fun h => by rw [h]; decide⟩

/-! ## The smallest and the largest -/

theorem least_le : ∀ (all : List Int) (a x : Int), x ∈ a :: all → least a all ≤ x
  | [], a, x, h => by simp at h; simp [least, h]
  | b :: all, a, x, h => by
    have step : least a (b :: all) = least (min a b) all := rfl
    rw [step]
    rcases List.mem_cons.mp h with rfl | h
    · have := least_le all (min x b) (min x b) (by simp); omega
    · rcases List.mem_cons.mp h with rfl | h
      · have := least_le all (min a x) (min a x) (by simp); omega
      · exact least_le all _ x (by simp [h])

theorem le_greatest : ∀ (all : List Int) (a x : Int), x ∈ a :: all → x ≤ greatest a all
  | [], a, x, h => by simp at h; simp [greatest, h]
  | b :: all, a, x, h => by
    have step : greatest a (b :: all) = greatest (max a b) all := rfl
    rw [step]
    rcases List.mem_cons.mp h with rfl | h
    · have := le_greatest all (max x b) (max x b) (by simp); omega
    · rcases List.mem_cons.mp h with rfl | h
      · have := le_greatest all (max a x) (max a x) (by simp); omega
      · exact le_greatest all _ x (by simp [h])

theorem within_is {low high : Int} (h : within low high = true) : -9007199254740991 ≤ low ∧ high ≤ 9007199254740991 := by
  simp only [within, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

theorem corners_hold {low high v : Int} {all : List Int} {f : Fit} (is : corners low high all = some f)
    (from_ : ∃ x ∈ low :: all, x ≤ v) (to_ : ∃ x ∈ high :: all, v ≤ x) : -2 ^ 63 < v ∧ v < 2 ^ 63 ∧ ∀ b, int b = v → f.holds (.number b) := by
  obtain ⟨x, hx, xv⟩ := from_
  obtain ⟨y, hy, vy⟩ := to_
  have := least_le all low x hx
  have := le_greatest all high y hy
  simp only [corners] at is
  split at is
  · rename_i inside
    have inside := within_is inside
    simp only [Option.some.injEq] at is
    subst is
    refine ⟨by omega, by omega, fun b hb => ?_⟩
    simp only [Fit.holds]
    exact ⟨b, rfl, .inr ⟨not_nothing (by omega), by omega, by omega, by simp⟩⟩
  · contradiction

theorem mul_from {l h x y : Int} (lx : l ≤ x) (xh : x ≤ h) : (l * y ≤ x * y ∨ h * y ≤ x * y) ∧ (x * y ≤ l * y ∨ x * y ≤ h * y) := by
  rcases Int.le_total 0 y with s | s
  · exact ⟨.inl (Int.mul_le_mul_of_nonneg_right lx s), .inr (Int.mul_le_mul_of_nonneg_right xh s)⟩
  · exact ⟨.inr (Int.mul_le_mul_of_nonpos_right xh s), .inl (Int.mul_le_mul_of_nonpos_right lx s)⟩

theorem mul_between {l h l' h' x y : Int} (lx : l ≤ x) (xh : x ≤ h) (ly : l' ≤ y) (yh : y ≤ h') :
    (∃ c ∈ [l * l', l * h', h * l', h * h'], c ≤ x * y) ∧ (∃ c ∈ [l * l', l * h', h * l', h * h'], x * y ≤ c) := by
  have a := mul_from (y := y) lx xh
  have b := mul_from (y := l) ly yh
  have c := mul_from (y := h) ly yh
  simp only [Int.mul_comm _ l, Int.mul_comm _ h] at b c
  have a' := a; simp only [Int.mul_comm x y] at a' ⊢
  constructor
  · rcases a'.1 with s | s
    · rcases b.1 with t | t
      · exact ⟨l * l', by simp, by omega⟩
      · exact ⟨l * h', by simp, by omega⟩
    · rcases c.1 with t | t
      · exact ⟨h * l', by simp, by omega⟩
      · exact ⟨h * h', by simp, by omega⟩
  · rcases a'.2 with s | s
    · rcases b.2 with t | t
      · exact ⟨l * l', by simp, by omega⟩
      · exact ⟨l * h', by simp, by omega⟩
    · rcases c.2 with t | t
      · exact ⟨h * l', by simp, by omega⟩
      · exact ⟨h * h', by simp, by omega⟩

/-! ## Dividing -/

theorem tdiv_mono {a b c : Int} (h : a ≤ b) (pos : 0 < c) : a.tdiv c ≤ b.tdiv c := Int.tdiv_le_tdiv pos h

/-- For a number above zero, dividing by more gives less. -/
theorem tdiv_by {x y y' : Int} (nonneg : 0 ≤ x) (pos : 0 < y) (h : y ≤ y') : x.tdiv y' ≤ x.tdiv y := by
  rw [Int.tdiv_eq_ediv_of_nonneg nonneg, Int.tdiv_eq_ediv_of_nonneg nonneg]
  have a := Int.ediv_mul_le x (b := y') (by omega)
  apply (Int.le_ediv_iff_mul_le pos).mpr
  have b : 0 ≤ x / y' := Int.ediv_nonneg nonneg (by omega)
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h b) a

theorem tdiv_above {l h x y a b : Int} (lx : l ≤ x) (xh : x ≤ h) (pos : 0 < a) (ay : a ≤ y) (yb : y ≤ b) :
    (l.tdiv a ≤ x.tdiv y ∨ l.tdiv b ≤ x.tdiv y) ∧ (x.tdiv y ≤ h.tdiv a ∨ x.tdiv y ≤ h.tdiv b) := by
  have m1 := tdiv_mono lx pos
  have m2 := tdiv_mono (c := b) lx (by omega)
  have m3 := tdiv_mono xh pos
  have m4 := tdiv_mono (c := b) xh (by omega)
  rcases Int.le_total 0 x with s | s
  · have := tdiv_by s pos ay
    have := tdiv_by s (by omega) yb
    exact ⟨.inr (by omega), .inl (by omega)⟩
  · have := tdiv_by (x := -x) (by omega) pos ay
    have := tdiv_by (x := -x) (by omega) (by omega) yb
    simp only [Int.neg_tdiv] at *
    exact ⟨.inl (by omega), .inr (by omega)⟩

theorem tdiv_between {l h l' h' x y : Int} (lx : l ≤ x) (xh : x ≤ h) (ly : l' ≤ y) (yh : y ≤ h') (not : y ≠ 0) :
    (∃ e ∈ ends l' h', ∃ c ∈ [l.tdiv e, h.tdiv e], c ≤ x.tdiv y) ∧ (∃ e ∈ ends l' h', ∃ c ∈ [l.tdiv e, h.tdiv e], x.tdiv y ≤ c) := by
  have mem : ∀ e, e = l' ∨ e = -1 ∨ e = 1 ∨ e = h' → e ≠ 0 → l' ≤ e → e ≤ h' → e ∈ ends l' h' := by
    intro e h1 h2 h3 h4
    simp only [ends, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
    exact ⟨h1, h2, h3, h4⟩
  rcases Int.lt_or_gt_of_ne not with s | s
  · have b : ∃ b, b ∈ ends l' h' ∧ b < 0 ∧ y ≤ b := by
      by_cases t : h' < 0
      · exact ⟨h', mem _ (by simp) (by omega) (by omega) (by omega), t, yh⟩
      · exact ⟨-1, mem _ (by simp) (by omega) (by omega) (by omega), by omega, by omega⟩
    obtain ⟨b, hb, neg, yb⟩ := b
    have ha := mem l' (by simp) (by omega) (by omega) (by omega)
    have k := tdiv_above (l := l) (h := h) (x := x) (a := -b) (y := -y) (b := -l') lx xh (by omega) (by omega) (by omega)
    simp only [Int.tdiv_neg] at k
    constructor
    · rcases k.2 with k | k
      · exact ⟨b, hb, h.tdiv b, by simp, by omega⟩
      · exact ⟨l', ha, h.tdiv l', by simp, by omega⟩
    · rcases k.1 with k | k
      · exact ⟨b, hb, l.tdiv b, by simp, by omega⟩
      · exact ⟨l', ha, l.tdiv l', by simp, by omega⟩
  · have a : ∃ a, a ∈ ends l' h' ∧ 0 < a ∧ a ≤ y := by
      by_cases t : 0 < l'
      · exact ⟨l', mem _ (by simp) (by omega) (by omega) (by omega), t, ly⟩
      · exact ⟨1, mem _ (by simp) (by omega) (by omega) (by omega), by omega, by omega⟩
    obtain ⟨a, ha, pos, ay⟩ := a
    have hb := mem h' (by simp) (by omega) (by omega) (by omega)
    have k := tdiv_above lx xh pos ay yh
    constructor
    · rcases k.1 with k | k
      · exact ⟨a, ha, l.tdiv a, by simp, k⟩
      · exact ⟨h', hb, l.tdiv h', by simp, k⟩
    · rcases k.2 with k | k
      · exact ⟨a, ha, h.tdiv a, by simp, k⟩
      · exact ⟨h', hb, h.tdiv h', by simp, k⟩

theorem tmod_between {l h l' h' x y : Int} (lx : l ≤ x) (xh : x ≤ h) (ly : l' ≤ y) (yh : y ≤ h') (not : y ≠ 0) :
    max (min l 0) (-(max h' (-l') - 1)) ≤ x.tmod y ∧ x.tmod y ≤ min (max h 0) (max h' (-l') - 1) := by
  have abs := Int.natAbs_tmod x y
  have less : x.natAbs % y.natAbs < y.natAbs := Nat.mod_lt _ (by omega)
  have more := Nat.mod_le x.natAbs y.natAbs
  have sign : (0 ≤ x → 0 ≤ x.tmod y) ∧ (x ≤ 0 → x.tmod y ≤ 0) := by
    refine ⟨fun s => Int.tmod_nonneg y s, fun s => ?_⟩
    have := Int.tmod_nonneg (a := -x) y (by omega)
    rw [Int.neg_tmod] at this; omega
  rcases Int.le_total 0 x with s | s
  · have := sign.1 s; omega
  · have := sign.2 s; omega

/-! ## Digits -/

theorem digits_grow : ∀ (b a : Nat), a ≤ b → (digits a).length ≤ (digits b).length
  | b, a, h => by
    unfold digits
    by_cases hb : b < 10
    · rw [ite_eq_left hb, ite_eq_left (by omega)]; simp
    · rw [ite_eq_right hb]
      by_cases ha : a < 10
      · rw [ite_eq_left ha]; simp
      · rw [ite_eq_right ha]
        have := digits_grow (b / 10) (a / 10) (by omega)
        simpa using this
termination_by b => b

theorem digits_some (n : Nat) : 1 ≤ (digits n).length := by
  unfold digits; split <;> simp

theorem written_width {a : UInt64} (not : a ≠ nothing) : (written a).length = width (int a) := by
  have low := above_nothing not
  have high := (int_range a).2
  simp only [written, width]
  have s : a.toInt64 < 0 ↔ int a < 0 := by rw [Int64.lt_iff_toInt_lt]; simp [int]
  by_cases neg : int a < 0
  · rw [ite_eq_left (s.mpr neg), ite_eq_left neg]
    have z : int 0 = 0 := by decide
    have e : int (0 - a) = - int a := by rw [int_sub] <;> omega
    have := nat_int (a := 0 - a) (by omega)
    rw [show (0 - a).toNat = (int a).natAbs by omega]
    simp; omega
  · rw [ite_eq_right (mt s.mp neg), ite_eq_right neg]
    have := nat_int (a := a) (by omega)
    rw [show a.toNat = (int a).natAbs by omega]; simp

theorem width_between {l h x : Int} (lx : l ≤ x) (xh : x ≤ h) :
    (if l ≤ 0 ∧ 0 ≤ h then 1 else min (width l) (width h)) ≤ width x ∧ width x ≤ max (width l) (width h) := by
  have up := fun (_ : 0 ≤ x) => digits_grow h.natAbs x.natAbs (by omega)
  have down := fun (_ : x < 0) => digits_grow l.natAbs x.natAbs (by omega)
  have up' := fun (_ : 0 ≤ l) => digits_grow x.natAbs l.natAbs (by omega)
  have down' := fun (_ : h ≤ 0) => digits_grow x.natAbs h.natAbs (by omega)
  have := digits_some x.natAbs
  simp only [width]
  constructor
  · split
    · split <;> omega
    · by_cases pos : 0 ≤ l
      · have := up' pos; rw [ite_eq_right (by omega), ite_eq_right (c := x < 0) (by omega)]; omega
      · have := down' (by omega); rw [ite_eq_left (c := x < 0) (by omega), ite_eq_left (c := h < 0) (by omega)]; omega
  · by_cases pos : 0 ≤ x
    · have := up pos; rw [ite_eq_right (c := x < 0) (by omega), ite_eq_right (c := h < 0) (by omega)]; omega
    · have := down (by omega); rw [ite_eq_left (c := x < 0) (by omega), ite_eq_left (c := l < 0) (by omega)]; omega

end Roleplay.File
