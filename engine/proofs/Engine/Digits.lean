import Engine.Lists

/-! A number becomes a text. Its last digit is written first. -/

namespace Engine
open Wasm Wasm.SmallStep

variable {α : Type} (base : MachineStore α)

/-- The digits of a number, as letters. 48 is the letter 0. -/
def digits (n : Nat) : List Nat := if n < 10 then [48 + n] else digits (n / 10) ++ [48 + n % 10]

/-- These letters stand there. -/
def Letters (m : Mem) (p : Nat) (l : List Nat) : Prop := ∀ i (h : i < l.length), at32 m (p + 4 * i) = .ofNat l[i]

theorem digits_some (n : Nat) : 0 < (digits n).length := by rw [digits]; split <;> simp

theorem digits_few : ∀ k n, n < 10 ^ (k + 1) → (digits n).length ≤ k + 1 := by
  intro k
  induction k with
  | zero => intro n h; rw [digits, ite_eq_left (by omega)]; simp
  | succ k more =>
    intro n h
    rw [digits]
    split
    · simp
    · have := more (n / 10) (by rw [pow_succ] at h; omega)
      simp; omega

theorem Letters.snoc {m : Mem} {p : Nat} {l : List Nat} {c : Nat} (h : Letters m p l) (last : at32 m (p + 4 * l.length) = .ofNat c) : Letters m p (l ++ [c]) := by
  intro i l'
  rw [List.length_append, List.length_singleton] at l'
  by_cases early : i < l.length
  · rw [List.getElem_append_left early]; exact h i early
  · have : i = l.length := by omega
    subst this; simpa using last

theorem Letters.cons {m : Mem} {p : Nat} {l : List Nat} {c : Nat} (h : Letters m (p + 4) l) (first : at32 m p = .ofNat c) : Letters m p (c :: l) := by
  intro i l'
  cases i with
  | zero => simpa using first
  | succ i => have := h i (by simpa using l'); rw [show p + 4 + 4 * i = p + 4 * (i + 1) by omega] at this; simpa using this

theorem Letters.same {m n : Mem} {p : Nat} {l : List Nat} (h : Letters m p l) (small : p + 4 * l.length < 2 ^ 32) (s : Same m n p (p + 4 * l.length)) : Letters n p l :=
  fun i l' => ((s.within (by omega) (by omega)).at32 (by omega)).trans (h i l')

def digitsBody : Wasm.Program := [.localGet 2, .const 4, .sub, .localSet 2, .localGet 6, .const 1, .add, .localSet 6, .localGet 2, .const 48, .localGet 10, .constI64 10, .remUI64, .wrapI64, .add, .store32 0, .localGet 10, .constI64 10, .divUI64, .localSet 10, .localGet 10, .eqzI64, .eqz, .br_if 0]

theorem ten (v : Nat) (h : v < 2 ^ 64) : UInt64.ofNat v / 10 = .ofNat (v / 10) ∧ (UInt64.ofNat v % 10).toUInt32 + 48 = .ofNat (48 + v % 10) := by
  constructor
  · apply UInt64.toNat_inj.mp; rw [UInt64.toNat_div, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, show (10 : UInt64).toNat = 10 from rfl]; omega
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h, small32 (by omega), show (10 : UInt64).toNat = 10 from rfl, show (48 : UInt32).toNat = 48 from rfl]; omega

theorem digits_loop (after : Wasm.Program) (c : ControlFrame) : ∀ (v : Nat) (s : Now) (j : Junk) (k : Nat), v < 2 ^ 64 → 4 * (digits v).length ≤ s.heap → s.heap < 2 ^ 32 → s.heap ≤ s.mem.pages * 65536 →
    ∃ m j', m.pages = s.mem.pages ∧ j'.n = .ofNat (k + (digits v).length) ∧ j'.a = j.a ∧ Same s.mem m 0 (s.heap - 4 * (digits v).length) ∧ (∀ high, Same s.mem m s.heap high) ∧
      Letters m (s.heap - 4 * (digits v).length) (digits v) ∧
      Reaches (within base s { j with n := .ofNat k, b := .ofNat v } digitsBody [] [loopIn digitsBody after, c])
        (within base { s with heap := s.heap - 4 * (digits v).length, mem := m } j' after [] [c]) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v more =>
    intro s j k small room few inside
    have some_ := digits_some v
    have goes : Reaches (within base s { j with n := .ofNat k, b := .ofNat v } digitsBody [] [loopIn digitsBody after, c])
        (within base { s with heap := s.heap - 4, mem := s.mem.write32 (.ofNat (s.heap - 4)) (.ofNat (48 + v % 10)) } { j with n := .ofNat (k + 1), b := .ofNat (v / 10) }
          [.br_if 0] [.i32 (if (if UInt64.ofNat (v / 10) = 0 then (1 : UInt32) else 0) = 0 then 1 else 0)] [loopIn digitsBody after, c]) := by
      unfold within
      rw [show digitsBody = [.localGet 2, .const 4, .sub, .localSet 2, .localGet 6, .const 1, .add, .localSet 6, .localGet 2, .const 48, .localGet 10, .constI64 10, .remUI64, .wrapI64, .add, .store32 0, .localGet 10, .constI64 10, .divUI64, .localSet 10, .localGet 10, .eqzI64, .eqz, .br_if 0] from rfl]
      walks
      refine Reaches.head (Step.remUI64 (by decide)) ?_
      walks
      rw [four_off (by omega), (ten v small).2]
      refine Reaches.head (Step.store32 rfl (reads32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega))) ?_
      rw [UInt32.add_zero]
      walks
      refine Reaches.head (Step.divUI64 (by decide)) ?_
      rw [(ten v small).1]
      walks
      refine Reaches.of_eq ?_
      rw [show (1 : UInt32) + .ofNat k = .ofNat (k + 1) from add_ofNat k 1]
      rfl
    have wrote := at32_write32 s.mem (s.heap - 4) (.ofNat (48 + v % 10))
    by_cases last : v < 10
    · have is : digits v = [48 + v] := by rw [digits, ite_eq_left last]
      rw [is]
      refine ⟨s.mem.write32 (.ofNat (s.heap - 4)) (.ofNat (48 + v % 10)), { j with n := .ofNat (k + 1), b := .ofNat (v / 10) }, rfl, rfl, rfl,
        write32_same _ (by omega) _ (.inl (by simp)), fun high => write32_same _ (by omega) _ (.inr (by omega)), ?_, goes.trans ?_⟩
      · intro i l
        have : i = 0 := by simpa using l
        subst this
        simpa [Nat.mod_eq_of_lt last] using wrote
      · unfold within
        rw [show v / 10 = 0 by omega]
        refine Reaches.head Step.brIfZero ?_
        walks
        exact ⟨_, .refl _⟩
    · have is : digits v = digits (v / 10) ++ [48 + v % 10] := by rw [digits, ite_eq_right last]
      have long : (digits v).length = (digits (v / 10)).length + 1 := by rw [is]; simp
      obtain ⟨m, j', pages, count, kept, before, behind, letters, r⟩ := more (v / 10) (by omega) { s with heap := s.heap - 4, mem := s.mem.write32 (.ofNat (s.heap - 4)) (.ofNat (48 + v % 10)) } j (k + 1)
        (by omega) (by dsimp only; omega) (by dsimp only; omega) (by simp only [write32_pages]; omega)
      dsimp only at before behind letters r pages
      have place : s.heap - 4 - 4 * (digits (v / 10)).length = s.heap - 4 * (digits v).length := by omega
      rw [place] at before letters r
      refine ⟨m, j', pages, ?_, kept, (write32_same _ (by omega) _ (.inl (by omega))).trans before, fun high => (write32_same _ (by omega) _ (.inr (by omega))).trans ((behind high).within (by omega) (le_refl _)), ?_, (goes.trans ?_).trans r⟩
      · rw [count, long]; congr 1; omega
      · refine (congrArg (Letters m _) is).mpr (Letters.snoc letters ?_)
        rw [show s.heap - 4 * (digits v).length + 4 * (digits (v / 10)).length = s.heap - 4 by omega]
        exact ((behind s.heap).within (le_refl _) (by omega) |>.at32 (by omega)).trans wrote
      · unfold within
        have more_ : UInt64.ofNat (v / 10) ≠ 0 := fun z => by have := congrArg UInt64.toNat z; rw [UInt64.toNat_ofNat'] at this; simp at this; omega
        rw [ite_eq_right more_]
        exact Reaches.head (Step.brIf (by decide) rfl) (Reaches.of_eq rfl)

/-- A number as it is written, with 45, the minus, before one below zero. -/
def written (a : UInt64) : List Nat := if a.toInt64 < 0 then 45 :: digits (0 - a).toNat else digits a.toNat

theorem written_few (a : UInt64) : (written a).length ≤ 21 := by
  have h : ∀ v : UInt64, (digits v.toNat).length ≤ 20 := fun v => digits_few 19 _ (lt_trans v.toNat_lt (by decide))
  unfold written
  split
  · have := h (0 - a); rw [List.length_cons]; omega
  · have := h a; omega

theorem zero_signed : (0 : UInt64).toInt64 = 0 := rfl

/-- What is left to do once all letters are there. -/
theorem digits_end (s : Now) (j : Junk) (r : Wasm.Program) (n : Nat) (few : n < 2 ^ 32) (fits : 8 ≤ s.top) (room : s.top ≤ s.heap) (small : s.heap < 2 ^ 32) (inside : s.heap ≤ s.mem.pages * 65536) (is : j.n = .ofNat n) :
    Reaches (within base s j [.localGet 4, .const 8, .sub, .localGet 6, .extendUI32, .constI64 32, .shlI64, .localGet 2, .extendUI32, .orI64, .store64 0, .localGet 2, .const 4294967288, .and, .localSet 2, .br 1] [] [blockControl digitsStep r])
      (head base { s with heap := s.heap / 8 * 8, mem := s.mem.write64 (.ofNat (s.top - 8)) (slice n s.heap) } j) := by
  unfold within
  walks
  rw [is, eight_off fits, slice_is small few]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  rw [evens small]
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  rw [← is]
  rfl

/-- The text stands where things are kept, and its place is the number's own on the stack. -/
theorem digits_step (s : Now) (j : Junk) (good : s.Good) (some_ : 8 ≤ s.top) (low84 : s.top + 84 < 2 ^ 32) :
    (Reaches (within base s { j with op := 13 } dispatch) (gaveUp base s.mem)) ∨ ∃ j' m, s.top + 84 ≤ s.heap ∧ m.pages = s.mem.pages ∧
      Same s.mem m 0 (s.heap - 4 * (written (at64 s.mem (s.top - 8))).length) ∧ (∀ high, Same s.mem m s.heap high) ∧
      Letters m (s.heap - 4 * (written (at64 s.mem (s.top - 8))).length) (written (at64 s.mem (s.top - 8))) ∧
      Reaches (within base s { j with op := 13 } dispatch)
        (head base { s with heap := (s.heap - 4 * (written (at64 s.mem (s.top - 8))).length) / 8 * 8, mem := m.write64 (.ofNat (s.top - 8)) (slice (written (at64 s.mem (s.top - 8))).length (s.heap - 4 * (written (at64 s.mem (s.top - 8))).length)) } j') := by
  have few := written_few (at64 s.mem (s.top - 8))
  have begins : ∃ r, Reaches (within base s { j with op := 13 } dispatch) (within base s { j with op := 13, a := at64 s.mem (s.top - 8) } digitsStep [] [blockControl digitsStep r]) := by
    refine ⟨takesTwo ++ (step 14 addStep ++ (step 15 subStep ++ (step 16 mulStep ++ (step 17 divStep ++ (step 18 modStep ++ (step 19 equalStep ++ (step 20 lessStep ++
      (step 21 firstStep ++ (step 22 sameStep ++ step 23 joinStep))))))))), ?_⟩
    unfold dispatch
    finds1 good some_
    exact ⟨_, .refl _⟩
  obtain ⟨r, begins⟩ := begins
  obtain ⟨low, fits, inside, small⟩ := good
  generalize at64 s.mem (s.top - 8) = a at *
  by_cases full : s.heap < s.top + 84
  · refine .inl (begins.trans ?_)
    unfold within digitsStep
    walks
    rw [show (84 : UInt32) + .ofNat s.top = .ofNat (s.top + 84) from add_ofNat s.top 84]
    refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
    · rw [ite_eq_left ((gt_ofNat low84 small).mpr full)]; decide
    walks
    exact ⟨_, .single .returnFromFunction⟩
  · refine .inr ?_
    have checked : ∀ b : UInt64, b = (if a.toInt64 < 0 then 0 - a else a) → Reaches (within base s { j with op := 13, a := a } digitsStep [] [blockControl digitsStep r])
        (within base s { j with op := 13, n := .ofNat 0, a := a, b := .ofNat b.toNat } digitsBody [] [loopIn digitsBody (digitsStep.drop 15), blockControl digitsStep r]) := by
      intro b is
      unfold within digitsStep
      dsimp only [List.drop]
      walks
      rw [show (84 : UInt32) + .ofNat s.top = .ofNat (s.top + 84) from add_ofNat s.top 84]
      refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
      · rw [ite_eq_right (fun h => full ((gt_ofNat low84 small).mp h))]; decide
      walks
      rw [zero_signed]
      by_cases minus : a.toInt64 < 0
      · rw [ite_eq_left minus] at is
        refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
        · rw [ite_eq_left minus]; decide
        walks
        refine Reaches.head Step.loop (Reaches.of_eq ?_)
        rw [UInt64.ofNat_toNat, is]
        rfl
      · rw [ite_eq_right minus] at is
        refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
        · rw [ite_eq_right minus]; decide
        walks
        refine Reaches.head Step.loop (Reaches.of_eq ?_)
        rw [UInt64.ofNat_toNat, is]
        rfl
    by_cases minus : a.toInt64 < 0
    · have is : written a = 45 :: digits (0 - a).toNat := ite_eq_left minus
      rw [is] at few ⊢
      rw [List.length_cons] at few ⊢
      obtain ⟨m, j', pages, count, kept, before, behind, letters, runs⟩ := digits_loop base (digitsStep.drop 15) (blockControl digitsStep r) (0 - a).toNat s { j with op := 13, a := a } 0 (0 - a).toNat_lt (by omega) small inside
      generalize hl : digits (0 - a).toNat = l at *
      have room : s.top ≤ s.heap - 4 * (l.length + 1) := by omega
      have again : s.heap - 4 * l.length - 4 = s.heap - 4 * (l.length + 1) := by omega
      have minusAt := at32_write32 m (s.heap - 4 * (l.length + 1)) (.ofNat 45)
      refine ⟨{ j' with n := .ofNat (l.length + 1) }, m.write32 (.ofNat (s.heap - 4 * (l.length + 1))) (.ofNat 45), by omega, pages,
        (before.within (le_refl _) (by omega)).trans (write32_same _ (by omega) _ (.inl (le_refl _))), fun high => (behind high).trans (write32_same _ (by omega) _ (.inr (by omega))),
        Letters.cons ?_ minusAt, ((begins.trans (checked (0 - a) (ite_eq_left minus).symm)).trans runs).trans (Reaches.trans ?_
          (digits_end base { s with heap := s.heap - 4 * (l.length + 1), mem := m.write32 (.ofNat (s.heap - 4 * (l.length + 1))) (.ofNat 45) } { j' with n := .ofNat (l.length + 1) } r (l.length + 1) (by omega) some_ room (by dsimp only; omega) (by simp only [write32_pages, pages]; omega) rfl))⟩
      · rw [show s.heap - 4 * (l.length + 1) + 4 = s.heap - 4 * l.length by omega]
        exact letters.same (by omega) (write32_same _ (by omega) _ (.inr (by omega)))
      · unfold within
        rw [show digitsStep.drop 15 = [.localGet 9, .constI64 0, .ltSI64,
  .iff 0 0 [.localGet 2, .const 4, .sub, .localSet 2, .localGet 6, .const 1, .add, .localSet 6, .localGet 2, .const 45, .store32 0] [] [] [], .localGet 4, .const 8,
  .sub, .localGet 6, .extendUI32, .constI64 32, .shlI64, .localGet 2, .extendUI32, .orI64, .store64 0, .localGet 2, .const 4294967288, .and, .localSet 2, .br 1] from rfl]
        dsimp only
        walks
        refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
        · rw [ite_eq_left (show j'.a.toInt64 < (0 : UInt64).toInt64 by rw [kept]; exact minus)]; decide
        walks
        rw [four_off (by omega), again]
        refine Reaches.head (Step.store32 rfl (reads32 (by omega) (show _ ≤ m.pages * 65536 by omega))) ?_
        rw [UInt32.add_zero, count]
        refine Reaches.head (Step.exitControl rfl) ?_
        refine Reaches.of_eq ?_
        rw [show (1 : UInt32) + .ofNat (0 + l.length) = .ofNat (l.length + 1) from by rw [Nat.zero_add]; exact add_ofNat l.length 1]
        rfl
    · have is : written a = digits a.toNat := ite_eq_right minus
      rw [is] at few ⊢
      obtain ⟨m, j', pages, count, kept, before, behind, letters, runs⟩ := digits_loop base (digitsStep.drop 15) (blockControl digitsStep r) a.toNat s { j with op := 13, a := a } 0 a.toNat_lt (by omega) small inside
      generalize hl : digits a.toNat = l at *
      refine ⟨j', m, by omega, pages, before, behind, letters, ((begins.trans (checked a (ite_eq_right minus).symm)).trans runs).trans (Reaches.trans ?_
          (digits_end base { s with heap := s.heap - 4 * l.length, mem := m } j' r l.length (by omega) some_ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by rw [count, Nat.zero_add])))⟩
      unfold within
      rw [show digitsStep.drop 15 = [.localGet 9, .constI64 0, .ltSI64,
  .iff 0 0 [.localGet 2, .const 4, .sub, .localSet 2, .localGet 6, .const 1, .add, .localSet 6, .localGet 2, .const 45, .store32 0] [] [] [], .localGet 4, .const 8,
  .sub, .localGet 6, .extendUI32, .constI64 32, .shlI64, .localGet 2, .extendUI32, .orI64, .store64 0, .localGet 2, .const 4294967288, .and, .localSet 2, .br 1] from rfl]
      dsimp only
      walks
      refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
      · rw [ite_eq_right (show ¬ j'.a.toInt64 < (0 : UInt64).toInt64 by rw [kept]; exact minus)]; decide
      exact Reaches.head (Step.exitControl rfl) (Reaches.of_eq rfl)

end Engine
