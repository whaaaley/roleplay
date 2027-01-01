import Roleplay.Counts

/-! Each sign and word that makes a value of one or two others works for every value within their limits, and what comes of it is within the limits worked out for it. -/

namespace Roleplay.File

theorem yes_holds (b : Bool) : Fit.yes.holds (truth b) := by
  cases b <;> simp only [Fit.yes, Fit.holds, truth]
  · exact ⟨0, rfl, .inr ⟨by decide, by decide, by decide, by simp⟩⟩
  · exact ⟨1, rfl, .inr ⟨by decide, by decide, by decide, by simp⟩⟩

theorem count_holds {l h n : Nat} (ln : l ≤ n) (nh : n ≤ h) (small : h ≤ most) : (Fit.number false l h false).holds (.number (.ofNat n)) := by
  simp only [most] at small
  have := int_count (n := n) (by omega)
  simp only [Fit.holds]
  exact ⟨_, rfl, .inr ⟨not_nothing (by omega), by omega, by omega, by simp⟩⟩

/-- A number that isn't `Nothing`, with its limits. -/
theorem number_is {l h : Int} {z : Bool} {w : Worth} (is : (Fit.number false l h z).holds w) :
    ∃ b, w = .number b ∧ b ≠ nothing ∧ l ≤ int b ∧ int b ≤ h ∧ (z = true → int b ≠ 0) := by
  simpa [Fit.holds] using is

theorem text_is {l h : Nat} {w : Worth} (is : (Fit.text false l h).holds w) : ∃ s, w = .text s ∧ l ≤ s.length ∧ s.length ≤ h := by
  simpa [Fit.holds] using is

theorem one_fits {how : Nat} {a f : Fit} {w : Worth} (is : a.one how = some f) (fits : a.holds w) : ∃ v, one how w = some v ∧ f.holds v := by
  unfold Fit.one at is
  split at is
  · obtain ⟨b, rfl, _⟩ := number_is fits
    simp only [Option.some.injEq] at is
    subst is
    exact ⟨_, rfl, yes_holds _⟩
  · obtain ⟨s, rfl, l, h⟩ := text_is fits
    split at is
    · simp only [Option.some.injEq] at is
      subst is
      exact ⟨_, rfl, count_holds l h (by assumption)⟩
    · contradiction
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at is
    obtain ⟨⟨l, h, of⟩, it, is⟩ := is
    obtain ⟨ws, rfl, lw, wh, _⟩ := Fit.items_holds it fits
    dsimp only at is
    split at is
    · simp only [Option.some.injEq] at is
      subst is
      exact ⟨_, rfl, count_holds lw wh (by assumption)⟩
    · contradiction
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at is
    obtain ⟨⟨l, h, of⟩, it, is⟩ := is
    obtain ⟨ws, rfl, lw, wh, all⟩ := Fit.items_holds it fits
    dsimp only at is
    split at is
    · simp only [Option.some.injEq] at is
      subst is
      cases ws with
      | nil => simp at lw; omega
      | cons x more =>
        refine ⟨_, rfl, ?_⟩
        simp only [Fit.holds, List.length_cons] at lw wh ⊢
        exact .inr ⟨more, rfl, by omega, by omega, fun y hy => all y (by simp [hy])⟩
    · contradiction
  · obtain ⟨b, rfl, not, l, h, _⟩ := number_is fits
    split at is
    · simp only [Option.some.injEq] at is
      subst is
      refine ⟨_, rfl, ?_⟩
      have := width_between l h
      have e := written_width not
      simp only [Fit.holds]
      refine .inr ⟨_, rfl, ?_, ?_⟩ <;> simp only [List.length_map, e]
      · exact this.1
      · exact this.2
    · contradiction
  · contradiction

theorem only_is {b : Fit} {w : Worth} (only : b.only = true) (fits : b.holds w) : w = .number nothing := by
  unfold Fit.only at only
  split at only
  · exact (Fit.only_holds (by simpa using only) fits).1
  · contradiction

theorem many_is {m : Bool} {l h : Nat} {of : Fit} {w : Worth} (is : (Fit.list m l h of).holds w) : w = .number nothing ∨ ∃ ws, w = .list ws := by
  simp only [Fit.holds] at is
  exact is.imp (·.1) fun ⟨ws, h, _⟩ => ⟨ws, h⟩
theorem set_is {m : Bool} {fs : List Fit} {w : Worth} (is : (Fit.set m fs).holds w) : w = .number nothing ∨ ∃ ws, w = .list ws := by
  simp only [Fit.holds] at is
  exact is.imp (·.1) fun ⟨ws, h, _⟩ => ⟨ws, h⟩
theorem word_is {m : Bool} {l h : Nat} {w : Worth} (is : (Fit.text m l h).holds w) : w = .number nothing ∨ ∃ s, w = .text s := by
  simp only [Fit.holds] at is
  exact is.imp (·.1) fun ⟨ws, h, _⟩ => ⟨ws, h⟩
theorem bits_is {m : Bool} {l h : Int} {z : Bool} {w : Worth} (is : (Fit.number m l h z).holds w) : ∃ b, w = .number b := by
  simp only [Fit.holds] at is
  exact is.imp fun _ h => h.1

theorem same_list {a b : Worth} (left : a = .number nothing ∨ ∃ ws, a = .list ws) (right : b = .number nothing) : ∃ v, two 19 a b = some (truth v) ∧ two 19 b a = some (truth v) := by
  subst right
  rcases left with rfl | ⟨ws, rfl⟩
  · exact ⟨true, by simp [two], by simp [two]⟩
  · exact ⟨false, by simp [two], by simp [two]⟩

theorem same_text {a b : Worth} (left : a = .number nothing ∨ ∃ ws, a = .text ws) (right : b = .number nothing) : ∃ v, two 22 a b = some (truth v) ∧ two 22 b a = some (truth v) := by
  subst right
  rcases left with rfl | ⟨ws, rfl⟩
  · exact ⟨true, by simp [two], by simp [two]⟩
  · exact ⟨false, by simp [two], by simp [two]⟩

theorem two_fits {how : Nat} {a b f : Fit} {v w : Worth} (is : Fit.two how a b = some f) (left : a.holds v) (right : b.holds w) : ∃ x, two how v w = some x ∧ f.holds x := by
  unfold Fit.two at is
  split at is
  · obtain ⟨x, rfl, _, l, h, _⟩ := number_is left
    obtain ⟨y, rfl, _, l', h', _⟩ := number_is right
    have c := corners_hold (v := int x + int y) is ⟨_, by simp; rfl, by omega⟩ ⟨_, by simp; rfl, by omega⟩
    exact ⟨_, rfl, c.2.2 _ (int_add (by omega) (by omega))⟩
  · obtain ⟨x, rfl, _, l, h, _⟩ := number_is left
    obtain ⟨y, rfl, _, l', h', _⟩ := number_is right
    have c := corners_hold (v := int x - int y) is ⟨_, by simp; rfl, by omega⟩ ⟨_, by simp; rfl, by omega⟩
    exact ⟨_, rfl, c.2.2 _ (int_sub (by omega) (by omega))⟩
  · obtain ⟨x, rfl, _, l, h, _⟩ := number_is left
    obtain ⟨y, rfl, _, l', h', _⟩ := number_is right
    have m := mul_between l h l' h'
    have c := corners_hold (v := int x * int y) is m.1 m.2
    exact ⟨_, rfl, c.2.2 _ (int_mul (by omega) (by omega))⟩
  · obtain ⟨x, rfl, nx, l, h, _⟩ := number_is left
    obtain ⟨y, rfl, _, l', h', z⟩ := number_is right
    split at is
    · rename_i ok
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
      have not : int y ≠ 0 := by
        rcases ok.2 with (k | k) | k
        · exact z k
        · omega
        · omega
      have not' : y ≠ 0 := fun k => not (int_zero.mpr k)
      have m := tdiv_between l h l' h' not
      have step : two 17 (.number x) (.number y) = some (.number (Int64.ofInt ((int x).tdiv (int y))).toUInt64) := by
        show (if y = 0 ∨ (y = 0xFFFFFFFFFFFFFFFF ∧ x = nothing) then none else some _) = _
        rw [ite_eq_right (by simp [not', nx])]; rfl
      rw [step]
      split at is
      · rename_i empty
        obtain ⟨⟨e, he, _⟩, _⟩ := m
        simp [empty] at he
      · rename_i y0 more ends_
        rw [ends_] at m
        have mem : ∀ (l h : Int), ∀ e ∈ y0 :: more, ∀ c ∈ [l.tdiv e, h.tdiv e], c ∈ l.tdiv y0 :: (h.tdiv y0 :: more.flatMap fun y => [l.tdiv y, h.tdiv y]) := by
          intro l h e he c hc
          rcases List.mem_cons.mp he with rfl | he
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
            rcases hc with rfl | rfl <;> simp
          · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e, he, hc⟩))
        obtain ⟨⟨e, he, c, hc, cv⟩, ⟨e', he', c', hc', vc⟩⟩ := m
        have c := corners_hold (v := (int x).tdiv (int y)) is ⟨c, mem _ _ e he c hc, cv⟩ ⟨c', mem _ _ e' he' c' hc', vc⟩
        exact ⟨_, rfl, c.2.2 _ (int_of (by omega) (by omega))⟩
    · contradiction
  · obtain ⟨x, rfl, nx, l, h, _⟩ := number_is left
    obtain ⟨y, rfl, _, l', h', z⟩ := number_is right
    split at is
    · rename_i ok
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
      have inside := within_is ok.1
      have not : int y ≠ 0 := by
        rcases ok.2 with (k | k) | k
        · exact z k
        · omega
        · omega
      have not' : y ≠ 0 := fun k => not (int_zero.mpr k)
      have m := tmod_between l h l' h' not
      have step : two 18 (.number x) (.number y) = some (.number (Int64.ofInt ((int x).tmod (int y))).toUInt64) := by
        show (if y = 0 then none else some _) = _
        rw [ite_eq_right not']; rfl
      rw [step]
      simp only [Option.some.injEq] at is
      subst is
      have e := int_of (v := (int x).tmod (int y)) (by omega) (by omega)
      refine ⟨_, rfl, ?_⟩
      simp only [Fit.holds]
      exact ⟨_, rfl, .inr ⟨not_nothing (by omega), by omega, by omega, by simp⟩⟩
    · contradiction
  · obtain ⟨x, rfl⟩ := bits_is left
    obtain ⟨y, rfl⟩ := bits_is right
    simp only [Option.some.injEq] at is; subst is
    exact ⟨_, rfl, yes_holds _⟩
  · split at is
    · simp only [Option.some.injEq] at is; subst is
      obtain ⟨v, h, _⟩ := same_list (many_is left) (only_is (by assumption) right)
      exact ⟨_, h, yes_holds _⟩
    · contradiction
  · split at is
    · simp only [Option.some.injEq] at is; subst is
      obtain ⟨v, h, _⟩ := same_list (set_is left) (only_is (by assumption) right)
      exact ⟨_, h, yes_holds _⟩
    · contradiction
  · split at is
    · simp only [Option.some.injEq] at is; subst is
      obtain ⟨v, _, h⟩ := same_list (many_is right) (only_is (by assumption) left)
      exact ⟨_, h, yes_holds _⟩
    · contradiction
  · split at is
    · simp only [Option.some.injEq] at is; subst is
      obtain ⟨v, _, h⟩ := same_list (set_is right) (only_is (by assumption) left)
      exact ⟨_, h, yes_holds _⟩
    · contradiction
  · obtain ⟨x, rfl⟩ := bits_is left
    obtain ⟨y, rfl⟩ := bits_is right
    simp only [Option.some.injEq] at is; subst is
    exact ⟨_, rfl, yes_holds _⟩
  · obtain ⟨s, rfl, l, h⟩ := text_is left
    obtain ⟨y, rfl, _, l', h', _⟩ := number_is right
    split at is
    · simp only [Option.some.injEq] at is; subst is
      have := nat_int (a := y) (by omega)
      have neg : ¬ y.toInt64 < 0 := by rw [Int64.lt_iff_toInt_lt]; simp only [int] at *; simp; omega
      refine ⟨.text (s.take y.toNat), by simp [two, neg], ?_⟩
      simp only [Fit.holds]
      exact .inr ⟨_, rfl, by rw [List.length_take]; omega, by rw [List.length_take]; omega⟩
    · contradiction
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at is
    obtain ⟨⟨_, _, _⟩, it, is⟩ := is
    obtain ⟨s, rfl, l, h, all⟩ := Fit.items_holds it left
    obtain ⟨y, rfl, _, l', h', _⟩ := number_is right
    dsimp only at is
    split at is
    · simp only [Option.some.injEq] at is; subst is
      have := nat_int (a := y) (by omega)
      have neg : ¬ y.toInt64 < 0 := by rw [Int64.lt_iff_toInt_lt]; simp only [int] at *; simp; omega
      refine ⟨.list (s.take y.toNat), by simp [two, neg], ?_⟩
      simp only [Fit.holds]
      exact .inr ⟨_, rfl, by rw [List.length_take]; omega, by rw [List.length_take]; omega, fun x hx => all x (List.mem_of_mem_take hx)⟩
    · contradiction
  · simp only [Option.some.injEq] at is; subst is
    rcases word_is left with rfl | ⟨s, rfl⟩ <;> rcases word_is right with rfl | ⟨t, rfl⟩
    · exact ⟨_, rfl, yes_holds true⟩
    · exact ⟨_, rfl, yes_holds false⟩
    · exact ⟨_, rfl, yes_holds false⟩
    · exact ⟨_, rfl, yes_holds _⟩
  · split at is
    · simp only [Option.some.injEq] at is; subst is
      obtain ⟨v, h, _⟩ := same_text (word_is left) (only_is (by assumption) right)
      exact ⟨_, h, yes_holds _⟩
    · contradiction
  · split at is
    · simp only [Option.some.injEq] at is; subst is
      obtain ⟨v, _, h⟩ := same_text (word_is right) (only_is (by assumption) left)
      exact ⟨_, h, yes_holds _⟩
    · contradiction
  · split at is
    · rename_i both
      simp only [Bool.and_eq_true] at both
      simp only [Option.some.injEq] at is; subst is
      obtain ⟨v, h, _⟩ := same_text (.inl (only_is both.1 left)) (only_is both.2 right)
      exact ⟨_, h, yes_holds _⟩
    · contradiction
  · obtain ⟨s, rfl, l, h⟩ := text_is left
    obtain ⟨t, rfl, l', h'⟩ := text_is right
    split at is
    · simp only [Option.some.injEq] at is; subst is
      refine ⟨_, rfl, ?_⟩
      simp only [Fit.holds]
      exact .inr ⟨_, rfl, by rw [List.length_append]; omega, by rw [List.length_append]; omega⟩
    · contradiction
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at is
    obtain ⟨⟨_, _, _⟩, it, ⟨_, _, _⟩, it', of, j, is⟩ := is
    obtain ⟨s, rfl, l, h, all⟩ := Fit.items_holds it left
    obtain ⟨t, rfl, l', h', all'⟩ := Fit.items_holds it' right
    simp only [Option.some.injEq] at is; subst is
    refine ⟨_, rfl, ?_⟩
    simp only [Fit.holds]
    refine .inr ⟨_, rfl, by rw [List.length_append]; omega, by rw [List.length_append]; omega, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact (Fit.joins _).two j (.inl (all x hx))
    · exact (Fit.joins _).two j (.inr (all' x hx))
  · contradiction

end Roleplay.File
