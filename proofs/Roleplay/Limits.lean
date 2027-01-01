import Roleplay.Fits

/-! What limits say about a value, and that each rule of `Fits.lean` that widens or joins them keeps every value in. -/

namespace Roleplay.File

mutual
/-- This value is within these limits. -/
def Fit.holds : Fit → Worth → Prop
  | .any, _ => True
  | .number m l h z, w => ∃ b, w = .number b ∧ (b = nothing ∧ m = true ∨ b ≠ nothing ∧ l ≤ int b ∧ int b ≤ h ∧ (z = true → int b ≠ 0))
  | .text m l h, w => (w = .number nothing ∧ m = true) ∨ ∃ s, w = .text s ∧ l ≤ s.length ∧ s.length ≤ h
  | .list m l h of, w => (w = .number nothing ∧ m = true) ∨ ∃ ws, w = .list ws ∧ l ≤ ws.length ∧ ws.length ≤ h ∧ ∀ x ∈ ws, of.holds x
  | .set m fs, w => (w = .number nothing ∧ m = true) ∨ ∃ ws, w = .list ws ∧ Fit.allHold fs ws
def Fit.allHold : List Fit → List Worth → Prop
  | [], ws => ws = []
  | f :: fs, ws => ∃ x more, ws = x :: more ∧ f.holds x ∧ Fit.allHold fs more
end

theorem Fit.allHold_length : ∀ {fs : List Fit} {ws : List Worth}, Fit.allHold fs ws → ws.length = fs.length
  | [], _, h => by simp only [Fit.allHold] at h; simp [h]
  | _ :: fs, _, h => by
    simp only [Fit.allHold] at h
    obtain ⟨x, more, rfl, _, rest⟩ := h
    simp [Fit.allHold_length rest]

theorem Fit.allHold_mem {n : Fit} : ∀ {fs : List Fit} {ws : List Worth}, Fit.allHold fs ws → (∀ f ∈ fs, ∀ w, f.holds w → n.holds w) → ∀ x ∈ ws, n.holds x
  | [], _, h, _ => by simp only [Fit.allHold] at h; simp [h]
  | f :: fs, _, h, all => by
    simp only [Fit.allHold] at h
    obtain ⟨y, more, rfl, one, rest⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact all f (by simp) _ one
    · exact Fit.allHold_mem rest (fun g hg => all g (by simp [hg])) x hx

theorem Fit.allHold_get : ∀ {fs : List Fit} {ws : List Worth}, Fit.allHold fs ws → ∀ {i : Nat} {f : Fit}, fs[i]? = some f → ∃ w, ws[i]? = some w ∧ f.holds w
  | [], _, _, _, _, hi => by simp at hi
  | g :: fs, _, h, i, f, hi => by
    simp only [Fit.allHold] at h
    obtain ⟨y, more, rfl, one, rest⟩ := h
    cases i with
    | zero => simp at hi; subst hi; exact ⟨y, by simp, one⟩
    | succ i => simpa using Fit.allHold_get rest (i := i) (by simpa using hi)

theorem Fit.allHold_zip {n : Nat} (one : ∀ a b w, Fit.into n a b = true → a.holds w → b.holds w) : ∀ {fs gs : List Fit} {ws : List Worth}, Fit.allHold fs ws → fs.length = gs.length →
    ((fs.zip gs).all fun (a, b) => Fit.into n a b) = true → Fit.allHold gs ws
  | [], [], _, h, _, _ => h
  | [], _ :: _, _, _, l, _ => by simp at l
  | _ :: _, [], _, _, l, _ => by simp at l
  | f :: fs, g :: gs, _, h, l, all => by
    simp only [Fit.allHold] at h ⊢
    obtain ⟨y, more, rfl, fine, rest⟩ := h
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at all
    exact ⟨y, more, rfl, one f g y all.1 fine, Fit.allHold_zip one rest (by simpa using l) all.2⟩

/-- Limits that can only be `Nothing` hold for nothing else. -/
theorem Fit.only_holds {m : Bool} {l h : Int} {z : Bool} {w : Worth} (lt : h < l) (is : (Fit.number m l h z).holds w) : w = .number nothing ∧ m = true := by
  simp only [Fit.holds] at is
  obtain ⟨b, rfl, ⟨rfl, hm⟩ | ⟨_, h1, h2, _⟩⟩ := is
  · exact ⟨rfl, hm⟩
  · omega

theorem Fit.maybe_holds {f : Fit} (m : f.maybe = true) : f.holds (.number nothing) := by
  cases f <;> simp_all [Fit.maybe, Fit.holds]

theorem Fit.or_holds {f : Fit} {m : Bool} {w : Worth} (is : f.holds w ∨ (w = .number nothing ∧ m = true)) : (f.or m).holds w := by
  rcases is with is | ⟨rfl, rfl⟩
  · cases f <;> simp only [Fit.or, Fit.holds] at is ⊢
    · obtain ⟨b, rfl, h⟩ := is
      exact ⟨b, rfl, h.imp (fun h => ⟨h.1, by simp [h.2]⟩) id⟩
    all_goals exact is.imp (fun h => ⟨h.1, by simp [h.2]⟩) id
  · apply Fit.maybe_holds
    cases f <;> simp [Fit.or, Fit.maybe]

theorem Fit.sure_holds {f : Fit} {w : Worth} (is : f.holds w) (not : w ≠ .number nothing) : f.sure.holds w := by
  cases f <;> simp only [Fit.sure, Fit.holds] at is ⊢
  · obtain ⟨b, rfl, h⟩ := is
    exact ⟨b, rfl, h.imp (fun h => absurd (by rw [h.1]) not) id⟩
  all_goals exact is.imp (fun h => absurd h.1 not) id

theorem Fit.into_holds (n : Nat) : ∀ (a b : Fit) (w : Worth), Fit.into n a b = true → a.holds w → b.holds w := by
  induction n with
  | zero => intro a b w h; simp [Fit.into] at h
  | succ n into_holds =>
    intro a b w h is
    generalize deep_ : n + 1 = d at h
    unfold Fit.into at h
    split at h
    · contradiction
    · simp [Fit.holds]
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      simp only [Fit.holds] at is ⊢
      obtain ⟨c, rfl, h1 | h1⟩ := is
      · refine ⟨c, rfl, .inl ⟨h1.1, ?_⟩⟩
        rcases h.1 with h | h <;> simp_all
      · refine ⟨c, rfl, .inr ⟨h1.1, ?_⟩⟩
        obtain ⟨_, h2, h3, h4⟩ := h1
        rcases h.2 with h | ⟨⟨h5, h6⟩, h7⟩
        · omega
        · refine ⟨by omega, by omega, fun hz => ?_⟩
          rcases h7 with ((h7 | h7) | h7) | h7
          · simp_all
          · exact h4 h7
          · omega
          · omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨rfl, hm⟩ := Fit.only_holds h.1 is
      exact Fit.maybe_holds (by rcases h.2 with h | h <;> simp_all)
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      simp only [Fit.holds] at is ⊢
      refine is.imp (fun h1 => ⟨h1.1, by rcases h.1.1 with h | h <;> simp_all⟩) ?_
      rintro ⟨s, rfl, _, _⟩
      exact ⟨s, rfl, by omega, by omega⟩
    · obtain rfl := Nat.succ.inj deep_
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
      simp only [Fit.holds] at is ⊢
      refine is.imp (fun h1 => ⟨h1.1, by rcases h.1.1.1 with h | h <;> simp_all⟩) ?_
      rintro ⟨ws, rfl, _, _, all⟩
      refine ⟨ws, rfl, by omega, by omega, fun x hx => ?_⟩
      rcases h.2 with h | h
      · have := List.length_pos_of_mem hx; omega
      · exact into_holds _ _ x h (all x hx)
    · obtain rfl := Nat.succ.inj deep_
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      simp only [Fit.holds] at is ⊢
      refine is.imp (fun h1 => ⟨h1.1, by rcases h.1.1 with h | h <;> simp_all⟩) ?_
      rintro ⟨ws, rfl, all⟩
      exact ⟨ws, rfl, Fit.allHold_zip into_holds all h.1.2 h.2⟩
    · obtain rfl := Nat.succ.inj deep_
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      simp only [Fit.holds] at is ⊢
      refine is.imp (fun h1 => ⟨h1.1, by rcases h.1.1.1 with h | h <;> simp_all⟩) ?_
      rintro ⟨ws, rfl, all⟩
      have := Fit.allHold_length all
      exact ⟨ws, rfl, by omega, by omega, Fit.allHold_mem all fun f hf w => into_holds _ _ w (List.all_eq_true.mp h.2 f hf)⟩
    · contradiction

/-- What joining has to keep, for one depth. -/
structure Fit.Joins (n : Nat) : Prop where
  two : ∀ {a b c : Fit} {w : Worth}, Fit.join n a b = some c → a.holds w ∨ b.holds w → c.holds w
  all : ∀ {fs : List Fit} {c : Fit}, Fit.all n fs = some c → ∀ f ∈ fs, ∀ w, f.holds w → c.holds w
  each : ∀ {fs gs hs : List Fit} {ws : List Worth}, Fit.each n fs gs = some hs → fs.length = gs.length → Fit.allHold fs ws ∨ Fit.allHold gs ws → Fit.allHold hs ws

theorem Fit.joins (n : Nat) : Fit.Joins n := by
  induction n with
  | zero => exact ⟨fun h => by simp [Fit.join] at h, fun h => by simp [Fit.all] at h, fun h => by simp [Fit.each] at h⟩
  | succ n k =>
    refine ⟨?_, ?_, ?_⟩
    · intro a b c w h is
      generalize deep_ : n + 1 = d at h
      unfold Fit.join at h
      split at h
      · contradiction
      · simp only [Option.some.injEq] at h
        subst h
        split
        · rcases is with is | is
          · obtain ⟨rfl, rfl⟩ := Fit.only_holds (by assumption) is
            exact Fit.maybe_holds (by simp [Fit.maybe])
          · simp only [Fit.holds] at is ⊢
            obtain ⟨b, rfl, h⟩ := is
            exact ⟨b, rfl, h.imp (fun h => ⟨h.1, by simp [h.2]⟩) id⟩
        · split
          · rcases is with is | is
            · simp only [Fit.holds] at is ⊢
              obtain ⟨b, rfl, h⟩ := is
              exact ⟨b, rfl, h.imp (fun h => ⟨h.1, by simp [h.2]⟩) id⟩
            · obtain ⟨rfl, rfl⟩ := Fit.only_holds (by assumption) is
              exact Fit.maybe_holds (by simp [Fit.maybe])
          · simp only [Fit.holds] at is ⊢
            rcases is with ⟨b, rfl, h | ⟨h1, h2, h3, h4⟩⟩ | ⟨b, rfl, h | ⟨h1, h2, h3, h4⟩⟩
            · exact ⟨b, rfl, .inl ⟨h.1, by simp [h.2]⟩⟩
            · exact ⟨b, rfl, .inr ⟨h1, by omega, by omega, fun hz => h4 (by simp_all)⟩⟩
            · exact ⟨b, rfl, .inl ⟨h.1, by simp [h.2]⟩⟩
            · exact ⟨b, rfl, .inr ⟨h1, by omega, by omega, fun hz => h4 (by simp_all)⟩⟩
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact Fit.or_holds (is.symm.imp id fun is => Fit.only_holds (by assumption) is)
        · contradiction
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          exact Fit.or_holds (is.imp id fun is => Fit.only_holds (by assumption) is)
        · contradiction
      · simp only [Option.some.injEq] at h
        subst h
        simp only [Fit.holds] at is ⊢
        rcases is with (h | ⟨s, rfl, _, _⟩) | (h | ⟨s, rfl, _, _⟩)
        · exact .inl ⟨h.1, by simp [h.2]⟩
        · exact .inr ⟨s, rfl, by omega, by omega⟩
        · exact .inl ⟨h.1, by simp [h.2]⟩
        · exact .inr ⟨s, rfl, by omega, by omega⟩
      · obtain rfl := Nat.succ.inj deep_
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨of, h, rfl⟩ := h
        simp only [Fit.holds] at is ⊢
        rcases is with (h1 | ⟨s, rfl, _, _, all⟩) | (h1 | ⟨s, rfl, _, _, all⟩)
        · exact .inl ⟨h1.1, by simp [h1.2]⟩
        · exact .inr ⟨s, rfl, by omega, by omega, fun x hx => k.two h (.inl (all x hx))⟩
        · exact .inl ⟨h1.1, by simp [h1.2]⟩
        · exact .inr ⟨s, rfl, by omega, by omega, fun x hx => k.two h (.inr (all x hx))⟩
      · obtain rfl := Nat.succ.inj deep_
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨one, h0, of, h, rfl⟩ := h
        simp only [Fit.holds] at is ⊢
        rcases is with (h1 | ⟨s, rfl, _, _, all⟩) | (h1 | ⟨s, rfl, all⟩)
        · exact .inl ⟨h1.1, by simp [h1.2]⟩
        · exact .inr ⟨s, rfl, by omega, by omega, fun x hx => k.two h (.inl (all x hx))⟩
        · exact .inl ⟨h1.1, by simp [h1.2]⟩
        · have := Fit.allHold_length all
          exact .inr ⟨s, rfl, by omega, by omega, fun x hx => k.two h (.inr (Fit.allHold_mem all (k.all h0) x hx))⟩
      · obtain rfl := Nat.succ.inj deep_
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨one, h0, of, h, rfl⟩ := h
        simp only [Fit.holds] at is ⊢
        rcases is with (h1 | ⟨s, rfl, all⟩) | (h1 | ⟨s, rfl, _, _, all⟩)
        · exact .inl ⟨h1.1, by simp [h1.2]⟩
        · have := Fit.allHold_length all
          exact .inr ⟨s, rfl, by omega, by omega, fun x hx => k.two h (.inl (Fit.allHold_mem all (k.all h0) x hx))⟩
        · exact .inl ⟨h1.1, by simp [h1.2]⟩
        · exact .inr ⟨s, rfl, by omega, by omega, fun x hx => k.two h (.inr (all x hx))⟩
      · obtain rfl := Nat.succ.inj deep_
        split at h
        · rename_i long
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨hs, h, rfl⟩ := h
          simp only [Fit.holds] at is ⊢
          rcases is with (h1 | ⟨s, rfl, all⟩) | (h1 | ⟨s, rfl, all⟩)
          · exact .inl ⟨h1.1, by simp [h1.2]⟩
          · exact .inr ⟨s, rfl, k.each h long (.inl all)⟩
          · exact .inl ⟨h1.1, by simp [h1.2]⟩
          · exact .inr ⟨s, rfl, k.each h long (.inr all)⟩
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨one, h0, other, h1, of, h, rfl⟩ := h
          simp only [Fit.holds] at is ⊢
          rcases is with (h2 | ⟨s, rfl, all⟩) | (h2 | ⟨s, rfl, all⟩)
          · exact .inl ⟨h2.1, by simp [h2.2]⟩
          · have := Fit.allHold_length all
            exact .inr ⟨s, rfl, by omega, by omega, fun x hx => k.two h (.inl (Fit.allHold_mem all (k.all h0) x hx))⟩
          · exact .inl ⟨h2.1, by simp [h2.2]⟩
          · have := Fit.allHold_length all
            exact .inr ⟨s, rfl, by omega, by omega, fun x hx => k.two h (.inr (Fit.allHold_mem all (k.all h1) x hx))⟩
      · contradiction
    · intro fs c h f hf w is
      cases fs with
      | nil => simp at hf
      | cons a more =>
        simp only [Fit.all, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨rest, h1, h2⟩ := h
        rcases List.mem_cons.mp hf with rfl | hf
        · exact k.two h2 (.inl is)
        · exact k.two h2 (.inr (k.all h1 f hf w is))
    · intro fs gs hs ws h long is
      cases fs with
      | nil => cases gs with
        | nil => simp only [Fit.each, Option.some.injEq] at h; subst h; simpa using is
        | cons => simp at long
      | cons a as => cases gs with
        | nil => simp at long
        | cons b bs =>
          simp only [Fit.each, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨c, h1, cs, h2, rfl⟩ := h
          simp only [Fit.allHold] at is ⊢
          rcases is with ⟨x, more, rfl, one, rest⟩ | ⟨x, more, rfl, one, rest⟩
          · exact ⟨x, more, rfl, k.two h1 (.inl one), k.each h2 (by simpa using long) (.inl rest)⟩
          · exact ⟨x, more, rfl, k.two h1 (.inr one), k.each h2 (by simpa using long) (.inr rest)⟩

theorem Fit.items_holds {f of : Fit} {l h : Nat} {w : Worth} (is : f.items = some (l, h, of)) (fits : f.holds w) :
    ∃ ws, w = .list ws ∧ l ≤ ws.length ∧ ws.length ≤ h ∧ ∀ x ∈ ws, of.holds x := by
  unfold Fit.items at is
  split at is
  · simp only [Option.some.injEq, Prod.mk.injEq] at is
    obtain ⟨rfl, rfl, rfl⟩ := is
    simpa [Fit.holds] using fits
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at is
    obtain ⟨_, all, rfl, rfl, rfl⟩ := is
    simp only [Fit.holds, Bool.false_eq_true, and_false, false_or] at fits
    obtain ⟨ws, rfl, each⟩ := fits
    have := Fit.allHold_length each
    exact ⟨ws, rfl, by omega, by omega, Fit.allHold_mem each ((Fit.joins _).all all)⟩
  · contradiction

end Roleplay.File
