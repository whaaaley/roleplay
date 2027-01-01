import Roleplay.Grows

/-! What an `if` rules out is really ruled out. -/

namespace Roleplay.File

variable {functions : List Reckon} {calls : Calls} {taken : List Worth}

/-- What stands at a name, or at a field reached from one. -/
def Tree.at_ (p : Places) : Tree → Option Worth
  | .name place => p.worth place
  | .part field of => match of.at_ p with
    | .some (.list items) => items[field]?
    | _ => .none
  | _ => .none

def Tree.path : Tree → Bool
  | .name _ => true
  | .part _ of => of.path
  | _ => false

theorem path_worth : ∀ (t : Tree) (p : Places), t.path = true → ∃ N, ∀ n, N ≤ n → t.worth functions n p = (t.at_ p).map (·, p)
  | .name place, p, _ => ⟨1, fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      cases h : p.worth place <;> simp [Tree.worth, Tree.at_, h]⟩
  | .part field of, p, h => by
    obtain ⟨N, e⟩ := path_worth of p (by simpa [Tree.path] using h)
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := e m (by omega)
    simp only [Tree.worth, this, Tree.at_]
    cases h : of.at_ p with
    | none => simp
    | some w => cases w with
      | list items => cases h' : items[field]? <;> simp [h']
      | number => simp
      | text => simp
  | .fixed _, _, h | .text _, _, h | .one .., _, h | .two .., _, h | .both .., _, h | .call .., _, h | .list _, _, h | .bind .., _, h | .keep .., _, h | .sum .., _, h | .some .., _, h => by simp [Tree.path] at h

theorem path_at {t : Tree} {p q : Places} {w : Worth} (h : t.path = true) (e : Ends (fun n => t.worth functions n p) (w, q)) : t.at_ p = some w := by
  obtain ⟨N, a⟩ := path_worth (functions := functions) t p h
  obtain ⟨M, b⟩ := e
  have a := a (max N M) (by omega)
  have b := b (max N M) (by omega)
  dsimp only at b
  rw [b] at a
  cases h : t.at_ p with
  | none => simp [h] at a
  | some x => simp [h] at a; rw [a.1]

/-- The same names are known. -/
def Names.alike (a b : Names) : Prop := a.length = b.length ∧ ∀ i : Nat, (a[i]?.join).isSome = (b[i]?.join).isSome

theorem known_some {env : Names} {i : Nat} : ((env[i]?.join).isSome = true) ↔ ∃ k, env[i]? = some (some k) := by
  cases h : env[i]? with
  | none => simp
  | some x => cases x <;> simp

theorem alike_keeps {a b : Names} {p q : Places} (s : a.alike b) (k : Keeps b p q) : Keeps a p q :=
  ⟨k.1, fun i x h1 h2 => by
    obtain ⟨y, hy⟩ := known_some.mp ((s.2 i).symm.trans (known_some.mpr ⟨x, h2⟩))
    exact k.2 i y h1 hy⟩

theorem keeps_back {a : Names} {p q : Places} (k : Keeps a p q) : Keeps a q p := ⟨k.1.symm, fun i x h1 h2 => (k.2 i x h1 h2).symm⟩

theorem alike_refl (a : Names) : a.alike a := ⟨rfl, fun _ => rfl⟩
theorem alike_trans {a b c : Names} (x : a.alike b) (y : b.alike c) : a.alike c := ⟨x.1.trans y.1, fun i => (x.2 i).trans (y.2 i)⟩

theorem refine_alike (env : Names) : ∀ (t : Tree) (better : Fit → Fit), (env.refine t better).alike env
  | .name place, better => by
    simp only [Names.refine, Names.known]
    split
    · rename_i k h
      refine ⟨by simp, fun i => ?_⟩
      by_cases e : place = i
      · subst e
        have less : place < env.length := by
          by_cases l : place < env.length
          · exact l
          · simp [List.getElem?_eq_none (by omega : env.length ≤ place)] at h
        rw [List.getElem?_set_self less, h]; rfl
      · rw [List.getElem?_set_ne e]
    · exact alike_refl env
  | .part field of, better => by simp only [Names.refine]; exact refine_alike env of _
  | .fixed _, _ | .text _, _ | .one .., _ | .two .., _ | .both .., _ | .call .., _ | .list _, _ | .bind .., _ | .keep .., _ | .sum .., _ | .some .., _ => by simp only [Names.refine]; exact alike_refl env

theorem allHold_modify {better : Fit → Fit} : ∀ {fs : List Fit} {ws : List Worth} {i : Nat} {w : Worth}, Fit.allHold fs ws → ws[i]? = some w → (∀ f : Fit, f.holds w → (better f).holds w) → Fit.allHold (fs.modify i better) ws
  | [], _, _, _, h, _, _ => by simpa using h
  | f :: fs, _, i, w, h, hw, b => by
    simp only [Fit.allHold] at h
    obtain ⟨x, more, rfl, one, rest⟩ := h
    cases i with
    | zero =>
      simp at hw; subst hw
      simp only [List.modify_zero_cons, Fit.allHold]
      exact ⟨_, _, rfl, b _ one, rest⟩
    | succ i =>
      simp only [List.modify_succ_cons, Fit.allHold]
      exact ⟨_, _, rfl, one, allHold_modify rest (by simpa using hw) b⟩

theorem refine_fine {env : Names} {p : Places} (f : Fine taken env p) : ∀ (t : Tree) (better : Fit → Fit), (∀ w, t.at_ p = some w → ∀ f : Fit, f.holds w → (better f).holds w) → t.path = true → Fine taken (env.refine t better) p
  | .name place, better, b, _ => by
    simp only [Names.refine, Names.known]
    split
    · rename_i k h
      have h : env[place]? = some (some k) := by
        cases e : env[place]? with
        | none => simp [e] at h
        | some x => simp [e] at h; rw [h]
      obtain ⟨w, hw, is⟩ := f.has h
      refine ⟨by simp [f.long], fun {i} {x} hx => ?_⟩
      by_cases e : place = i
      · subst e
        rw [List.getElem?_set_self (by rw [← f.long]; exact (List.getElem?_eq_some_iff.mp hw).1)] at hx
        simp only [Option.some.injEq] at hx; subst hx
        exact ⟨w, hw, b w (by simp [Tree.at_, worth_is hw]) _ is.1, is.2⟩
      · rw [List.getElem?_set_ne e] at hx; exact f.has hx
    · exact f
  | .part field of, better, b, h => by
    simp only [Names.refine]
    refine refine_fine f of _ (fun w hw g is => ?_) (by simpa [Tree.path] using h)
    split
    · rename_i fields
      simp only [Fit.holds, Bool.false_eq_true, and_false, false_or] at is ⊢
      obtain ⟨ws, rfl, all⟩ := is
      refine ⟨ws, rfl, ?_⟩
      cases e : ws[field]? with
      | none =>
        have long := Fit.allHold_length all
        have : fields.length ≤ field := by rw [← long]; exact List.getElem?_eq_none_iff.mp e
        rwa [List.modify_eq_self this]
      | some v => exact allHold_modify all e (b v (by simp [Tree.at_, hw, e]))
    · exact is
  | .fixed _, _, _, h | .text _, _, _, h | .one .., _, _, h | .two .., _, _, h | .both .., _, _, h | .call .., _, _, h | .list _, _, _, h | .bind .., _, _, h | .keep .., _, _, h | .sum .., _, _, h | .some .., _, _, h => by simp [Tree.path] at h

theorem refine_else {env : Names} : ∀ (t : Tree) (better : Fit → Fit), t.path = false → env.refine t better = env
  | .name _, _, h => by simp [Tree.path] at h
  | .part _ of, better, h => by simp only [Names.refine]; exact refine_else of _ (by simpa [Tree.path] using h)
  | .fixed _, _, _ | .text _, _, _ | .one .., _, _ | .two .., _, _ | .both .., _, _ | .call .., _, _ | .list _, _, _ | .bind .., _, _ | .keep .., _, _ | .sum .., _, _ | .some .., _, _ => by simp only [Names.refine]

/-- A name is known better once its value is known to be one of fewer. -/
theorem refined {env : Names} {p q : Places} {t : Tree} {w : Worth} {better : Fit → Fit} (f : Fine taken env p) (e : Ends (fun n => t.worth functions n p) (w, q)) (b : ∀ f : Fit, f.holds w → (better f).holds w) :
    Fine taken (env.refine t better) p := by
  cases h : t.path with
  | true =>
    refine refine_fine f t better (fun v hv g is => ?_) h
    have := (path_at h e).symm.trans hv
    simp only [Option.some.injEq] at this; subst this
    exact b g is
  | false => rw [refine_else t better h]; exact f

/-! ## What is left of the limits -/

theorem closer_holds {m : Bool} {l h : Int} {z : Bool} {b : UInt64}
    (fits : b = nothing ∧ m = true ∨ b ≠ nothing ∧ l ≤ int b ∧ int b ≤ h ∧ (z = true → int b ≠ 0)) : (Fit.closer m l h z).holds (.number b) := by
  unfold Fit.closer
  have low (f : b ≠ nothing ∧ l ≤ int b ∧ int b ≤ h ∧ (z = true → int b ≠ 0)) : (if z = true ∧ l = 0 then 1 else l) ≤ int b := by
    split
    · rename_i c; have := f.2.2.2 c.1; omega
    · exact f.2.1
  have high (f : b ≠ nothing ∧ l ≤ int b ∧ int b ≤ h ∧ (z = true → int b ≠ 0)) : int b ≤ (if z = true ∧ h = 0 then -1 else h) := by
    split
    · rename_i c; have := f.2.2.2 c.1; omega
    · exact f.2.2.1
  revert low high
  generalize (if z = true ∧ l = 0 then 1 else l) = l'
  generalize (if z = true ∧ h = 0 then -1 else h) = h'
  intro low high
  simp only [Fit.holds]
  exact ⟨b, rfl, fits.imp id fun f => ⟨f.1, low f, high f, f.2.2.2⟩⟩

theorem equal_holds {a b : Fit} {w : Worth} (left : a.holds w) (right : b.holds w) : (a.equal b).holds w := by
  unfold Fit.equal
  split
  · simp only [Fit.holds] at left right
    obtain ⟨x, rfl, hx⟩ := left
    obtain ⟨y, e, hy⟩ := right
    simp only [Worth.number.injEq] at e; subst e
    apply closer_holds
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact .inl ⟨hx.1, by simp [hx.2, hy.2]⟩
    · exact absurd hx.1 hy.1
    · exact absurd hy.1 hx.1
    · refine .inr ⟨hx.1, by omega, by omega, fun z => ?_⟩
      simp only [Bool.or_eq_true] at z
      exact z.elim hx.2.2.2 hy.2.2.2
  · split
    · simp only [Fit.holds] at left right ⊢
      rcases left with hx | ⟨s, rfl, _, _⟩ <;> rcases right with hy | ⟨t, e, _, _⟩
      · exact .inl ⟨hx.1, by simp [hx.2, hy.2]⟩
      · rw [hx.1] at e; simp at e
      · simp at hy
      · simp only [Worth.text.injEq] at e; subst e
        exact .inr ⟨_, rfl, by omega, by omega⟩
    · exact left
  · split
    · rw [only_is (by assumption) right]; exact Fit.maybe_holds rfl
    · exact left

theorem other_holds {a b : Fit} {v w : Worth} (left : a.holds v) (right : b.holds w) (not : v ≠ w) : (a.other b).holds v := by
  unfold Fit.other
  split
  · split
    · exact Fit.sure_holds left (fun h => not (h.trans (only_is (by assumption) right).symm))
    · exact left
  · split
    · rename_i m l h z l' h' z' _
      split
      · rename_i e; subst e
        obtain ⟨y, rfl, _, l2, h2, _⟩ := number_is right
        simp only [Fit.holds] at left
        obtain ⟨x, rfl, hx⟩ := left
        apply closer_holds
        refine hx.imp id fun ⟨h1, h3, h4, h5⟩ => ?_
        have ne : int x ≠ int y := fun e => not (by rw [int_inj e])
        refine ⟨h1, ?_, ?_, ?_⟩
        · split <;> omega
        · split <;> omega
        · intro z
          simp only [Bool.or_eq_true, decide_eq_true_eq] at z
          rcases z with z | z
          · exact h5 z
          · omega
      · exact left
    · split
      · obtain ⟨t, rfl, _, h2⟩ := text_is right
        simp only [Fit.holds] at left ⊢
        refine left.imp id fun ⟨s, h3, h4, h5⟩ => ⟨s, h3, ?_, h5⟩
        have : s ≠ [] := by
          rintro rfl
          apply not
          rw [h3, List.eq_nil_of_length_eq_zero (by omega : t.length = 0)]
        have := List.length_pos_iff.mpr this
        omega
      · exact left
    · exact left

/-- How many parts a value has. -/
def Worth.parts : Worth → Nat
  | .number _ => 0
  | .text l => l.length
  | .list l => l.length

theorem filled_holds {a : Fit} {w : Worth} {holds : Bool} (is : a.holds w) (e : (w.parts ≠ 0) ↔ holds = true) : (a.filled holds).holds w := by
  unfold Fit.filled
  split
  · split
    · simp only [Fit.holds, Bool.false_eq_true, and_false, false_or] at is ⊢
      obtain ⟨ws, rfl, _, _, all⟩ := is
      have := e.mpr rfl; simp only [Worth.parts] at this
      exact ⟨ws, rfl, by omega, by omega, all⟩
    · exact is
  · split
    · simp only [Fit.holds, Bool.false_eq_true, and_false, false_or] at is ⊢
      obtain ⟨ws, rfl, _, _, all⟩ := is
      have : ws.length = 0 := by
        by_cases h : ws.length = 0
        · exact h
        · exact absurd (e.mp h) (by simp)
      exact ⟨ws, rfl, by omega, by omega, all⟩
    · exact is
  · split
    · obtain ⟨s, rfl, _, _⟩ := text_is is
      have := e.mpr rfl; simp only [Worth.parts] at this
      simp only [Fit.holds]
      exact .inr ⟨s, rfl, by omega, by omega⟩
    · exact is
  · split
    · obtain ⟨s, rfl, _, _⟩ := text_is is
      have : s.length = 0 := by
        by_cases h : s.length = 0
        · exact h
        · exact absurd (e.mp h) (by simp)
      simp only [Fit.holds]
      exact .inr ⟨s, rfl, by omega, by omega⟩
    · exact is
  · exact is

/-- A length that is known isn't so large that it would begin again at 0. -/
theorem parts_is {a f : Fit} {w v : Worth} (fit : a.one 10 = some f) (is : a.holds w) (e : one 10 w = some v) : ∃ b, v = .number b ∧ (b ≠ 0 ↔ w.parts ≠ 0) := by
  have small : w.parts ≤ most := by
    unfold Fit.one at fit
    split at fit
    · rename_i h; revert h; simp
    · obtain ⟨s, rfl, _, _⟩ := text_is is
      split at fit
      · simp only [Worth.parts]; omega
      · contradiction
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at fit
      obtain ⟨⟨l, h, x⟩, it, fit⟩ := fit
      obtain ⟨ws, rfl, _, _, _⟩ := Fit.items_holds it is
      dsimp only at fit
      split at fit
      · simp only [Worth.parts]; omega
      · contradiction
    all_goals simp_all
  simp only [most] at small
  have zero : ∀ n : Nat, n ≤ 9007199254740991 → (UInt64.ofNat n ≠ 0 ↔ n ≠ 0) := by
    intro n hn
    have a := int_count (n := n) (by omega)
    have b := int_zero (a := .ofNat n)
    constructor
    · rintro h rfl; exact h (b.mp (by omega))
    · intro h h'; have := b.mpr h'; omega
  cases w with
  | number => simp [one] at e
  | text l => simp only [one, Option.some.injEq] at e; exact ⟨_, e.symm, zero _ small⟩
  | list l => simp only [one, Option.some.injEq] at e; exact ⟨_, e.symm, zero _ small⟩

/-! ## The conditions -/

theorem truth_is {b : Bool} {c : UInt64} (h : truth b = .number c) : (c ≠ 0) ↔ b = true := by
  cases b <;> simp [truth] at h <;> subst h <;> simp

/-- Being the same, by either of its two steps. -/
theorem same_is {how : Nat} (h : how = 19 ∨ how = 22) {v w : Worth} {c : UInt64} (is : two how v w = some (.number c)) : c ≠ 0 ↔ v = w := by
  have t := fun {b : Bool} (h : truth b = .number c) => truth_is h
  rcases h with rfl | rfl <;> cases v <;> cases w <;> simp only [two, Option.some.injEq, reduceCtorEq] at is
  · rw [t is]; simp
  · split at is
    · rw [t (by simpa using is)]; simp
    · contradiction
  · split at is
    · rw [t (by simpa using is)]; simp
    · contradiction
  · split at is
    · rename_i both; rw [t (by simpa using is)]; simp [both.1, both.2]
    · contradiction
  · split at is
    · rw [t (by simpa using is)]; simp
    · contradiction
  · split at is
    · rw [t (by simpa using is)]; simp
    · contradiction
  · rw [t is]; simp

theorem narrow_alike (calls : Calls) (env : Names) (t : Tree) (holds : Bool) : (env.narrow calls t holds).alike env := by
  induction env, t, holds using Names.narrow.induct (calls := calls) with
  | case1 env of holds ih => simp only [Names.narrow]; exact ih
  | case2 => simp only [Names.narrow]; exact refine_alike ..
  | case3 env left right one two => simp only [Names.narrow]; exact alike_trans two one
  | _ => 
    unfold Names.narrow
    repeat' (first | exact alike_refl _ | exact refine_alike .. | exact alike_trans (refine_alike ..) (refine_alike ..) | split | simp_all)

/-- The value that one step was done with. -/
theorem one_parts (c : calls.sound functions taken) {base : Names} {p q : Places} {how : Nat} {of : Tree} {k : Known} {v : Worth} (f : Fine taken base p)
    (known : (Tree.one how of).known calls base = some k) (e : Ends (fun n => (Tree.one how of).worth functions n p) (v, q)) :
    ∃ a w, of.known calls base = some a ∧ a.fit.one how = some k.fit ∧ Ends (fun n => of.worth functions n p) (w, q) ∧ a.holds taken w ∧ one how w = some v := by
  simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at known
  obtain ⟨a, ha, fit, hf, rfl⟩ := known
  obtain ⟨w, r, ⟨N, e'⟩, hw, _⟩ := good_tree c base of a ha p f
  obtain ⟨x, hx, _⟩ := one_fits hf hw.1
  have same : Ends (fun n => (Tree.one how of).worth functions n p) (x, r) := Ends.step N fun n hn => by
    have := e' n hn; dsimp only at this; simp [Tree.worth, this, hx]
  have := same.one e
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨a, w, ha, hf, ⟨N, e'⟩, hw, hx⟩

theorem two_parts (c : calls.sound functions taken) {base : Names} {p q : Places} {how : Nat} {left right : Tree} {k : Known} {v : Worth} (f : Fine taken base p)
    (known : (Tree.two how left right).known calls base = some k) (e : Ends (fun n => (Tree.two how left right).worth functions n p) (v, q)) :
    ∃ a b x y r, left.known calls base = some a ∧ right.known calls base = some b ∧ Fit.two how a.fit b.fit = some k.fit ∧ Ends (fun n => left.worth functions n p) (x, r) ∧ Keeps base p r ∧
      Ends (fun n => right.worth functions n r) (y, q) ∧ a.holds taken x ∧ b.holds taken y ∧ two how x y = some v := by
  simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at known
  obtain ⟨a, ha, b, hb, fit, hf, rfl⟩ := known
  obtain ⟨x, r, ⟨N, e1⟩, hx, keep⟩ := good_tree c base left a ha p f
  obtain ⟨y, s, ⟨M, e2⟩, hy, _⟩ := good_tree c base right b hb r (f.near keep)
  obtain ⟨z, hz, _⟩ := two_fits hf hx.1 hy.1
  have same : Ends (fun n => (Tree.two how left right).worth functions n p) (z, s) := Ends.step (max N M) fun n hn => by
    have := e1 n (by omega); have := e2 n (by omega); dsimp only at *; simp [Tree.worth, *]
  have := same.one e
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact ⟨a, b, x, y, r, ha, hb, hf, ⟨N, e1⟩, keep, ⟨M, e2⟩, hx, hy, hz⟩

/-- Both sides of `&&`, where it came out true. -/
theorem both_parts (c : calls.sound functions taken) {base : Names} {p q : Places} {left right : Tree} {k : Known} {a : UInt64} (f : Fine taken base p)
    (known : (Tree.both left right).known calls base = some k) (e : Ends (fun n => (Tree.both left right).worth functions n p) (.number a, q)) (yes : a ≠ 0) :
    ∃ x y v w r, left.known calls base = some x ∧ right.known calls base = some y ∧ Ends (fun n => left.worth functions n p) (.number v, r) ∧ Keeps base p r ∧
      Ends (fun n => right.worth functions n r) (.number w, q) ∧ v ≠ 0 ∧ w ≠ 0 := by
  simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at known
  obtain ⟨x, hx, y, hy, known⟩ := known
  split at known
  · rename_i num num'
    obtain ⟨v, r, ⟨N, e1⟩, hv, keep⟩ := good_tree c base left x hx p f
    have hv := hv.1; rw [num] at hv
    obtain ⟨v, rfl⟩ := bits_is hv
    by_cases zero : v = 0
    · have same : Ends (fun n => (Tree.both left right).worth functions n p) (truth false, r) := Ends.step N fun n hn => by
        have := e1 n hn; dsimp only at this; simp [Tree.worth, this, zero]
      have := same.one e
      simp only [truth, Prod.mk.injEq, Worth.number.injEq] at this
      exact absurd this.1.symm yes
    · obtain ⟨w, s, ⟨M, e2⟩, _, _⟩ := good_tree c base right y hy r (f.near keep)
      have same : Ends (fun n => (Tree.both left right).worth functions n p) (w, s) := Ends.step (max N M) fun n hn => by
        have := e1 n (by omega); have := e2 n (by omega); dsimp only at *; simp [Tree.worth, *]
      have := same.one e
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨x, y, v, a, r, hx, hy, ⟨N, e1⟩, keep, ⟨M, e2⟩, zero, yes⟩
  · contradiction

/-- Both sides of a comparison are known better. The right one was worked out behind the left one, and that changed no name that is known. -/
theorem refined_both {base env : Names} {p q r : Places} {left right : Tree} {v w : Worth} {one other : Fit → Fit} (f : Fine taken env p) (s : env.alike base) (keep : Keeps base p r)
    (e1 : Ends (fun n => left.worth functions n p) (v, r)) (e2 : Ends (fun n => right.worth functions n r) (w, q)) (h1 : ∀ f : Fit, f.holds v → (one f).holds v) (h2 : ∀ f : Fit, f.holds w → (other f).holds w) :
    Fine taken ((env.refine left one).refine right other) p := by
  have a := refined f e1 h1
  have s1 := alike_trans (refine_alike env left one) s
  have b := refined (a.near (alike_keeps s1 keep)) e2 h2
  exact b.near (alike_keeps (alike_trans (refine_alike ..) s1) (keeps_back keep))

theorem less_is {x y c : UInt64} (is : two 20 (.number x) (.number y) = some (.number c)) : c ≠ 0 ↔ int x < int y := by
  simp only [two, Option.some.injEq] at is
  rw [truth_is is, decide_eq_true_eq, Int64.lt_iff_toInt_lt]; rfl

/-- Both sides of a comparison, with what is known of them now. -/
theorem two_now (c : calls.sound functions taken) {base env : Names} {p q : Places} {how : Nat} {left right : Tree} {k a b : Known} {v : Worth} (fb : Fine taken base p) (f : Fine taken env p) (s : env.alike base)
    (known : (Tree.two how left right).known calls base = some k) (e : Ends (fun n => (Tree.two how left right).worth functions n p) (v, q)) (ha : left.known calls env = some a) (hb : right.known calls env = some b) :
    ∃ x y r, Ends (fun n => left.worth functions n p) (x, r) ∧ Keeps base p r ∧ Ends (fun n => right.worth functions n r) (y, q) ∧ a.fit.holds x ∧ b.fit.holds y ∧ two how x y = some v := by
  obtain ⟨_, _, x, y, r, _, _, _, e1, keep, e2, _, _, ho⟩ := two_parts c fb known e
  obtain ⟨x', r', e1', hx, _⟩ := good_tree c env left a ha p f
  have := e1.one e1'; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
  obtain ⟨y', q', e2', hy, _⟩ := good_tree c env right b hb r (f.near (alike_keeps s keep))
  have := e2.one e2'; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
  exact ⟨x, y, r, e1, keep, e2, hx.1, hy.1, ho⟩

theorem number_holds {b : UInt64} {l h : Int} {z : Bool} (not : b ≠ nothing) (lb : l ≤ int b) (bh : int b ≤ h) (nz : z = true → int b ≠ 0) : (Fit.number false l h z).holds (.number b) := by
  simp only [Fit.holds]; exact ⟨b, rfl, .inr ⟨not, lb, bh, nz⟩⟩

/-- `base` is what was known in front of the condition, where all of it was found to fit. -/
theorem narrow_fine (c : calls.sound functions taken) (base : Names) (env : Names) (t : Tree) (holds : Bool) : ∀ (p : Places), Fine taken base p → Fine taken env p → env.alike base → (∃ k, t.known calls base = some k) →
    ∀ a q, Ends (fun n => t.worth functions n p) (.number a, q) → (a ≠ 0 ↔ holds = true) → Fine taken (env.narrow calls t holds) p := by
  induction env, t, holds using Names.narrow.induct (calls := calls) with
  | case1 env of holds ih =>
    intro p fb f s ⟨k, hk⟩ a q e is
    obtain ⟨x, w, hx, _, ew, _, ho⟩ := one_parts c fb hk e
    simp only [Names.narrow]
    cases w with
    | number b =>
      simp only [one, Option.some.injEq] at ho
      have := truth_is ho
      refine ih p fb f s ⟨x, hx⟩ b q ew ?_
      simp only [decide_eq_true_eq] at this
      cases holds <;> simp_all
    | text => simp [one] at ho
    | list => simp [one] at ho
  | case2 env of holds =>
    intro p fb f s ⟨k, hk⟩ a q e is
    obtain ⟨x, w, hx, fit, ew, hw, ho⟩ := one_parts c fb hk e
    simp only [Names.narrow]
    obtain ⟨b, e', zero⟩ := parts_is fit hw.1 ho
    simp only [Worth.number.injEq] at e'; subst e'
    exact refined f ew fun g hg => filled_holds hg (zero.symm.trans is)
  | case3 env left right ih1 ih2 =>
    intro p fb f s ⟨k, hk⟩ a q e is
    obtain ⟨x, y, v, w, r, hx, hy, e1, keep, e2, n1, n2⟩ := both_parts c fb hk e (is.mpr rfl)
    simp only [Names.narrow]
    have f1 := ih1 p fb f s ⟨x, hx⟩ v r e1 (by simp [n1])
    have s1 := alike_trans (narrow_alike calls env left true) s
    have f2 := ih2 r (fb.near keep) (f1.near (alike_keeps s1 keep)) s1 ⟨y, hy⟩ w q e2 (by simp [n2])
    exact f2.near (alike_keeps (alike_trans (narrow_alike ..) s1) (keeps_back keep))
  | case4 env left right l h z _ l' h' z' _ hr hl =>
    intro p fb f s ⟨k, hk⟩ a q e is
    obtain ⟨x, y, r, e1, keep, e2, hx, hy, ho⟩ := two_now c fb f s hk e hl hr
    simp only [Names.narrow, hl, hr, ite_true]
    obtain ⟨x, rfl, n1, a1, a2, a3⟩ := number_is hx
    obtain ⟨y, rfl, n2, b1, b2, b3⟩ := number_is hy
    have less := (less_is ho).mp (is.mpr rfl)
    exact refined_both f s keep e1 e2 (fun g hg => equal_holds hg (number_holds n1 (by omega) (by omega) a3)) (fun g hg => equal_holds hg (number_holds n2 (by omega) (by omega) b3))
  | case5 env left right holds l h z _ l' h' z' _ hr hl no =>
    intro p fb f s ⟨k, hk⟩ a q e is
    obtain ⟨x, y, r, e1, keep, e2, hx, hy, ho⟩ := two_now c fb f s hk e hl hr
    simp only [Names.narrow, hl, hr, no]
    obtain ⟨x, rfl, n1, a1, a2, a3⟩ := number_is hx
    obtain ⟨y, rfl, n2, b1, b2, b3⟩ := number_is hy
    have less : ¬ int x < int y := fun h => no (is.mp ((less_is ho).mpr h))
    exact refined_both f s keep e1 e2 (fun g hg => equal_holds hg (number_holds n1 (by omega) (by omega) a3)) (fun g hg => equal_holds hg (number_holds n2 (by omega) (by omega) b3))
  | case6 env left right holds none_ =>
    intro p fb f s _ a q e is
    simpa only [Names.narrow] using f
  | case7 env how left right _ hh a b hb ha =>
    intro p fb f s ⟨k, hk⟩ c' q e is
    obtain ⟨x, y, r, e1, keep, e2, hx, hy, ho⟩ := two_now c fb f s hk e ha hb
    have same := (same_is hh ho).mp (is.mpr rfl)
    subst same
    have := refined_both f s keep e1 e2 (fun g hg => equal_holds hg hy) (fun g hg => equal_holds hg hx)
    rcases hh with rfl | rfl <;> simpa [Names.narrow, ha, hb] using this
  | case8 env how left right holds _ hh a b hb ha no =>
    intro p fb f s ⟨k, hk⟩ c' q e is
    obtain ⟨x, y, r, e1, keep, e2, hx, hy, ho⟩ := two_now c fb f s hk e ha hb
    have ne := fun h => no (is.mp ((same_is hh ho).mpr h))
    have := refined_both f s keep e1 e2 (fun g hg => other_holds hg hy ne) (fun g hg => other_holds hg hx (fun h => ne h.symm))
    rcases hh with rfl | rfl <;> simpa [Names.narrow, ha, hb, no] using this
  | case9 env how left right holds _ hh none_ =>
    intro p fb f s _ a q e is
    have : env.narrow calls (.two how left right) holds = env := by
      rcases hh with rfl | rfl <;> simp only [Names.narrow] <;> split <;> simp_all
    rw [this]; exact f
  | case10 env how left right holds h1 hh =>
    intro p fb f s _ a q e is
    have : env.narrow calls (.two how left right) holds = env := by
      unfold Names.narrow; split <;> simp_all
    rw [this]; exact f
  | case11 t env holds h1 h2 h3 h4 h5 =>
    intro p fb f s _ a q e is
    have : env.narrow calls t holds = env := by
      unfold Names.narrow; split <;> simp_all
    rw [this]; exact f

end Roleplay.File
