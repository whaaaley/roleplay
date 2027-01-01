import Roleplay.Sound

/-! Every part of a calculation that passes comes to a value that fits, whatever it is made of. -/

namespace Roleplay.File

variable {functions : List Reckon} {calls : Calls} {taken : List Worth}

theorem Fine.back {env next : Names} {p : Places} (w : env.within next) (long : next.length = env.length) (f : Fine taken next p) : Fine taken env p :=
  ⟨f.long.trans long, fun h => f.has (w _ _ h)⟩

theorem put_long {env next : Names} {place : Nat} {k : Known} (h : env.put place k = some next) : next.length = env.length := by rw [(put_is h).2]; simp

theorem within_trans {a b c : Names} (x : a.within b) (y : b.within c) : a.within c := fun i k h => y i k (x i k h)

mutual
theorem good_tree (c : calls.sound functions taken) (env : Names) : ∀ (t : Tree) (k : Known), t.known calls env = some k → Good functions taken env t k
  | .fixed bits, k, h => by
    intro p f
    refine ⟨_, p, Ends.step 0 fun n _ => by simp only [Tree.worth]; rfl, ?_, Near.same ..⟩
    simp only [Tree.known] at h
    split at h <;> (simp only [Option.some.injEq] at h; subst h)
    · rename_i is
      exact ⟨by rw [is]; exact Fit.maybe_holds rfl, trivial⟩
    · rename_i not
      exact ⟨by simp only [Fit.holds]; exact ⟨_, rfl, .inr ⟨not, by omega, by omega, by simp⟩⟩, trivial⟩
  | .text letters, k, h => by
    intro p f
    refine ⟨_, p, Ends.step 0 fun n _ => by simp only [Tree.worth]; rfl, ?_, Near.same ..⟩
    simp only [Tree.known] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨by simp only [Fit.holds]; exact .inr ⟨_, rfl, by simp, by simp⟩, trivial⟩
    · contradiction
  | .name place, k, h => by
    intro p f
    simp only [Tree.known, Names.known] at h
    have h : env[place]? = some (some k) := by
      cases e : env[place]? with
      | none => simp [e] at h
      | some x => simp [e] at h; rw [h]
    obtain ⟨w, hw, is⟩ := f.has h
    exact ⟨w, p, Ends.step 0 fun n _ => by simp [Tree.worth, worth_is hw], is, Near.same ..⟩
  | .one how of, k, h => by
    intro p f
    simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, fit, hf, rfl⟩ := h
    obtain ⟨w, q, ⟨N, e⟩, hw, keep⟩ := good_tree c env of a ha p f
    obtain ⟨v, one_, hv⟩ := one_fits hf hw.1
    refine ⟨v, q, Ends.step N fun n hn => ?_, ⟨hv, ?_⟩, keep⟩
    · have := e n hn; dsimp only at this
      simp [Tree.worth, this, one_]
    · dsimp only
      split
      · rename_i twelve; subst twelve
        cases e' : a.below with
        | none => simp [Under]
        | some x =>
          obtain ⟨i, less⟩ := x
          have under := hw.2; rw [e'] at under
          obtain ⟨g, at_, size⟩ := under
          refine ⟨g, at_, ?_⟩
          cases w with
          | list l => cases l with
            | nil => simp [one] at one_
            | cons x more =>
              simp only [one, Option.some.injEq] at one_; subst one_
              simp only [Worth.size, List.length_cons] at size ⊢
              simp only [ite_true]; split at size <;> omega
          | number => simp [one] at one_
          | text => simp [one] at one_
      · trivial
  | .two how left right, k, h => by
    intro p f
    simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, fit, hf, rfl⟩ := h
    obtain ⟨v, q, ⟨N, e⟩, hv, keep⟩ := good_tree c env left a ha p f
    obtain ⟨w, r, ⟨M, e'⟩, hw, keep'⟩ := good_tree c env right b hb q (f.near keep)
    obtain ⟨x, two_, hx⟩ := two_fits hf hv.1 hw.1
    refine ⟨x, r, Ends.step (max N M) fun n hn => ?_, ⟨hx, less_holds hv hw.1 two_ hf⟩, keep.trans keep'⟩
    have := e n (by omega); have := e' n (by omega); dsimp only at *
    simp [Tree.worth, *]
  | .both left right, k, h => by
    intro p f
    simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    split at h
    · rename_i low high _ num num'
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨v, q, ⟨N, e⟩, hv, keep⟩ := good_tree c env left a ha p f
      have hv := hv.1; rw [num] at hv
      obtain ⟨v, rfl⟩ := bits_is hv
      by_cases zero : v = 0
      · refine ⟨truth false, q, Ends.step N fun n hn => ?_, ⟨?_, trivial⟩, keep⟩
        · have := e n hn; dsimp only at this
          simp [Tree.worth, this, zero]
        · have z : int 0 = 0 := by decide
          simp only [Fit.holds, truth]
          exact ⟨_, rfl, .inr ⟨by decide, by simp [z]; omega, by simp [z]; omega, by simp⟩⟩
      · obtain ⟨w, r, ⟨M, e'⟩, hw, keep'⟩ := good_tree c env right b hb q (f.near keep)
        have hw := hw.1; rw [num'] at hw
        obtain ⟨w, rfl, not, from_, to_, _⟩ := number_is hw
        refine ⟨.number w, r, Ends.step (max N M) fun n hn => ?_, ⟨?_, trivial⟩, keep.trans keep'⟩
        · have := e n (by omega); have := e' n (by omega); dsimp only at *
          simp [Tree.worth, *]
        · simp only [Fit.holds]
          exact ⟨_, rfl, .inr ⟨not, by omega, by omega, by simp⟩⟩
    · contradiction
  | .part place of, k, h => by
    intro p f
    simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨w, q, ⟨N, e⟩, hw, keep⟩ := good_tree c env of a ha p f
    have hw := hw.1
    split at h
    · rename_i fields is
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, rfl⟩ := h
      rw [is] at hw
      simp only [Fit.holds, Bool.false_eq_true, and_false, false_or] at hw
      obtain ⟨ws, rfl, all⟩ := hw
      obtain ⟨v, hv, fits⟩ := Fit.allHold_get all hx
      refine ⟨v, q, Ends.step N fun n hn => ?_, ⟨fits, trivial⟩, keep⟩
      have := e n hn; dsimp only at this
      simp [Tree.worth, this, hv]
    · rename_i low _ item is
      split at h
      · rename_i less
        simp only [Option.some.injEq] at h; subst h
        rw [is] at hw
        simp only [Fit.holds, Bool.false_eq_true, and_false, false_or] at hw
        obtain ⟨ws, rfl, lw, _, all⟩ := hw
        have there : place < ws.length := by omega
        refine ⟨ws[place], q, Ends.step N fun n hn => ?_, ⟨all _ (List.getElem_mem there), trivial⟩, keep⟩
        have := e n hn; dsimp only at this
        simp [Tree.worth, this, there]
      · contradiction
    · contradiction
  | .call function inputs, k, h => by
    intro p f
    simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ks, hk, gives, hc, rfl⟩ := h
    obtain ⟨ws, q, ⟨N, e⟩, those, keep⟩ := good_trees c env inputs ks hk p f
    obtain ⟨r, w, hr, ⟨M, e'⟩, fits⟩ := c function ks gives ws hc those
    refine ⟨w, q, Ends.step (max N M) fun n hn => ?_, ⟨fits, trivial⟩, keep⟩
    have := e n (by omega); have := e' n (by omega); dsimp only at *
    simp [Tree.worth, *]
  | .list items, k, h => by
    intro p f
    simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ks, hk, rfl⟩ := h
    obtain ⟨ws, q, ⟨N, e⟩, those, keep⟩ := good_trees c env items ks hk p f
    refine ⟨.list ws, q, Ends.step N fun n hn => ?_, ⟨by simp only [Fit.holds]; exact .inr ⟨_, rfl, those.fits⟩, trivial⟩, keep⟩
    have := e n hn; dsimp only at this
    simp [Tree.worth, this]
  | .bind place is then_, k, h => by
    intro p f
    simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, next, hn, h⟩ := h
    obtain ⟨w, q, ⟨N, e⟩, hw, keep⟩ := good_tree c env is a ha p f
    obtain ⟨put, f', keep'⟩ := (f.near keep).put hn hw
    obtain ⟨v, r, ⟨M, e'⟩, hv, keep''⟩ := good_tree c next then_ k h _ f'
    refine ⟨v, r, Ends.step (max N M) fun n hn => ?_, hv, (keep.trans keep').trans (Near.back (put_within hn) (by simp) keep'')⟩
    have := e n (by omega); have := e' n (by omega); dsimp only at *
    simp [Tree.worth, *]
  | .keep left item count of only is, k, h => by
    intro p f
    simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, ⟨l, hi, inside⟩, it, e1, h1, e2, h2, e3, h3, _, ht, b, hb, rfl⟩ := h
    obtain ⟨w, q, ⟨N, e⟩, hw, keep⟩ := good_tree c env of a ha p f
    obtain ⟨ws, rfl, lw, wh, all⟩ := Fit.items_holds it hw.1
    have any : ∀ w, Known.holds taken { fit := .any } w := fun w => ⟨by simp [Fit.holds], trivial⟩
    obtain ⟨put1, f1, k1⟩ := (f.near keep).put h1 (any (.list ws))
    obtain ⟨put2, f2, k2⟩ := f1.put h2 (any (.number 0))
    have l1 := put_there h1
    have l2 := put_within h2 _ _ l1
    have c2 := put_there h2
    have ne : left ≠ count := by rintro rfl; rw [(put_is h2).1] at l1; simp at l1
    have less1 : left < q.length := by rw [(f.near keep).long]; exact (List.getElem?_eq_some_iff.mp (put_is h1).1).1
    have less2 : count < (q.set left (some (.list ws))).length := by rw [f1.long]; exact (List.getElem?_eq_some_iff.mp (put_is h2).1).1
    obtain ⟨out, r, ⟨M, e'⟩, near, long, full, fits⟩ := keeps_ends h3 l2 c2 ne (good_truths c e3 only ht) (good_tree c e3 is b hb) ws _ [] f2
      (by rw [List.getElem?_set_ne ne.symm, List.getElem?_set_self less1]) (List.getElem?_set_self less2) all
    have w12 := within_trans (put_within h1) (put_within h2)
    have back : Keeps env ((q.set left (some (.list ws))).set count (some (.number 0))) r := by
      refine Near.back w12 (fun i hi => ?_) near
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact (put_is h1).1
      · cases e : env[i]? with
        | none => have := (put_is h2).1; rw [(put_is h1).2, List.getElem?_set_ne ne, e] at this; simp at this
        | some x => have := (put_is h2).1; rw [(put_is h1).2, List.getElem?_set_ne ne, e] at this; exact this
    have k12 : Keeps env q ((q.set left (some (.list ws))).set count (some (.number 0))) := k1.trans (Near.back (put_within h1) (by simp) k2)
    refine ⟨.list out, r, Ends.step (max N M) fun n hn => ?_, ⟨?_, trivial⟩, (keep.trans k12).trans back⟩
    · have a := e n (by omega); have b := e' n (by omega); dsimp only at a b
      simp only [List.nil_append] at b
      simp only [Tree.worth, a, Option.bind_eq_bind, Option.bind_some, put1, put2]
      exact b
    · simp only [Fit.holds]
      refine .inr ⟨out, rfl, ?_, by omega, fits⟩
      split
      · rename_i empty; have := full (by simpa using empty); omega
      · omega
  | .sum left item of is, k, h => by
    intro p f
    simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, ⟨l, hi, inside⟩, it, e1, h1, e2, h2, b, hb, h⟩ := h
    dsimp only at h h2
    obtain ⟨w, q, ⟨N, e⟩, hw, keep⟩ := good_tree c env of a ha p f
    obtain ⟨ws, rfl, lw, wh, all⟩ := Fit.items_holds it hw.1
    have any : ∀ w, Known.holds taken { fit := .any } w := fun w => ⟨by simp [Fit.holds], trivial⟩
    obtain ⟨put1, f1, k1⟩ := (f.near keep).put h1 (any (.list ws))
    have less1 : left < q.length := by rw [(f.near keep).long]; exact (List.getElem?_eq_some_iff.mp (put_is h1).1).1
    split at h
    · rename_i low high _ num
      split at h
      · rename_i small
        simp only [Option.some.injEq] at h; subst h
        have zero : int 0 = 0 := by decide
        obtain ⟨sum, r, ⟨M, e'⟩, near, from_, to_⟩ := sums_ends num h2 (put_there h1) (good_tree c e2 is b hb) small ws _ 0 0 f1 (List.getElem?_set_self less1) all (by omega) (by simp [zero]) (by simp [zero])
        refine ⟨.number sum, r, Ends.step (max N M) fun n hn => ?_, ⟨?_, trivial⟩, (keep.trans k1).trans (Near.back (put_within h1) (by simpa using (put_is h1).1) near)⟩
        · have a := e n (by omega); have b := e' n (by omega); dsimp only at a b
          simp only [Tree.worth, a, Option.bind_eq_bind, Option.bind_some, put1]
          exact b
        · rw [Nat.zero_add] at from_ to_
          have s := within_is small
          have s1 := span (low := low) (k := ws.length) (h := hi) wh
          have s2 := span (low := high) (k := ws.length) (h := hi) wh
          have m1 := (mul_from (l := l) (h := hi) (x := ws.length) (y := low) (by omega) (by omega)).1
          have m2 := (mul_from (l := l) (h := hi) (x := ws.length) (y := high) (by omega) (by omega)).2
          simp only [Fit.holds]
          exact ⟨_, rfl, .inr ⟨not_nothing (by omega), by omega, by omega, by simp⟩⟩
      · contradiction
    · contradiction
  | .some left item of is, k, h => by
    intro p f
    simp only [Tree.known, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, ⟨l, hi, inside⟩, it, e1, h1, e2, h2, b, hb, h⟩ := h
    obtain ⟨w, q, ⟨N, e⟩, hw, keep⟩ := good_tree c env of a ha p f
    obtain ⟨ws, rfl, lw, wh, all⟩ := Fit.items_holds it hw.1
    have any : ∀ w, Known.holds taken { fit := .any } w := fun w => ⟨by simp [Fit.holds], trivial⟩
    obtain ⟨put1, f1, k1⟩ := (f.near keep).put h1 (any (.list ws))
    have less1 : left < q.length := by rw [(f.near keep).long]; exact (List.getElem?_eq_some_iff.mp (put_is h1).1).1
    split at h
    · rename_i num
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨t, r, ⟨M, e'⟩, near⟩ := somes_ends num h2 (put_there h1) (good_tree c e2 is b hb) ws _ f1 (List.getElem?_set_self less1) all
      refine ⟨truth t, r, Ends.step (max N M) fun n hn => ?_, ⟨yes_holds t, trivial⟩, (keep.trans k1).trans (Near.back (put_within h1) (by simpa using (put_is h1).1) near)⟩
      have a := e n (by omega); have b := e' n (by omega); dsimp only at a b
      simp only [Tree.worth, a, Option.bind_eq_bind, Option.bind_some, put1]
      exact b
    · contradiction
theorem good_trees (c : calls.sound functions taken) (env : Names) : ∀ (ts : List Tree) (ks : List Known), Tree.allKnown calls env ts = some ks → ∀ p, Fine taken env p →
    ∃ ws q, Ends (fun n => Tree.worths functions n p ts) (ws, q) ∧ Those taken ks ws ∧ Keeps env p q
  | [], ks, h, p, f => by
    simp only [Tree.allKnown, Option.some.injEq] at h; subst h
    exact ⟨[], p, Ends.step 0 fun n _ => by simp [Tree.worths], rfl, Near.same ..⟩
  | t :: more, ks, h, p, f => by
    simp only [Tree.allKnown, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨k, hk, ks, hks, rfl⟩ := h
    obtain ⟨w, q, ⟨N, e⟩, hw, keep⟩ := good_tree c env t k hk p f
    obtain ⟨ws, r, ⟨M, e'⟩, those, keep'⟩ := good_trees c env more ks hks q (f.near keep)
    refine ⟨w :: ws, r, Ends.step (max N M) fun n hn => ?_, ⟨w, ws, rfl, hw, those⟩, keep.trans keep'⟩
    have := e n (by omega); have := e' n (by omega); dsimp only at *
    simp [Tree.worths, *]
theorem good_truths (c : calls.sound functions taken) (env : Names) : ∀ (ts : List Tree), Tree.truths calls env ts = some () → AllGood functions taken env ts
  | [], _, p, f => ⟨true, p, Ends.step 0 fun n _ => by simp [alls], Near.same .., by simp⟩
  | t :: more, h, p, f => by
    simp only [Tree.truths, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨k, hk, h⟩ := h
    split at h
    · rename_i num
      obtain ⟨w, q, ⟨N, e⟩, hw, keep⟩ := good_tree c env t k hk p f
      have hw := hw.1; rw [num] at hw
      obtain ⟨b, rfl⟩ := bits_is hw
      by_cases zero : b = 0
      · refine ⟨false, q, Ends.step N fun n hn => ?_, keep, by simp⟩
        have := e n hn; dsimp only at this
        simp [alls, this, zero]
      · obtain ⟨b', r, ⟨M, e'⟩, keep', _⟩ := good_truths c env more h q (f.near keep)
        refine ⟨b', r, Ends.step (max N M) fun n hn => ?_, keep.trans keep', by simp⟩
        have := e n (by omega); have := e' n (by omega); dsimp only at *
        simp [alls, *]
    · contradiction
end

end Roleplay.File
