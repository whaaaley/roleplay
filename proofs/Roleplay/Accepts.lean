import Roleplay.Narrows
import Roleplay.File

/-! Each calculation and each function of a file that passes the check comes to a value for everything that may go in, and that value is what the file says. So one that could divide by zero, get too large, take the first item out of an empty list, give something else or never end is refused. -/

namespace Roleplay.File

variable {functions : List Reckon} {calls : Calls} {taken : List Worth}

mutual
theorem empty_holds : ∀ {f : Fit} {w : Worth}, f.empty = true → f.holds w → False
  | .any, _, h, _ => by simp [Fit.empty] at h
  | .number true .., _, h, _ => by simp [Fit.empty] at h
  | .number false .., _, h, is => by
    obtain ⟨_, _, _, _, _, _⟩ := number_is is
    simp only [Fit.empty, decide_eq_true_eq] at h; omega
  | .text .., _, h, _ => by simp [Fit.empty] at h
  | .list .., _, h, _ => by simp [Fit.empty] at h
  | .set true _, _, h, _ => by simp [Fit.empty] at h
  | .set false fields, _, h, is => by
    simp only [Fit.holds, Bool.false_eq_true, and_false, false_or] at is
    obtain ⟨_, _, all⟩ := is
    exact oneEmpty_holds (by simpa [Fit.empty] using h) all
theorem oneEmpty_holds : ∀ {fs : List Fit} {ws : List Worth}, Fit.oneEmpty fs = true → Fit.allHold fs ws → False
  | [], _, h, _ => by simp [Fit.oneEmpty] at h
  | f :: fs, _, h, is => by
    simp only [Fit.allHold] at is
    obtain ⟨_, _, _, one, rest⟩ := is
    simp only [Fit.oneEmpty, Bool.or_eq_true] at h
    exact h.elim (fun h => empty_holds h one) (fun h => oneEmpty_holds h rest)
end

/-- Where something can't be, nobody is. -/
theorem dead_is {env : Names} {p : Places} (f : Fine taken env p) : env.dead = false := by
  cases h : env.dead with
  | false => rfl
  | true =>
    simp only [Names.dead, List.any_eq_true] at h
    obtain ⟨x, mem, h⟩ := h
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp mem
    cases x with
    | none => simp at h
    | some k =>
      obtain ⟨w, _, is⟩ := f.has at_
      exact (empty_holds h is.1).elim

theorem good_lines (c : calls.sound functions taken) : ∀ (ls : List Line) (env : Names) (gives : Fit), Line.right calls env gives ls = true → ∀ p, Fine taken env p →
    ∃ w, Ends (fun n => Line.worths functions n p ls) (.answer w) ∧ gives.holds w
  | [], _, _, h, _, _ => by simp [Line.right] at h
  | .set place is :: more, env, gives, h, p, f => by
    simp only [Line.right] at h
    split at h
    · rename_i next e
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨k, hk, hn⟩ := e
      obtain ⟨w, q, ⟨N, e1⟩, hw, keep⟩ := good_tree c env is k hk p f
      obtain ⟨put, f', _⟩ := (f.near keep).put hn hw
      obtain ⟨v, ⟨M, e2⟩, hv⟩ := good_lines c more next gives h _ f'
      refine ⟨v, Ends.step (max (N + 1) M) fun n hn => ?_, hv⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have a := e1 m (by omega); have b := e2 (m + 1) (by omega); dsimp only at a b
      simp [Line.worths, Line.worth, a, put, b]
    · contradiction
  | .if_ holds lines :: more, env, gives, h, p, f => by
    simp only [Line.right] at h
    split at h
    · rename_i _ _ _ _ below hk
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨w, q, ⟨N, e1⟩, hw, keep⟩ := good_tree c env holds _ hk p f
      obtain ⟨b, rfl⟩ := bits_is hw.1
      by_cases zero : b = 0
      · have f' := narrow_fine c env env holds false p f f (alike_refl env) ⟨_, hk⟩ b q ⟨N, e1⟩ (by simp [zero])
        obtain ⟨v, ⟨M, e2⟩, hv⟩ := good_lines c more _ gives (h.2.resolve_left (by simp [dead_is f'])) q (f'.near (alike_keeps (narrow_alike ..) keep))
        refine ⟨v, Ends.step (max (N + 1) M) fun n hn => ?_, hv⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have a := e1 m (by omega); have b := e2 (m + 1) (by omega); dsimp only at a b
        simp [Line.worths, Line.worth, a, zero, b]
      · have f' := narrow_fine c env env holds true p f f (alike_refl env) ⟨_, hk⟩ b q ⟨N, e1⟩ (by simp [zero])
        obtain ⟨v, ⟨M, e2⟩, hv⟩ := good_lines c lines _ gives (h.1.resolve_left (by simp [dead_is f'])) q (f'.near (alike_keeps (narrow_alike ..) keep))
        refine ⟨v, Ends.step (max N M + 1) fun n hn => ?_, hv⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have a := e1 m (by omega); have b := e2 m (by omega); dsimp only at a b
        simp [Line.worths, Line.worth, a, zero, b]
    · contradiction
  | .ret is :: more, env, gives, h, p, f => by
    simp only [Line.right] at h
    split at h
    · rename_i k hk
      obtain ⟨w, q, ⟨N, e1⟩, hw, _⟩ := good_tree c env is k hk p f
      refine ⟨w, Ends.step (N + 1) fun n hn => ?_, Fit.into_holds _ _ _ _ h hw.1⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have a := e1 m (by omega); dsimp only at a
      simp [Line.worths, Line.worth, a]
    · contradiction
termination_by ls => sizeOf ls

theorem allHold_ext : ∀ {fs : List Fit} {ws : List Worth}, ws.length = fs.length → (∀ (i : Nat) (f : Fit) (w : Worth), fs[i]? = some f → ws[i]? = some w → f.holds w) → Fit.allHold fs ws
  | [], ws, l, _ => by simp only [Fit.allHold]; exact List.eq_nil_of_length_eq_zero (by simpa using l)
  | f :: fs, [], l, _ => by simp at l
  | f :: fs, w :: ws, l, h => by
    simp only [Fit.allHold]
    exact ⟨w, ws, rfl, h 0 f w (by simp) (by simp), allHold_ext (by simpa using l) fun i g v h1 h2 => h (i + 1) g v (by simpa using h1) (by simpa using h2)⟩

theorem these_hold {s : Sign} {ks : List Known} {ws : List Worth} (h : s.takesThese ks = true) (those : Those taken ks ws) : Fit.allHold s.takes ws := by
  simp only [Sign.takesThese, Bool.and_eq_true, beq_iff_eq] at h
  have all := those.fits
  have long := Fit.allHold_length all
  refine allHold_ext (by rw [long, h.1]; simp) fun i f w h1 h2 => ?_
  have less : i < ks.length := by rw [← h.1]; exact (List.getElem?_eq_some_iff.mp h1).1
  obtain ⟨v, hv, is⟩ := Fit.allHold_get all (i := i) (f := ks[i].fit) (by simp [less])
  rw [h2] at hv; simp only [Option.some.injEq] at hv; subst hv
  have := List.all_eq_true.mp h.2 (ks[i], f) (List.mem_iff_getElem?.mpr ⟨i, by simp [List.getElem?_zip_eq_some, less, h1]⟩)
  exact Fit.into_holds _ _ _ _ this is

theorem those_get : ∀ {ks : List Known} {ws : List Worth}, Those taken ks ws → ∀ {i : Nat} {k : Known}, ks[i]? = some k → ∃ w, ws[i]? = some w ∧ k.holds taken w
  | [], _, _, _, _, h => by simp at h
  | k' :: ks, _, those, i, k, h => by
    obtain ⟨x, more, rfl, one, rest⟩ := those
    cases i with
    | zero => simp at h; subst h; exact ⟨x, by simp, one⟩
    | succ i => simpa using those_get rest (i := i) (by simpa using h)

/-- What is known at the beginning is true. -/
theorem begins_fine {s : Sign} {names : Nat} {ws : List Worth} (all : Fit.allHold s.takes ws) : Fine ws (s.env names) (ws.map some ++ List.replicate (names - ws.length) none) := by
  have long := Fit.allHold_length all
  refine ⟨by simp [Sign.env, long], fun {i} {k} h => ?_⟩
  simp only [Sign.env] at h
  by_cases less : i < s.takes.length
  · rw [List.getElem?_append_left (by simpa using less)] at h
    simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem less, Option.map_some, Option.some.injEq, Nat.zero_add] at h
    subst h
    obtain ⟨w, hw, is⟩ := Fit.allHold_get all (List.getElem?_eq_getElem less)
    exact ⟨w, by rw [List.getElem?_append_left (by simpa [long] using less)]; simp [hw], is, w, hw, by simp⟩
  · rw [List.getElem?_append_right (by simpa using less)] at h
    have := List.mem_of_getElem? h
    simp at this

theorem fits_length : ∀ l : List (String × Shape), (Shape.fits l).length = l.length
  | [] => rfl
  | (_, _) :: more => by simp [Shape.fits, fits_length more]

/-- A function gives what its heading says, for all that may go in. -/
def Works (functions : List Reckon) (r : Reckon) : Prop :=
  ∀ ws, Fit.allHold (Shape.fits r.takes) ws → ∃ w, Ends (fun n => r.worth functions n ws) w ∧ r.gives.fit.holds w

theorem signs_long {r : Reckon} {s : Sign} (h : s ∈ r.signs) : s.takes.length = r.takes.length := by
  unfold Reckon.signs at h
  split at h
  · simp at h; subst h; exact fits_length _
  · rename_i e _
    simp only [List.mem_map] at h
    obtain ⟨_, _, rfl⟩ := h
    have := congrArg List.length e
    simp only [Reckon.sign, fits_length] at this
    simpa using this.symm
  · simp at h

/-- One of the cases fits. -/
theorem signs_all {r : Reckon} (h : r.complete = true) {ws : List Worth} (all : Fit.allHold (Shape.fits r.takes) ws) :
    ∃ s ∈ r.signs, Fit.allHold s.takes ws ∧ ∀ w, s.gives.holds w → r.gives.fit.holds w := by
  cases e : r.cases with
  | nil => exact ⟨r.sign, by simp [Reckon.signs, e], all, fun _ h => h⟩
  | cons first more =>
    simp only [Reckon.complete, e, List.isEmpty_cons, Bool.false_or] at h
    split at h
    · rename_i low high z t
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have t' : Shape.fits r.takes = [.number false low high z] := t
      rw [t'] at all
      simp only [Fit.allHold] at all
      obtain ⟨x, _, rfl, hx, rfl⟩ := all
      obtain ⟨b, rfl, not, lb, bh, _⟩ := number_is hx
      have less : (int b - low).toNat < (first :: more).length := by omega
      have is : low + ((int b - low).toNat : Int) = int b := by omega
      let s : Sign := { takes := [.number false (low + ((int b - low).toNat : Int)) (low + ((int b - low).toNat : Int)) false], gives := .number false (int (.ofNat (first :: more)[(int b - low).toNat])) (int (.ofNat (first :: more)[(int b - low).toNat])) false }
      have mem : s ∈ r.signs := by
        simp only [Reckon.signs, e, t]
        exact List.mem_map.mpr ⟨((first :: more)[(int b - low).toNat], (int b - low).toNat), List.mem_iff_getElem?.mpr ⟨(int b - low).toNat, by rw [List.getElem?_zipIdx, List.getElem?_eq_getElem less]; simp⟩, rfl⟩
      refine ⟨s, mem, ?_, fun w => Fit.into_holds _ _ _ w (List.all_eq_true.mp h.2 s mem)⟩
      simp only [s, Fit.allHold, is]
      exact ⟨_, _, rfl, number_holds not (by omega) (by omega) (by simp), rfl⟩
    · contradiction

/-- One call, when what it calls itself works, itself included for what is smaller. -/
theorem one_call {itself by_ : Nat} {r : Reckon} (before : ∀ i < itself, ∀ q, functions[i]? = some q → Works functions q) (here : itself < functions.length → functions[itself]? = some r)
    (names : r.takes.length ≤ r.names) (right : ∀ s ∈ r.signs, Line.right (allowed functions itself r.signs by_) (s.env r.names) s.gives r.lines = true) (ws : List Worth)
    (again : ∀ g g' vs, ws[by_]? = some g → vs[by_]? = some g' → g'.size < g.size → ∀ s ∈ r.signs, Fit.allHold s.takes vs → ∃ w, Ends (fun n => r.worth functions n vs) w ∧ s.gives.holds w)
    (s : Sign) (mem : s ∈ r.signs) (all : Fit.allHold s.takes ws) : ∃ w, Ends (fun n => r.worth functions n ws) w ∧ s.gives.holds w := by
  have c : (allowed functions itself r.signs by_).sound functions ws := by
    intro function those gives vs h is
    unfold allowed at h
    split at h
    · rename_i less
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨q, hq, h⟩ := h
      split at h
      · rename_i fit
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨w, e, hw⟩ := before function less q hq vs (these_hold fit is)
        exact ⟨q, w, hq, e, hw⟩
      · contradiction
    · split at h
      · rename_i own
        obtain ⟨rfl, less, smaller⟩ := own
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        have mem' := List.mem_of_find?_eq_some ht
        have fit := List.find?_some ht
        cases e : those[by_]? with
        | none => simp [e] at smaller
        | some k =>
          have below : k.below = some (by_, true) := by simpa [e] using smaller
          obtain ⟨g', hg', hk⟩ := those_get is e
          have under := hk.2; rw [below] at under
          obtain ⟨g, hg, size⟩ := under
          obtain ⟨w, e, hw⟩ := again g g' vs hg hg' (by simp at size; omega) t mem' (these_hold fit is)
          exact ⟨r, w, here less, e, hw⟩
      · contradiction
  have long := (Fit.allHold_length all).trans (signs_long mem)
  obtain ⟨w, ⟨N, e⟩, hw⟩ := good_lines c r.lines _ _ (right s mem) _ (begins_fine all)
  refine ⟨w, Ends.step N fun n hn => ?_, hw⟩
  have := e n hn; dsimp only at this
  simp only [Reckon.worth, this, long, names, and_self, ite_true, Option.bind_eq_bind, Option.bind_some]
  rw [← long, this]; rfl

theorem every_call {itself by_ : Nat} {r : Reckon} (before : ∀ i < itself, ∀ q, functions[i]? = some q → Works functions q) (here : itself < functions.length → functions[itself]? = some r)
    (names : r.takes.length ≤ r.names) (right : ∀ s ∈ r.signs, Line.right (allowed functions itself r.signs by_) (s.env r.names) s.gives r.lines = true) :
    ∀ (size : Nat) (ws : List Worth), (∀ g, ws[by_]? = some g → g.size < size) → ∀ s ∈ r.signs, Fit.allHold s.takes ws → ∃ w, Ends (fun n => r.worth functions n ws) w ∧ s.gives.holds w := by
  intro size
  induction size with
  | zero => exact fun ws small => one_call before here names right ws fun g _ _ hg => absurd (small g hg) (by omega)
  | succ size ih => exact fun ws small => one_call before here names right ws fun g g' vs hg hg' less => ih vs fun x hx =>
      Option.some.inj (hg'.symm.trans hx) ▸ Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ (small g hg))

theorem reckon_works {itself : Nat} {r : Reckon} (before : ∀ i < itself, ∀ q, functions[i]? = some q → Works functions q) (here : itself < functions.length → functions[itself]? = some r)
    (fits : r.fits functions itself = true) : Works functions r := by
  intro ws all
  simp only [Reckon.fits, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at fits
  obtain ⟨⟨⟨⟨_, names⟩, _⟩, complete⟩, by_, _, right⟩ := fits
  obtain ⟨s, mem, hs, wider⟩ := signs_all complete all
  obtain ⟨w, e, hw⟩ := every_call before here names right ((ws[by_]?.map Worth.size).getD 0 + 1) ws (fun g hg => by simp [hg]) s mem hs
  exact ⟨w, e, wider w hw⟩

theorem functions_work (all : ∀ (i : Nat) (r : Reckon), functions[i]? = some r → r.fits functions i = true) : ∀ (i : Nat) (r : Reckon), functions[i]? = some r → Works functions r := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih => exact fun r h => reckon_works ih (fun _ => h) (all i r h)

theorem fits_each {f : File} (ok : f.fits = true) : (∀ r ∈ f.calculations.map (·.2), r.fits f.functions f.functions.length = true) ∧ ∀ (i : Nat) (r : Reckon), f.functions[i]? = some r → r.fits f.functions i = true := by
  simp only [File.fits, File.reckons, Bool.and_eq_true] at ok
  exact ⟨List.all_eq_true.mp ok.2.2.1.2, fun i r h => List.all_eq_true.mp ok.2.2.2 (r, i) (List.mem_iff_getElem?.mpr ⟨i, by simp [List.getElem?_zipIdx, h]⟩)⟩

theorem names_are_few {f : File} (ok : f.fits = true) {r : Reckon} (mem : r ∈ f.calculations.map (·.2) ++ f.functions) : r.names ≤ 2 ^ 20 := by
  have few : ∀ i, r.fits f.functions i = true → r.names ≤ 2 ^ 20 := fun i h => by
    simp only [Reckon.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  rcases List.mem_append.mp mem with mem | mem
  · exact few _ ((fits_each ok).1 r mem)
  · obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp mem
    exact few i ((fits_each ok).2 i r h)

/-- Whatever passes the check works for all that may go in: it comes to a value, and the value is what the file says it gives. So what doesn't is refused. -/
theorem refuses_what_does_not_fit {f : File} (ok : f.fits = true) {r : Reckon} (mem : r ∈ f.calculations.map (·.2) ++ f.functions) {ws : List Worth} (takes : Fit.allHold (Shape.fits r.takes) ws) :
    ∃ n w, r.worth f.functions n ws = some w ∧ r.gives.fit.holds w := by
  obtain ⟨calculations, each⟩ := fits_each ok
  have work := functions_work each
  have works : Works f.functions r := by
    rcases List.mem_append.mp mem with mem | mem
    · exact reckon_works (fun i _ => work i) (fun h => absurd h (Nat.lt_irrefl _)) (calculations r mem)
    · obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp mem
      exact work i r h
  obtain ⟨w, ⟨n, e⟩, hw⟩ := works ws takes
  exact ⟨n, w, e n (Nat.le_refl n), hw⟩

end Roleplay.File
