import Roleplay.Signs

/-! What the check knows of a value is true, and it always comes to one: no calculation that passes divides by zero, gets too large or takes something out of an empty list. -/

namespace Roleplay.File

/-- From some depth on, this gives that and nothing else. -/
def Ends {α : Type} (f : Nat → Option α) (is : α) : Prop := ∃ from_, ∀ n, from_ ≤ n → f n = some is

theorem Ends.one {α : Type} {f : Nat → Option α} {a b : α} (x : Ends f a) (y : Ends f b) : a = b := by
  obtain ⟨n, x⟩ := x
  obtain ⟨m, y⟩ := y
  have := (x (max n m) (by omega)).symm.trans (y (max n m) (by omega))
  simpa using this

/-- One step further down. -/
theorem Ends.step {α : Type} {f : Nat → Option α} {is : α} (from_ : Nat) (h : ∀ n, from_ ≤ n → f (n + 1) = some is) : Ends f is :=
  ⟨from_ + 1, fun n l => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact h m (by omega)⟩

/-- How large or how long it is. `Nothing` is the smallest. -/
def Worth.size : Worth → Nat
  | .number b => (int b + 2 ^ 63).toNat
  | .text l => l.length
  | .list l => l.length

/-- It is no larger than what went in there, or smaller. -/
def Under (taken : List Worth) : Option (Nat × Bool) → Worth → Prop
  | none, _ => True
  | some (i, less), w => ∃ g, taken[i]? = some g ∧ w.size + (if less then 1 else 0) ≤ g.size

def Known.holds (taken : List Worth) (k : Known) (w : Worth) : Prop := k.fit.holds w ∧ Under taken k.below w

/-- All that is known of the names is true. -/
structure Fine (taken : List Worth) (env : Names) (p : Places) : Prop where
  long : p.length = env.length
  has : ∀ {i : Nat} {k : Known}, env[i]? = some (some k) → ∃ w, p[i]? = some (some w) ∧ k.holds taken w

/-- No name that has a value already gets another one, but for those. -/
def Near (env : Names) (but : List Nat) (p q : Places) : Prop :=
  q.length = p.length ∧ ∀ i k, i ∉ but → env[i]? = some (some k) → q[i]? = p[i]?

abbrev Keeps (env : Names) (p q : Places) : Prop := Near env [] p q

theorem Near.same (env : Names) (but : List Nat) (p : Places) : Near env but p p := ⟨rfl, fun _ _ _ _ => rfl⟩
theorem Near.trans {env : Names} {but : List Nat} {p q r : Places} (a : Near env but p q) (b : Near env but q r) : Near env but p r :=
  ⟨b.1.trans a.1, fun i k h1 h2 => (b.2 i k h1 h2).trans (a.2 i k h1 h2)⟩
theorem Near.more {env : Names} {but : List Nat} {p q : Places} (a : Keeps env p q) : Near env but p q := ⟨a.1, fun i k _ h => a.2 i k (by simp) h⟩

/-- The second knows all that the first does. -/
def Names.within (a b : Names) : Prop := ∀ (i : Nat) (k : Known), a[i]? = some (some k) → b[i]? = some (some k)

theorem Near.back {a b : Names} {but : List Nat} {p q : Places} (w : a.within b) (not : ∀ i ∈ but, a[i]? = some none) (h : Near b but p q) : Keeps a p q :=
  ⟨h.1, fun i k _ is => h.2 i k (fun m => by rw [not i m] at is; simp at is) (w i k is)⟩

theorem Fine.near {taken : List Worth} {env : Names} {p q : Places} (f : Fine taken env p) (k : Keeps env p q) : Fine taken env q :=
  ⟨k.1.trans f.long, fun {i} {x} h => by rw [k.2 i x (by simp) h]; exact f.has h⟩

theorem put_is {env next : Names} {place : Nat} {k : Known} (h : env.put place k = some next) : env[place]? = some none ∧ next = env.set place (some k) := by
  unfold Names.put at h
  split at h
  · simp only [Option.some.injEq] at h; exact ⟨by assumption, h.symm⟩
  · contradiction

theorem put_within {env next : Names} {place : Nat} {k : Known} (h : env.put place k = some next) : env.within next := by
  obtain ⟨free, rfl⟩ := put_is h
  intro i x is
  by_cases e : place = i
  · subst e; rw [free] at is; simp at is
  · rwa [List.getElem?_set_ne e]

theorem put_there {env next : Names} {place : Nat} {k : Known} (h : env.put place k = some next) : next[place]? = some (some k) := by
  obtain ⟨free, rfl⟩ := put_is h
  have := (List.getElem?_eq_some_iff.mp free).1
  rw [List.getElem?_set_self this]

theorem put_place {p : Places} {place : Nat} (w : Worth) (h : place < p.length) : p.put place w = some (p.set place (some w)) := by simp [Places.put, h]

/-- A name gets its value. -/
theorem Fine.put {taken : List Worth} {env next : Names} {p : Places} {place : Nat} {k : Known} {w : Worth} (f : Fine taken env p) (h : env.put place k = some next) (is : k.holds taken w) :
    p.put place w = some (p.set place (some w)) ∧ Fine taken next (p.set place (some w)) ∧ Keeps env p (p.set place (some w)) := by
  obtain ⟨free, rfl⟩ := put_is h
  have less : place < p.length := by rw [f.long]; exact (List.getElem?_eq_some_iff.mp free).1
  refine ⟨put_place w less, ⟨by simp [f.long], fun {i} {x} h => ?_⟩, by simp, fun i x _ h => ?_⟩
  · by_cases e : place = i
    · subst e
      rw [List.getElem?_set_self (by rw [← f.long]; exact less)] at h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨w, by rw [List.getElem?_set_self less], is⟩
    · rw [List.getElem?_set_ne e] at h ⊢
      exact f.has h
  · by_cases e : place = i
    · subst e; rw [free] at h; simp at h
    · rw [List.getElem?_set_ne e]

theorem worth_is {p : Places} {place : Nat} {w : Worth} (h : p[place]? = some (some w)) : p.worth place = some w := by simp [Places.worth, h]

def Those (taken : List Worth) : List Known → List Worth → Prop
  | [], ws => ws = []
  | k :: ks, ws => ∃ x more, ws = x :: more ∧ k.holds taken x ∧ Those taken ks more

theorem Those.fits {taken : List Worth} : ∀ {ks : List Known} {ws : List Worth}, Those taken ks ws → Fit.allHold (ks.map (·.fit)) ws
  | [], _, h => by simpa [Those, Fit.allHold] using h
  | _ :: _, _, h => by
    obtain ⟨x, more, rfl, one, rest⟩ := h
    simp only [List.map_cons, Fit.allHold]
    exact ⟨x, more, rfl, one.1, rest.fits⟩

variable {functions : List Reckon} {calls : Calls} {taken : List Worth}

/-- What is known of the calls is true as well. -/
def Calls.sound (functions : List Reckon) (taken : List Worth) (calls : Calls) : Prop :=
  ∀ function those gives ws, calls function those = some gives → Those taken those ws →
    ∃ r w, functions[function]? = some r ∧ Ends (fun n => r.worth functions n ws) w ∧ gives.holds w

/-- What is known of this part is true, wherever it stands. -/
def Good (functions : List Reckon) (taken : List Worth) (env : Names) (t : Tree) (k : Known) : Prop :=
  ∀ p, Fine taken env p → ∃ w q, Ends (fun n => t.worth functions n p) (w, q) ∧ k.holds taken w ∧ Keeps env p q

theorem less_holds {how : Nat} {a : Known} {b : Fit} {v w x : Worth} (left : a.holds taken v) (right : b.holds w) (is : two how v w = some x)
    {f : Fit} (fits : Fit.two how a.fit b = some f) : Under taken (a.less how b) x := by
  unfold Known.less
  split
  · rename_i l h z l' h' z' e
    rw [e] at fits
    have left' := left.1; rw [e] at left'
    obtain ⟨m, rfl, nm, lm, mh, _⟩ := number_is left'
    obtain ⟨n, rfl, _, ln, nh, _⟩ := number_is right
    have c := corners_hold (v := int m - int n) fits ⟨_, by simp; rfl, by omega⟩ ⟨_, by simp; rfl, by omega⟩
    simp only [two, Option.some.injEq] at is
    subst is
    have sub := int_sub (a := m) (b := n) (by omega) (by omega)
    have := above_nothing nm
    have under := left.2
    split
    · cases e' : a.below with
      | none => simp [Under]
      | some x =>
        obtain ⟨i, less⟩ := x
        rw [e'] at under
        obtain ⟨g, at_, size⟩ := under
        refine ⟨g, at_, ?_⟩
        simp only [Worth.size, sub] at size ⊢
        simp only [ite_true]
        split at size <;> omega
    · split
      · cases e' : a.below with
        | none => simp [Under]
        | some x =>
          obtain ⟨i, less⟩ := x
          rw [e'] at under
          obtain ⟨g, at_, size⟩ := under
          refine ⟨g, at_, ?_⟩
          simp only [Worth.size, sub] at size ⊢
          omega
      · simp [Under]
  · simp [Under]

/-! ## Loops -/

/-- One round: the next item gets its name. -/
theorem round_is {env next : Names} {p : Places} {left item : Nat} {inside : Fit} {x : Worth} {more : List Worth} {any : Known} (f : Fine taken env p) (put : env.put item { fit := inside } = some next)
    (known : env[left]? = some (some any)) (free : ∀ w, any.holds taken w) (is : p[left]? = some (some (.list (x :: more)))) (fits : inside.holds x) :
    ∃ q, p.round left item = some (some q) ∧ Fine taken next q ∧ q[left]? = some (some (.list more)) ∧ Near env [left] p q := by
  obtain ⟨unknown, rfl⟩ := put_is put
  have ne : left ≠ item := by rintro rfl; rw [known] at unknown; simp at unknown
  obtain ⟨a, b, c⟩ := f.put put ⟨fits, trivial⟩
  have less : left < p.length := (List.getElem?_eq_some_iff.mp is).1
  refine ⟨(p.set item (some x)).set left (some (.list more)), ?_, ⟨by simp [b.long], fun {i} {k} h => ?_⟩, by rw [List.getElem?_set_self (by simpa using less)], by simp, fun i k h1 h2 => ?_⟩
  · simp [Places.round, worth_is is, ne, a, put_place, less]
  · by_cases e : left = i
    · subst e
      rw [List.getElem?_set_ne ne.symm, known] at h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨_, by rw [List.getElem?_set_self (by simpa using less)], free _⟩
    · rw [List.getElem?_set_ne e]; exact b.has h
  · simp only [List.mem_singleton] at h1
    rw [List.getElem?_set_ne (fun h => h1 h.symm)]
    exact c.2 i k (by simp) h2

theorem round_end {p : Places} {left : Nat} (item : Nat) (is : p[left]? = some (some (.list []))) : p.round left item = some none := by simp [Places.round, worth_is is]

/-- What a list of conditions comes to. -/
def AllGood (functions : List Reckon) (taken : List Worth) (env : Names) (only : List Tree) : Prop :=
  ∀ p, Fine taken env p → ∃ b q, Ends (fun n => alls functions n p only) (b, q) ∧ Keeps env p q ∧ (only = [] → b = true)

theorem keeps_ends {env next : Names} {left item count : Nat} {inside : Fit} {only : List Tree} {is : Tree} {k : Known}
    (put : env.put item { fit := inside } = some next) (l : env[left]? = some (some { fit := .any })) (c : env[count]? = some (some { fit := .any })) (ne : left ≠ count)
    (conditions : AllGood functions taken next only) (good : Good functions taken next is k) :
    ∀ (ws : List Worth) (p : Places) (kept : List Worth), Fine taken env p → p[left]? = some (some (.list ws)) → p[count]? = some (some (.number (.ofNat kept.length))) → (∀ x ∈ ws, inside.holds x) →
      ∃ out q, Ends (fun n => keeps functions n p left item count only is kept) (.list (kept ++ out), q) ∧ Near env [left, count] p q ∧
        out.length ≤ ws.length ∧ (only = [] → out.length = ws.length) ∧ ∀ x ∈ out, k.fit.holds x
  | [], p, kept, f, hl, hc, _ => by
    refine ⟨[], p, Ends.step 0 fun n _ => ?_, Near.same .., by simp, by simp, by simp⟩
    simp [keeps, round_end item hl, worth_is hc]
  | x :: more, p, kept, f, hl, hc, all => by
    have any : ∀ w, Known.holds taken { fit := .any } w := fun w => ⟨by simp [Fit.holds], trivial⟩
    obtain ⟨p1, r1, f1, l1, n1⟩ := round_is f put l any hl (all x (by simp))
    obtain ⟨b, p2, ⟨N2, e2⟩, k2, b2⟩ := conditions p1 f1
    have in_ := put_within put
    have back : Near env [left, count] p p2 := by
      refine ⟨k2.1.trans n1.1, fun i y h1 h2 => ?_⟩
      rw [k2.2 i y (by simp) (in_ _ _ h2), n1.2 i y (by simp at h1 ⊢; exact h1.1) h2]
    have l2 : p2[left]? = some (some (.list more)) := by rw [k2.2 left _ (by simp) (in_ _ _ l), l1]
    have c2 : p2[count]? = some (some (.number (.ofNat kept.length))) := by
      rw [k2.2 count _ (by simp) (in_ _ _ c), n1.2 count _ (by simpa using ne.symm) c, hc]
    have f2 := f1.near k2
    have f2' : Fine taken env p2 := ⟨f2.long.trans (by rw [(put_is put).2]; simp), fun h => f2.has (in_ _ _ h)⟩
    cases b with
    | false =>
      obtain ⟨out, q, ⟨N, e⟩, near, long, full, fits⟩ := keeps_ends put l c ne conditions good more p2 kept f2' l2 c2 (fun y hy => all y (by simp [hy]))
      refine ⟨out, q, Ends.step (max N2 N) fun n hn => ?_, back.trans near, by simp; omega, fun h => absurd (b2 h) (by simp), fits⟩
      have a := e2 n (by omega); have b := e n (by omega)
      dsimp only at a b
      simp [keeps, r1, a, b]
    | true =>
      obtain ⟨w, p3, ⟨N3, e3⟩, w3, k3⟩ := good p2 f2
      have l3 : p3[left]? = some (some (.list more)) := by rw [k3.2 left _ (by simp) (in_ _ _ l), l2]
      have c3 : p3[count]? = some (some (.number (.ofNat kept.length))) := by rw [k3.2 count _ (by simp) (in_ _ _ c), c2]
      have f3 := f2.near k3
      have less : count < p3.length := (List.getElem?_eq_some_iff.mp c3).1
      let p4 := p3.set count (some (.number (.ofNat (kept ++ [w]).length)))
      have near4 : Near env [left, count] p2 p4 := by
        refine ⟨by simp [p4, k3.1], fun i y h1 h2 => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
        rw [List.getElem?_set_ne (fun h => h1.2 h.symm), k3.2 i y (by simp) (in_ _ _ h2)]
      have f4 : Fine taken env p4 := by
        refine ⟨by simp [p4, f3.long, (put_is put).2], fun {i} {y} h => ?_⟩
        by_cases e : count = i
        · subst e
          rw [c] at h; simp only [Option.some.injEq] at h; subst h
          exact ⟨_, List.getElem?_set_self less, any _⟩
        · rw [List.getElem?_set_ne e]; exact f3.has (in_ _ _ h)
      obtain ⟨out, q, ⟨N, e⟩, near, long, full, fits⟩ := keeps_ends put l c ne conditions good more p4 (kept ++ [w]) f4
        (by rw [List.getElem?_set_ne (fun h => ne h.symm)]; exact l3) (List.getElem?_set_self less) (fun y hy => all y (by simp [hy]))
      refine ⟨w :: out, q, Ends.step (max (max N2 N3) N) fun n hn => ?_, (back.trans near4).trans near, by simp; omega, fun h => by simp [full h], ?_⟩
      · have a := e2 n (by omega); have b := e3 n (by omega); have d := e n (by omega)
        dsimp only at a b d
        have one : UInt64.ofNat kept.length + 1 = .ofNat (kept ++ [w]).length := by simp [UInt64.ofNat_add]
        simp only [keeps, r1, a, b, worth_is c3, Option.bind_eq_bind, Option.bind_some, one, put_place _ less]
        rw [d]; simp
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact w3.1
        · exact fits y hy

theorem span {low : Int} {k h : Nat} (kh : k ≤ h) : min 0 (h * low) ≤ k * low ∧ k * low ≤ max 0 (h * low) := by
  have a := (mul_from (l := 0) (h := h) (x := k) (y := low) (by omega) (by omega))
  simp only [Int.zero_mul] at a; omega

theorem sums_ends {env next : Names} {left item : Nat} {inside : Fit} {is : Tree} {low high : Int} {z : Bool} {k : Known} (number : k.fit = .number false low high z) {h : Nat}
    (put : env.put item { fit := inside } = some next) (l : env[left]? = some (some { fit := .any }))
    (good : Good functions taken next is k) (small : within (min 0 (h * low)) (max 0 (h * high)) = true) :
    ∀ (ws : List Worth) (p : Places) (so : UInt64) (done : Nat), Fine taken env p → p[left]? = some (some (.list ws)) → (∀ x ∈ ws, inside.holds x) →
      done + ws.length ≤ h → done * low ≤ int so → int so ≤ done * high →
      ∃ sum q, Ends (fun n => sums functions n p left item is so) (.number sum, q) ∧ Near env [left] p q ∧
        ((done + ws.length : Nat) : Int) * low ≤ int sum ∧ int sum ≤ ((done + ws.length : Nat) : Int) * high
  | [], p, so, done, f, hl, _, _, a, b => by
    refine ⟨so, p, Ends.step 0 fun n _ => ?_, Near.same .., by simpa using a, by simpa using b⟩
    simp [sums, round_end item hl]
  | x :: more, p, so, done, f, hl, all, room, a, b => by
    have any : ∀ w, Known.holds taken { fit := .any } w := fun w => ⟨by simp [Fit.holds], trivial⟩
    obtain ⟨p1, r1, f1, l1, n1⟩ := round_is f put l any hl (all x (by simp))
    obtain ⟨w, p2, ⟨N2, e2⟩, w2, k2⟩ := good p1 f1
    have w2 := w2.1; rw [number] at w2
    obtain ⟨c, rfl, _, lc, ch, _⟩ := number_is w2
    have in_ := put_within put
    have back : Near env [left] p p2 := ⟨k2.1.trans n1.1, fun i y h1 h2 => by rw [k2.2 i y (by simp) (in_ _ _ h2), n1.2 i y h1 h2]⟩
    have l2 : p2[left]? = some (some (.list more)) := by rw [k2.2 left _ (by simp) (in_ _ _ l), l1]
    have f2 := f1.near k2
    have f2' : Fine taken env p2 := ⟨f2.long.trans (by rw [(put_is put).2]; simp), fun h => f2.has (in_ _ _ h)⟩
    have s := within_is small
    simp only [List.length_cons] at room
    have s1 := span (low := low) (k := done + 1) (h := h) (by omega)
    have s2 := span (low := high) (k := done + 1) (h := h) (by omega)
    have m1 : ((done + 1 : Nat) : Int) * low = done * low + low := by rw [Int.natCast_add, Int.add_mul]; simp
    have m2 : ((done + 1 : Nat) : Int) * high = done * high + high := by rw [Int.natCast_add, Int.add_mul]; simp
    have plus := int_add (a := so) (b := c) (by omega) (by omega)
    obtain ⟨sum, q, ⟨N, e⟩, near, from_, to_⟩ := sums_ends number put l good small more p2 (so + c) (done + 1) f2' l2 (fun y hy => all y (by simp [hy])) (by omega) (by omega) (by omega)
    have count : done + 1 + more.length = done + (x :: more).length := by simp; omega
    rw [count] at from_ to_
    refine ⟨sum, q, Ends.step (max N2 N) fun n hn => ?_, back.trans near, from_, to_⟩
    have a := e2 n (by omega); have b := e n (by omega)
    dsimp only at a b
    simp [sums, r1, a, b]

theorem somes_ends {env next : Names} {left item : Nat} {inside : Fit} {is : Tree} {k : Known} {m : Bool} {low high : Int} {z : Bool} (number : k.fit = .number m low high z)
    (put : env.put item { fit := inside } = some next) (l : env[left]? = some (some { fit := .any })) (good : Good functions taken next is k) :
    ∀ (ws : List Worth) (p : Places), Fine taken env p → p[left]? = some (some (.list ws)) → (∀ x ∈ ws, inside.holds x) →
      ∃ b q, Ends (fun n => somes functions n p left item is) (truth b, q) ∧ Near env [left] p q
  | [], p, f, hl, _ => ⟨false, p, Ends.step 0 fun n _ => by simp [somes, round_end item hl], Near.same ..⟩
  | x :: more, p, f, hl, all => by
    have any : ∀ w, Known.holds taken { fit := .any } w := fun w => ⟨by simp [Fit.holds], trivial⟩
    obtain ⟨p1, r1, f1, l1, n1⟩ := round_is f put l any hl (all x (by simp))
    obtain ⟨w, p2, ⟨N2, e2⟩, w2, k2⟩ := good p1 f1
    have w2 := w2.1; rw [number] at w2
    obtain ⟨c, rfl⟩ := bits_is w2
    have in_ := put_within put
    have back : Near env [left] p p2 := ⟨k2.1.trans n1.1, fun i y h1 h2 => by rw [k2.2 i y (by simp) (in_ _ _ h2), n1.2 i y h1 h2]⟩
    have l2 : p2[left]? = some (some (.list more)) := by rw [k2.2 left _ (by simp) (in_ _ _ l), l1]
    have f2 := f1.near k2
    have f2' : Fine taken env p2 := ⟨f2.long.trans (by rw [(put_is put).2]; simp), fun h => f2.has (in_ _ _ h)⟩
    by_cases zero : c = 0
    · obtain ⟨b, q, ⟨N, e⟩, near⟩ := somes_ends number put l good more p2 f2' l2 (fun y hy => all y (by simp [hy]))
      refine ⟨b, q, Ends.step (max N2 N) fun n hn => ?_, back.trans near⟩
      have a := e2 n (by omega); have b := e n (by omega)
      dsimp only at a b
      simp [somes, r1, a, b, zero]
    · refine ⟨true, p2, Ends.step N2 fun n hn => ?_, back⟩
      have a := e2 n (by omega)
      dsimp only at a
      simp [somes, r1, a, zero]

end Roleplay.File
