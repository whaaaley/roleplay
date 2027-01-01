import Mathlib.Tactic
import Engine.Machine
import Roleplay.Read

/-! What the code of a procedure decides, and that it is what the program means. -/

namespace Engine
open Roleplay.File
open Roleplay (World Caller Name Field Val Row Reply Env Found Proc)

/-! ## Names and places -/

theorem distinct_nodup {α : Type} [DecidableEq α] {l : List α} : distinct l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons x more ih => simp [distinct, ih]

variable {t : Table}

theorem column_is {f : Nat} (h : f < t.fields.length) : t.column f = t.fields[f].name := by
  simp [Table.column, List.getElem?_eq_getElem h]

theorem column_inj (apart : (t.fields.map (·.name)).Nodup) {f g : Nat} (hf : f < t.fields.length) (hg : g < t.fields.length)
    (same : t.column f = t.column g) : f = g := by
  rw [column_is hf, column_is hg] at same
  exact (apart.getElem_inj_iff (hi := by simpa) (hj := by simpa)).mp (by simpa using same)

theorem place (apart : (t.fields.map (·.name)).Nodup) {f : Nat} (h : f < t.fields.length) :
    t.fields.findIdx (·.name == t.column f) = f := by
  rw [List.findIdx_eq h]
  refine ⟨by simp [column_is h], fun j less => ?_⟩
  rw [beq_eq_false_iff_ne, ← column_is (by omega)]
  exact fun same => absurd (column_inj apart (by omega) h same) (by omega)

theorem getD_before {α : Type} {l m : List α} {i : Nat} {d : α} (h : i < l.length) : (l ++ m).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_behind {α : Type} {l m : List α} {i : Nat} {d : α} (h : l.length ≤ i) : (l ++ m).getD i d = m.getD (i - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem mem_of_lookup {l : List (Nat × Nat)} {f v : Nat} (h : l.lookup f = some v) : (f, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons s more ih =>
    obtain ⟨g, i⟩ := s
    rw [List.lookup_cons] at h
    by_cases same : f = g
    · subst same; simp at h; simp [h]
    · rw [beq_eq_false_iff_ne.mpr same] at h; exact .tail _ (ih h)

theorem rowName_inj {i j : Nat} (h : rowName i = rowName j) : i = j := by
  have := congrArg (fun s => s.toList.length) h
  simpa [rowName] using this

/-! ## Rights as bits -/

/-- The promise of the tools about the facts of one row: bit `i` says whether fact `i` of the table holds for who asks. -/
def Told (t : Table) (w : World) (c : Caller) (row : Row) (facts : UInt32) : Prop :=
  ∀ i (h : i < t.facts.length), facts.toNat.testBit i = (t.facts[i].who t).has w c row

theorem holds_is {w : World} {c : Caller} {row : Row} {facts : UInt32} (told : Told t w c row facts) (few : t.facts.length ≤ 32)
    {rights : Nat} (low : rights < 2 ^ t.facts.length) :
    holds facts (.ofNat rights) = (among t rights).any (·.has w c row) := by
  have small : rights < 2 ^ 32 := lt_of_lt_of_le low (Nat.pow_le_pow_right (by omega) few)
  rw [Bool.eq_iff_iff]
  simp only [holds, decide_eq_true_eq, among, List.any_map, List.any_filter, List.any_eq_true, Function.comp]
  have bits : UInt32.ofNat rights &&& facts ≠ 0 ↔ ∃ i, rights.testBit i = true ∧ facts.toNat.testBit i = true := by
    rw [Ne, ← UInt32.toNat_inj, UInt32.toNat_and, toNat_small small]
    constructor
    · intro some_
      obtain ⟨i, h⟩ := Nat.exists_testBit_of_ne_zero some_
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      exact ⟨i, h⟩
    · rintro ⟨i, one, two⟩ none
      have := Nat.testBit_and rights facts.toNat i
      rw [none, one, two] at this
      simp at this
  rw [bits]
  constructor
  · rintro ⟨i, one, two⟩
    have within : i < t.facts.length := by
      by_contra far
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le low (Nat.pow_le_pow_right (by omega) (by omega)))] at one
      simp at one
    exact ⟨(t.facts[i], i), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem within), by simp [one, ← told i within, two]⟩
  · rintro ⟨⟨fact, i⟩, member, both⟩
    have at_ := List.mem_zipIdx_iff_getElem?.mp member
    obtain ⟨within, is⟩ := List.getElem?_eq_some_iff.mp at_
    simp only [Bool.and_eq_true] at both
    exact ⟨i, both.1, by rw [told i within, is]; exact both.2⟩

/-! ## The code, taken apart -/

inductive Fin_ where
  | notFound
  | pick (all : List (Nat × Nat))

def pairWords (x : Nat × Nat) : List Nat := [x.1, x.2]
def setWords (t : Table) (s : Nat × Nat) : List Nat := [right t.edit s.1, s.1, s.2]

def Fin_.code : Fin_ → List Nat
  | .notFound => [0]
  | .pick all => 3 :: many pairWords all

def fin (rows : Rows) : Answer → Fin_
  | .notFound => .notFound
  | .pick row fields => .pick (fields.map fun f => (f, origin (rows.getD row []) f))

theorem answer_code {rows : Rows} {a : Answer} : a.code rows = (fin rows a).code := by
  cases a <;> simp [Answer.code, fin, Fin_.code, many, pairWords, List.flatMap_map]

inductive Out where
  | done (f : Fin_)
  | save (sets : List (Nat × Nat)) (f : Fin_)

def Out.code (t : Table) : Out → List Nat
  | .done f => f.code
  | .save sets f => 2 :: (many (setWords t) sets ++ f.code)

def out (rows : Rows) : Steps → Out
  | .guard _ => .done .notFound
  | .change row sets rest => out (rows ++ [sets ++ rows.getD row []]) rest
  | .save row a => .save (rows.getD row []) (fin rows a)
  | .ret a => .done (fin rows a)

theorem steps_code {p : Procedure} {s : Steps} : ∀ {rows : Rows}, s.fits t p true rows = true → s.code t rows = (out rows s).code t := by
  induction s with
  | guard rest => intro rows h; simp [Steps.fits] at h
  | change row sets rest ih =>
    intro rows h
    simp only [Steps.fits, Bool.and_eq_true] at h
    exact ih h.2
  | save row a => intro rows _; simp only [Steps.code, out, Out.code, answer_code]; rfl
  | ret a => intro rows _; exact answer_code

/-- As the engine's own proof sees it. -/
def numbers (l : List Nat) : List UInt32 := l.map .ofNat

def asSet (t : Table) (s : Nat × Nat) : Sets := (.ofNat (right t.edit s.1), .ofNat s.1, .ofNat s.2)

def Out.ends (t : Table) : Out → End
  | .done .notFound => .notFound
  | .done (.pick all) => .answer (numbers (many pairWords all))
  | .save sets f => .save (sets.map (asSet t)) (numbers f.code)

theorem ends_words {o : Out} : (o.ends t).words = numbers (o.code t) := by
  rcases o with (_ | all) | ⟨sets, f⟩
  · rfl
  · rfl
  · simp only [Out.ends, End.words, Out.code, numbers, many, List.map_cons, List.map_append, List.length_map, List.cons_append]
    congr 2
    induction sets with
    | nil => rfl
    | cons s more ih => simpa [setWords, asSet, Sets.words] using ih

/-! ## What the lines mean, from the row that was read on -/

section Run
variable (p : Procedure) (w : World) (c : Caller) (input : Name → Val) (n : Nat) (row : Row)

/-- A field with the value it gets from an input. -/
def put (t : Table) (s : Nat × Nat) : Field × Val := (t.column s.1, input (p.input s.2))

/-- A field with its value: 0 is what was read, and from 1 on it is an input. -/
def value (t : Table) (x : Nat × Nat) : Field × Val :=
  (t.column x.1, if x.2 = 0 then row (t.column x.1) else input (p.input (x.2 - 1)))

def Fin_.reply (t : Table) : Fin_ → Reply
  | .notFound => .notFound
  | .pick all => .fields (all.map (value p input row t))

/-- The row with what was set in it so far. -/
def foundWith (t : Table) (sets : List (Nat × Nat)) : Found :=
  { id := n, asked := fun g => if g ∈ p.pick.map t.column then some (row g) else none, sets := sets.map (put p input t) }

structure Ready (t : Table) (rows : Rows) (env : Env) : Prop where
  same : env.input = input
  each : ∀ i, i < rows.length → env.rows (rowName i) = some (some (foundWith p input n row t (rows.getD i [])))
  inside : ∀ i, ∀ s ∈ rows.getD i [], s.1 < t.fields.length

theorem lookup_put (apart : (t.fields.map (·.name)).Nodup) {f : Nat} (hf : f < t.fields.length) {sets : List (Nat × Nat)}
    (inside : ∀ s ∈ sets, s.1 < t.fields.length) :
    (sets.map (put p input t)).lookup (t.column f) = (sets.lookup f).map fun i => input (p.input i) := by
  induction sets with
  | nil => rfl
  | cons s more ih =>
    have rest := ih fun s h => inside s (.tail _ h)
    obtain ⟨g, i⟩ := s
    have here : g < t.fields.length := inside (g, i) (.head _)
    simp only [List.map_cons, put, List.lookup_cons]
    by_cases same : f = g
    · subst same; simp
    · have other : t.column f ≠ t.column g := fun h => same (column_inj apart hf here h)
      rw [beq_eq_false_iff_ne.mpr other, beq_eq_false_iff_ne.mpr same]
      exact rest

theorem get_is (apart : (t.fields.map (·.name)).Nodup) {f : Nat} (hf : f < t.fields.length) {sets : List (Nat × Nat)}
    (inside : ∀ s ∈ sets, s.1 < t.fields.length) (there : p.pick.contains f = true ∨ (sets.lookup f).isSome = true) :
    (foundWith p input n row t sets).get (t.column f) = some (value p input row t (f, origin sets f)).2 := by
  unfold Found.get foundWith value origin
  simp only [lookup_put p input apart hf inside]
  cases h : sets.lookup f with
  | some i => simp
  | none =>
    have picked : f ∈ p.pick := by simpa [h] using there
    have : t.column f ∈ p.pick.map t.column := List.mem_map_of_mem picked
    simp [this]

theorem getAll_is {r : Found} {fields : List Nat} {what : Nat → Val} (each : ∀ f ∈ fields, r.get (t.column f) = some (what f)) :
    Roleplay.getAll r (fields.map t.column) = some (fields.map fun f => (t.column f, what f)) := by
  induction fields with
  | nil => rfl
  | cons f more ih =>
    simp only [List.map_cons, Roleplay.getAll, each f (.head _), ih fun g h => each g (.tail _ h)]
    rfl

theorem answer_is (apart : (t.fields.map (·.name)).Nodup) (picked : ∀ f ∈ p.pick, f < t.fields.length) {rows : Rows} {env : Env}
    (ready : Ready p input n row t rows env) {a : Answer} (fits : a.fits p.pick true rows = true) :
    (a.means t).eval env = some ((fin rows a).reply p input row t) := by
  cases a with
  | notFound => rfl
  | pick i fields =>
    simp only [Answer.fits, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at fits
    obtain ⟨⟨⟨less, _⟩, _⟩, each⟩ := fits
    have inside := ready.inside i
    simp only [Answer.means, Roleplay.Answer.eval, ready.each i less]
    rw [getAll_is (what := fun f => (value p input row t (f, origin (rows.getD i []) f)).2)]
    · simp [fin, Fin_.reply, value]
    · intro f member
      have there := each f member
      have hf : f < t.fields.length := by
        rcases there with h | h
        · exact picked f (by simpa using h)
        · obtain ⟨v, is⟩ := Option.isSome_iff_exists.mp h
          exact inside (f, v) (mem_of_lookup is)
      exact get_is p input n row apart hf inside there

theorem sets_are {env : Env} (is : env.input = input) {sets : List (Nat × Nat)} :
    Roleplay.evalSets c env (sets.map fun s => (t.column s.1, .param (p.input s.2))) = some (sets.map (put p input t)) := by
  induction sets with
  | nil => rfl
  | cons s more ih => simp only [List.map_cons, Roleplay.evalSets, ih, Roleplay.Expr.eval, is]; rfl

/-- What these lines give, and what they would write. -/
def Out.gives (t : Table) : Out → Reply × Option Roleplay.Write
  | .done f => (f.reply p input row t, none)
  | .save sets f => (f.reply p input row t, some { id := n, sets := sets.map (put p input t) })

theorem run_is (apart : (t.fields.map (·.name)).Nodup) (picked : ∀ f ∈ p.pick, f < t.fields.length) {s : Steps} :
    ∀ {rows : Rows} {env : Env}, Ready p input n row t rows env → s.fits t p true rows = true →
      (s.means t p rows.length).run t.means w c env = some ((out rows s).gives p input n row t) := by
  induction s with
  | guard rest => intro rows env _ h; simp [Steps.fits] at h
  | ret a =>
    intro rows env ready fits
    simp only [Steps.fits] at fits
    simp [Steps.means, Proc.run, out, Out.gives, answer_is p input n row apart picked ready fits]
  | save i a =>
    intro rows env ready fits
    simp only [Steps.fits, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at fits
    obtain ⟨⟨⟨less, _⟩, _⟩, fits⟩ := fits
    simp [Steps.means, Proc.run, out, Out.gives, ready.each i less, answer_is p input n row apart picked ready fits, foundWith]
  | change i sets rest ih =>
    intro rows env ready fits
    simp only [Steps.fits, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at fits
    obtain ⟨⟨⟨⟨less, _⟩, _⟩, each⟩, fits⟩ := fits
    simp only [Steps.means, Proc.run, ready.each i less, sets_are p c input ready.same]
    have next : Ready p input n row t (rows ++ [sets ++ rows.getD i []])
        (env.set (rowName rows.length) (some { foundWith p input n row t (rows.getD i []) with sets := sets.map (put p input t) ++ (foundWith p input n row t (rows.getD i [])).sets })) := by
      refine ⟨ready.same, fun j h => ?_, fun j s member => ?_⟩
      · by_cases last : j = rows.length
        · subst last
          simp [Env.set, foundWith]
        · have before : j < rows.length := by simp at h; omega
          have other : rowName j ≠ rowName rows.length := fun h => last (rowName_inj h)
          simp only [Env.set, other, ite_false, ready.each j before]
          rw [getD_before before]
      · by_cases last : j < rows.length
        · rw [getD_before last] at member; exact ready.inside j s member
        · rw [getD_behind (by omega)] at member
          cases d : j - rows.length with
          | zero =>
            simp only [d, List.getD_cons_zero, List.mem_append] at member
            rcases member with h | h
            · have := (each s h).2
              by_contra far
              rw [List.getElem?_eq_none (by omega)] at this
              simp at this
            · exact ready.inside i s h
          | succ k => simp [d] at member
    have := ih next fits
    simpa [out] using this

/-! ## The whole of a procedure -/

/-- What a checked table and a checked procedure have, as far as the proof needs it. -/
structure Sound (t : Table) (p : Procedure) : Prop where
  apart : (t.fields.map (·.name)).Nodup
  few : t.facts.length ≤ 32
  reads : ∀ f, right t.read f < 2 ^ t.facts.length
  edits : ∀ f, right t.edit f < 2 ^ t.facts.length
  some_ : p.pick ≠ []
  picked : ∀ f ∈ p.pick, f < t.fields.length
  steps : p.steps.fits t p false [[]] = true

/-- What the procedure does once its row is there. -/
def whole (s : Steps) : Out :=
  match s with
  | .guard rest => out [[]] rest
  | s => out [[]] s

variable {p} (ok : Sound t p)
include ok

theorem mayRead_is {f : Nat} (hf : f < t.fields.length) :
    t.means.mayRead w c row (t.column f) = (among t (right t.read f)).any (·.has w c row) := by
  simp only [Roleplay.Table.mayRead, Table.means, place ok.apart hf]

theorem mayEdit_is {f : Nat} (hf : f < t.fields.length) :
    t.means.mayEdit w c row (t.column f) = (among t (right t.edit f)).any (·.has w c row) := by
  simp only [Roleplay.Table.mayEdit, Table.means, place ok.apart hf]

/-- Whether who asks may read each field behind `pick`. -/
def readable (t : Table) (p : Procedure) (w : World) (c : Caller) (row : Row) : Prop :=
  ∀ f ∈ p.pick, t.means.mayRead w c row (t.column f) = true

theorem look_is (stored : w.rows n = some row) (may : readable t p w c row) :
    t.means.look w c n (p.pick.map t.column) = some (foundWith p input n row t []) := by
  have sees : ∀ f ∈ p.pick, t.means.sees w c n (t.column f) = some (row (t.column f)) := by
    intro f h; simp [Roleplay.Table.sees, stored, may f h]
  have knows : t.means.knows w c n = true := by
    obtain ⟨f, h⟩ := List.exists_mem_of_ne_nil _ ok.some_
    unfold Roleplay.Table.knows
    rw [List.any_eq_true]
    exact ⟨t.column f, by simpa [Table.means, column_is (ok.picked f h)] using ⟨_, List.getElem_mem _, rfl⟩, by simp [sees f h]⟩
  have all : (p.pick.map t.column).all (fun g => (t.means.sees w c n g).isSome) = true := by
    rw [List.all_eq_true]; intro g h; obtain ⟨f, m, rfl⟩ := List.mem_map.mp h; simp [sees f m]
  simp only [Roleplay.Table.look, knows, all, Bool.and_self, ite_true, foundWith, List.map_nil, Option.some.injEq, Found.mk.injEq, true_and, and_true]
  funext g
  by_cases h : g ∈ p.pick.map t.column
  · obtain ⟨f, m, rfl⟩ := List.mem_map.mp h; simp [h, sees f m]
  · simp [h]

theorem look_none (gone : ∀ row, w.rows n = some row → ¬ readable t p w c row) : t.means.look w c n (p.pick.map t.column) = none := by
  unfold Roleplay.Table.look
  refine ite_eq_right ?_
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, not_and]
  intro _ all
  cases stored : w.rows n with
  | none =>
    obtain ⟨f, h⟩ := List.exists_mem_of_ne_nil _ ok.some_
    have := all f h; simp [Roleplay.Table.sees, stored] at this
  | some row =>
    refine gone row stored fun f h => ?_
    have := all f h
    by_contra no_
    simp [Roleplay.Table.sees, stored, no_] at this

/-- A row that isn't there, or that they may not read, is one that isn't found. -/
theorem serves_none (which : input (p.input p.id) = .ref n) (gone : ∀ row, w.rows n = some row → ¬ readable t p w c row) :
    (p.means t).serve t.means w c input = some (.notFound, w) := by
  have look := look_none w c n ok gone
  have fits := ok.steps
  unfold Proc.serve Procedure.means
  simp only [Proc.run, Roleplay.Expr.eval, which]
  cases s : p.steps with
  | guard rest => simp [look, Steps.means, Proc.run, Env.set, Roleplay.Answer.eval]
  | change _ _ _ => simp [s, Steps.fits] at fits
  | save _ _ => simp [s, Steps.fits] at fits
  | ret a => cases a <;> simp [s, Steps.fits, Answer.fits] at fits ⊢; simp [Steps.means, Proc.run, Answer.means, Roleplay.Answer.eval]

theorem whole_run (stored : w.rows n = some row) (may : readable t p w c row) (which : input (p.input p.id) = .ref n) :
    (p.means t).run t.means w c { input, rows := fun _ => none } = some ((whole p.steps).gives p input n row t) := by
  have look := look_is w c input n row ok stored may
  have fits := ok.steps
  have ready : Ready p input n row t [[]] (Env.set { input, rows := fun _ => none } (rowName 0) (some (foundWith p input n row t []))) := by
    refine ⟨rfl, fun i h => ?_, fun i s h => ?_⟩
    · obtain rfl : i = 0 := by simpa using h
      simp [Env.set]
    · cases i <;> simp at h
  unfold Procedure.means
  simp only [Proc.run, Roleplay.Expr.eval, which]
  cases s : p.steps with
  | guard rest =>
    simp only [s, Steps.fits, Bool.not_false, Bool.true_and] at fits
    have := run_is p w c input n row ok.apart ok.picked ready fits
    simpa [look, Steps.means, Proc.run, Env.set, whole] using this
  | change _ _ _ => simp [s, Steps.fits] at fits
  | save _ _ => simp [s, Steps.fits] at fits
  | ret a =>
    cases a <;> simp [s, Steps.fits, Answer.fits] at fits
    simp [Steps.means, Proc.run, Answer.means, Roleplay.Answer.eval, whole, out, Out.gives, fin, Fin_.reply]

/-- The rights don't rest on a field that is set, and each such field is one of the table's. -/
def Free (t : Table) (sets : List (Nat × Nat)) : Prop := ∀ s ∈ sets, s.1 < t.fields.length ∧ s.1 ∉ t.facts.map Fact.field

omit ok in
theorem out_free {s : Steps} : ∀ {rows : Rows}, (∀ sets ∈ rows, Free t sets) → s.fits t p true rows = true →
    ∀ sets f, out rows s = .save sets f → Free t sets := by
  have at_ {rows : Rows} (free : ∀ sets ∈ rows, Free t sets) (i : Nat) : Free t (rows.getD i []) := by
    by_cases h : i < rows.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact free _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; intro s h; simp at h
  induction s with
  | guard rest => intro rows _ h; simp [Steps.fits] at h
  | ret a => intro rows _ _ sets f h; simp [out] at h
  | save i a => intro rows free _ sets f h; simp only [out, Out.save.injEq] at h; rw [← h.1]; exact at_ free i
  | change i sets rest ih =>
    intro rows free fits
    simp only [Steps.fits, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at fits
    obtain ⟨⟨_, each⟩, fits⟩ := fits
    refine ih (fun more h => ?_) fits
    rcases List.mem_append.mp h with h | h
    · exact free more h
    · rw [List.mem_singleton.mp h]
      intro s member
      rcases List.mem_append.mp member with h | h
      · obtain ⟨⟨_, apart⟩, typed⟩ := each s h
        refine ⟨?_, by simpa using apart⟩
        by_contra far
        rw [List.getElem?_eq_none (by omega)] at typed
        simp at typed
      · exact at_ free i s h

theorem whole_free {sets : List (Nat × Nat)} {f : Fin_} (is : whole p.steps = .save sets f) : Free t sets := by
  have fits := ok.steps
  cases s : p.steps with
  | guard rest =>
    simp only [s, Steps.fits, Bool.not_false, Bool.true_and] at fits
    rw [s] at is
    exact out_free (rows := [[]]) (by simp [Free]) fits sets f is
  | change _ _ _ => simp [s, Steps.fits] at fits
  | save _ _ => simp [s, Steps.fits] at fits
  | ret a => rw [s] at is; simp [whole, out] at is

/-- Fields that no right rests on can change, and everybody has the rights they had. The fields of the rights are inside the table. -/
theorem has_after (inside : ∀ fact ∈ t.facts, fact.field < t.fields.length) {sets : List (Nat × Nat)} (free : Free t sets) {fact : Fact} (member : fact ∈ t.facts) :
    (fact.who t).has w c (row.with (sets.map (put p input t))) = (fact.who t).has w c row := by
  have same : (row.with (sets.map (put p input t))) (t.column fact.field) = row (t.column fact.field) := by
    unfold Row.with
    rw [lookup_put p input ok.apart (inside fact member) fun s h => (free s h).1]
    cases h : sets.lookup fact.field with
    | none => rfl
    | some v => exact absurd (List.mem_map_of_mem member) (free _ (mem_of_lookup h)).2
  cases fact <;> simp only [Fact.who, Roleplay.Who.has, Fact.field] at same ⊢ <;> rw [same]

theorem allows_is (inside : ∀ fact ∈ t.facts, fact.field < t.fields.length) (stored : w.rows n = some row) {sets : List (Nat × Nat)} (free : Free t sets) :
    t.means.allows w c { id := n, sets := sets.map (put p input t) } = sets.all fun s => t.means.mayEdit w c row (t.column s.1) := by
  have after : ∀ s ∈ sets, t.means.mayEdit w c (row.with (sets.map (put p input t))) (t.column s.1) = t.means.mayEdit w c row (t.column s.1) := by
    intro s h
    rw [mayEdit_is w c _ ok (free s h).1, mayEdit_is w c _ ok (free s h).1, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun who => and_congr_right fun member => ?_
    simp only [among, List.mem_map, List.mem_filter] at member
    obtain ⟨⟨fact, i⟩, ⟨there, _⟩, rfl⟩ := member
    rw [has_after w c input row ok inside free (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp there))]
  simp only [Roleplay.Table.allows, stored, List.all_map, Function.comp_def]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun s h => ?_
  simp [put, after s h]

end Run

end Engine
