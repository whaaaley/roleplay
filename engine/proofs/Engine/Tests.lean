import Roleplay.Tests
import Engine.Theorems

/-! Proves a test about every case. Whoever asks, each fact of the table is true for them or it isn't. So there are only so many ways through a procedure, and each is worked out here with names in place of values. The theorem at the end says that a test which comes out right on all of these ways holds in every case. -/

namespace Engine
open Roleplay.File
open Roleplay (World Caller Name Field Val Row Reply)

/-! ## One way through -/

/-- For each fact of the table whether it is true. -/
abbrev Way := List Bool

def ways : Nat → List Way
  | 0 => [[]]
  | n + 1 => (ways n).flatMap fun way => [true :: way, false :: way]

def Way.may (way : Way) (rights : Nat) : Bool := (List.range way.length).any fun i => rights.testBit i && way.getD i false

/-- What is known on this way about a field and who asks: that it holds them, that it doesn't, or nothing. -/
def Way.isAsker (way : Way) (t : Table) (name : Field) : Option Bool :=
  (t.facts.zip way).findSome? fun (fact, is) => match fact with
    | .holds field => if t.column field == name then some is else none
    | _ => none

/-- Two names for one value become the same. -/
def plain (way : Way) (t : Table) : Value → Value
  | .field name => if way.isAsker t name == some true then .asker else .field name
  | v => v

/-- Whether two values are equal, as far as this way says. -/
def equal (way : Way) (t : Table) (a b : Value) : Option Bool :=
  if plain way t a == plain way t b then some true else
    match plain way t a, plain way t b with
    | .asker, .field name | .field name, .asker => if way.isAsker t name == some false then some false else none
    | .field _, _ | _, .field _ | .given _, _ | _, .given _ => none
    | _, _ => some false

def truth (way : Way) (t : Table) : Holds → Option Bool
  | .equal a b => equal way t a b
  | .not a => (truth way t a).map (!·)
  | .both a b => match truth way t a, truth way t b with
    | some false, _ | _, some false => some false
    | some true, some true => some true
    | _, _ => none
  | .either a b => match truth way t a, truth way t b with
    | some true, _ | _, some true => some true
    | some false, some false => some false
    | _, _ => none

/-! ## What comes out on it -/

inductive Came where
  | notFound
  | refused
  | fields (all : List (Field × Value))

/-- Where a field comes from: 0 is the row, and from 1 on it is an input. -/
def comes (t : Table) (inputs : List Value) (x : Nat × Nat) : Field × Value :=
  (t.column x.1, if x.2 = 0 then .field (t.column x.1) else inputs.getD (x.2 - 1) .nothing)

def Fin_.came (t : Table) (inputs : List Value) : Fin_ → Came
  | .notFound => .notFound
  | .pick all => .fields (all.map (comes t inputs))

def came (way : Way) (t : Table) (p : Procedure) (inputs : List Value) : Came × List (Field × Value) :=
  if !p.pick.all (fun f => way.may (right t.read f)) then (.notFound, []) else
    match whole p.steps with
    | .done f => (f.came t inputs, [])
    | .save sets f =>
      if sets.all (fun s => way.may (right t.edit s.1)) then (f.came t inputs, sets.map fun s => comes t inputs (s.1, s.2 + 1)) else (.refused, [])

def expected (way : Way) (t : Table) (c : Came × List (Field × Value)) : Expect → Bool
  | .gives fields => match c.1 with
    | .fields all => all.length == fields.length && fields.all fun f => match all.lookup f.1 with
      | some v => plain way t v == plain way t f.2
      | none => false
    | _ => false
  | .notFound => match c.1 with | .notFound => true | _ => false
  | .refused => match c.1 with | .refused => true | _ => false
  | .worked => match c.1 with | .fields _ => true | _ => false
  | .notWorked => match c.1 with | .fields _ => false | _ => true
  | .stored sets => t.fields.all fun f =>
      plain way t ((c.2.lookup f.name).getD (.field f.name)) == plain way t ((sets.lookup f.name).getD (.field f.name))

/-- With more facts there would be too many ways. -/
def most : Nat := 12

def proven (test : Test) (p : Procedure) (t : Table) : Bool :=
  test.inputs.length == p.takes.length && p.takes.all (·.name != "") && test.inputs[p.id]? == some (.field "id") && t.facts.length ≤ most &&
  (ways t.facts.length).all fun way => test.expects.all fun e =>
    e.1.any (truth way t · == some false) || expected way t (came way t p test.inputs) e.2

/-- What can be said about a test of this file. -/
inductive Said where
  | proven
  /-- this `expect` comes out otherwise on some way, or nothing is known about it there. The first is 1. -/
  | unsure (expect : Nat)
  | manyFacts
  | wrong

def Test.said (f : Roleplay.File.File) (test : Test) : Said :=
  match f.procedures[test.asks]? with
  | none => .wrong
  | some p => match f.tables[p.table]? with
    | none => .wrong
    | some t =>
      if !test.fits p t then .wrong else
      if proven test p t then .proven else
      if most < t.facts.length then .manyFacts else
        .unsure ((test.expects.findIdx fun e => !proven { test with expects := [e] } p t) + 1)

/-! ## It is right -/

theorem way_there (way : Way) : way ∈ ways way.length := by
  induction way with
  | nil => simp [ways]
  | cons is more ih => cases is <;> simp [ways, ih]

section
variable (t : Table) (c : Case)

def caller : Caller := { id := some c.asker, is := c.checks }

/-- The way that this case goes. -/
def goes : Way := t.facts.map fun fact => (fact.who t).has c.world (caller c) c.row

theorem may_is {rights : Nat} : (goes t c).may rights = (among t rights).any (·.has c.world (caller c) c.row) := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  unfold Way.may among
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.mem_map, List.mem_filter, goes, List.length_map]
  constructor
  · rintro ⟨i, less, bit, is⟩
    refine ⟨_, ⟨(t.facts[i], i), ⟨List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem less]), bit⟩, rfl⟩, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem less] using is
  · rintro ⟨_, ⟨⟨fact, i⟩, ⟨there, bit⟩, rfl⟩, is⟩
    have at_ := List.mem_zipIdx_iff_getElem?.mp there
    obtain ⟨less, same⟩ := List.getElem?_eq_some_iff.mp at_
    refine ⟨i, less, bit, ?_⟩
    simp only at same is
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem less, same, is]

theorem isAsker_is {name : Field} {is : Bool} (h : (goes t c).isAsker t name = some is) : (c.row name = .ref c.asker) ↔ is = true := by
  unfold Way.isAsker at h
  obtain ⟨⟨fact, b⟩, member, found⟩ := List.exists_of_findSome?_eq_some h
  have same : b = (fact.who t).has c.world (caller c) c.row := by
    unfold goes at member
    rw [List.zip_map_right, List.mem_map] at member
    obtain ⟨⟨x, y⟩, pair, eq⟩ := member
    have := List.of_mem_zip pair
    obtain rfl : x = y := by
      rw [List.zip_eq_zipWith] at pair
      simp only [List.mem_iff_getElem?, List.getElem?_zipWith] at pair
      obtain ⟨i, at_⟩ := pair
      cases g : t.facts[i]? with
      | none => simp [g] at at_
      | some z => simp only [g, Option.some.injEq, Prod.mk.injEq] at at_; exact at_.1.symm.trans at_.2
    simp only [Prod.map, id, Prod.mk.injEq] at eq
    rw [← eq.2, eq.1]
  cases fact with
  | holds field =>
    simp only at found
    split at found
    · rename_i column
      obtain rfl : t.column field = name := by simpa using column
      cases found
      rw [same]
      simp only [Fact.who, Roleplay.Who.has, caller]
      cases c.row (t.column field) <;> simp
    · cases found
  | through _ _ => simp at found
  | role _ _ => simp at found

theorem plain_is (v : Value) : (plain (goes t c) t v).in_ c = v.in_ c := by
  cases v with
  | field name =>
    change (if (goes t c).isAsker t name == some true then Value.asker else .field name).in_ c = _
    split
    · rename_i h
      exact ((isAsker_is t c (by simpa using h)).mpr rfl).symm
    · rfl
  | _ => rfl

theorem same_is {a b : Value} (h : plain (goes t c) t a = plain (goes t c) t b) : a.in_ c = b.in_ c := by
  rw [← plain_is t c a, h, plain_is]

theorem equal_is {a b : Value} {is : Bool} (h : equal (goes t c) t a b = some is) : a.in_ c = b.in_ c ↔ is = true := by
  unfold equal at h
  split at h
  · rename_i e; cases h; simpa using same_is t c (by simpa using e)
  · rename_i other
    rw [← plain_is t c a, ← plain_is t c b]
    revert h other
    cases plain (goes t c) t a <;> cases plain (goes t c) t b <;> simp only [Value.in_] <;> intro other h <;>
      first
      | (simp at h; done)
      | (split at h
         · rename_i e
           have := isAsker_is t c (by simpa using e)
           cases h
           first | exact this | exact eq_comm.trans this
         · cases h)
      | (cases h; simp at other ⊢; done)
      | (cases h; simp at other ⊢; exact other)

theorem truth_is {q : Holds} : ∀ {is : Bool}, truth (goes t c) t q = some is → (q.in_ c ↔ is = true) := by
  induction q with
  | equal a b => exact equal_is t c
  | not a ih =>
    intro is h
    simp only [truth, Option.map_eq_some_iff] at h
    obtain ⟨b, h, rfl⟩ := h
    simp only [Holds.in_, ih h]; cases b <;> simp
  | both a b iha ihb =>
    intro is h
    simp only [truth] at h
    cases x : truth (goes t c) t a with
    | none => cases y : truth (goes t c) t b with
      | none => simp [x, y] at h
      | some v => cases v <;> simp [x, y] at h; subst h; simp [Holds.in_, ihb y]
    | some u => cases y : truth (goes t c) t b with
      | none => cases u <;> simp [x, y] at h; subst h; simp [Holds.in_, iha x]
      | some v => cases u <;> cases v <;> simp [x, y] at h <;> subst h <;> simp [Holds.in_, iha x, ihb y]
  | either a b iha ihb =>
    intro is h
    simp only [truth] at h
    cases x : truth (goes t c) t a with
    | none => cases y : truth (goes t c) t b with
      | none => simp [x, y] at h
      | some v => cases v <;> simp [x, y] at h; subst h; simp [Holds.in_, ihb y]
    | some u => cases y : truth (goes t c) t b with
      | none => cases u <;> simp [x, y] at h; subst h; simp [Holds.in_, iha x]
      | some v => cases u <;> cases v <;> simp [x, y] at h <;> subst h <;> simp [Holds.in_, iha x, ihb y]

/-! What the symbols of `came` stand for. -/

variable {t c} {p : Procedure} {test : Test}

/-- What each input gets is what the test says behind its place. -/
theorem gets_is (apart : (p.takes.map (·.name)).Nodup) (named : ∀ x ∈ p.takes, x.name ≠ "") (long : test.inputs.length = p.takes.length) (i : Nat) :
    p.gets test.inputs c (p.input i) = (test.inputs.getD i .nothing).in_ c := by
  unfold Procedure.gets
  by_cases less : i < p.takes.length
  · rw [show p.takes.findIdx (·.name == p.input i) = i from ?_]
    rw [List.findIdx_eq less]
    refine ⟨by simp [Procedure.input, List.getElem?_eq_getElem less], fun j lt => ?_⟩
    rw [beq_eq_false_iff_ne]
    intro same
    have := (apart.getElem_inj_iff (hi := by simpa using (by omega : j < p.takes.length)) (hj := by simpa using less)).mp
      (by simpa [Procedure.input, List.getElem?_eq_getElem less] using same)
    omega
  · have none_ : p.takes.findIdx (·.name == p.input i) = p.takes.length := by
      rw [List.findIdx_eq_length]
      intro x member
      rw [beq_eq_false_iff_ne]
      simpa [Procedure.input, List.getElem?_eq_none (Nat.le_of_not_lt less)] using named x member
    rw [none_, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- A name with its value in this case. -/
def real (c : Case) (x : Field × Value) : Field × Val := (x.1, x.2.in_ c)

theorem lookup_real {all : List (Field × Value)} {name : Field} : (all.map (real c)).lookup name = (all.lookup name).map (·.in_ c) := by
  induction all with
  | nil => rfl
  | cons x more ih =>
    obtain ⟨field, v⟩ := x
    simp only [List.map_cons, real, List.lookup_cons]
    cases name == field
    · exact ih
    · rfl

theorem with_nothing (row : Row) : row.with [] = row := rfl

def Came.is (c : Case) : Came → Reply
  | .notFound => .notFound
  | .refused => .refused "You may not do this."
  | .fields all => .fields (all.map (real c))

/-- What came out is right when each `expect` that was looked at says so about it. -/
theorem expected_is {out : Came × List (Field × Value)} {after : World} {e : Expect} (h : expected (goes t c) t out e = true)
    (stored : after.rows c.id = some (c.row.with (out.2.map (real c)))) : e.in_ c t (out.1.is c) after := by
  cases e with
  | gives fields =>
    simp only [expected] at h
    split at h
    · rename_i all is
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      refine ⟨all.map (real c), by rw [is]; rfl, by simpa using h.1, fun f member => ?_⟩
      have := h.2 f member
      rw [lookup_real]
      split at this
      · rename_i v found
        rw [found]; simpa using same_is t c (by simpa using this)
      · cases this
    · cases h
  | notFound => simp only [expected] at h; split at h <;> simp_all [Expect.in_, Came.is]
  | refused => simp only [expected] at h; split at h <;> simp_all [Expect.in_, Came.is]
  | worked => simp only [expected] at h; split at h <;> simp_all [Expect.in_, Came.is]
  | notWorked =>
    simp only [expected] at h
    rcases out with ⟨_ | _ | _, _⟩ <;> simp_all [Expect.in_, Came.is]
  | stored sets =>
    simp only [expected, List.all_eq_true] at h
    refine ⟨_, stored, fun f member => ?_⟩
    have := same_is t c (by simpa using h f member)
    have left : c.row.with (out.2.map (real c)) f.name = ((out.2.lookup f.name).getD (.field f.name)).in_ c := by
      unfold Row.with; rw [lookup_real]; cases out.2.lookup f.name <;> rfl
    rw [left, this]; cases sets.lookup f.name <;> rfl

/-- A test that is called proven holds in every case: whatever is stored, whoever is signed in, and whatever `given` stands for. -/
theorem proven_holds (ok : Sound t p) (inside : ∀ fact ∈ t.facts, fact.field < t.fields.length) (apart : (p.takes.map (·.name)).Nodup)
    (h : proven test p t = true) : test.holds p t := by
  simp only [proven, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨long, named⟩, which⟩, _⟩, all⟩ := h
  intro c ⟨there, its⟩
  have gets := gets_is (c := c) apart named long
  have here : p.gets test.inputs c (p.input p.id) = .ref c.id := by
    rw [gets, List.getD_eq_getElem?_getD, which]; exact its
  have way := all (goes t c) (by simpa [goes] using way_there (goes t c))
  -- Each line with `expect` was looked at, or one of its conditions is false here.
  suffices came_ : ∃ after, p.serves t c.world (caller c) (p.gets test.inputs c) = some (.gives ((came (goes t c) t p test.inputs).1.is c) after) ∧
      after.rows c.id = some (c.row.with ((came (goes t c) t p test.inputs).2.map (real c))) by
    obtain ⟨after, serves, stored⟩ := came_
    refine ⟨_, after, serves, fun e member holds => expected_is ?_ stored⟩
    have := way e member
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at this
    rcases this with ⟨q, inside, no⟩ | this
    · simpa using (truth_is t c no).mp (holds q inside)
    · exact this
  have comes_is (x : Nat × Nat) : value p (p.gets test.inputs c) c.row t x = real c (comes t test.inputs x) := by
    unfold value comes real
    by_cases h : x.2 = 0
    · simp [h, Value.in_]
    · simp [h, gets]
  have put_is (s : Nat × Nat) : put p (p.gets test.inputs c) t s = real c (comes t test.inputs (s.1, s.2 + 1)) := by
    simp [put, comes, real, gets]
  have reply_is (f : Fin_) : f.reply p (p.gets test.inputs c) c.row t = (f.came t test.inputs).is c := by
    cases f <;> simp [Fin_.reply, Fin_.came, Came.is, comes_is, Function.comp_def]
  have may : (p.pick.all fun f => (goes t c).may (right t.read f)) = true ↔ readable t p c.world (caller c) c.row := by
    simp only [List.all_eq_true, readable]
    exact forall₂_congr fun f member => by rw [mayRead_is _ _ _ ok (ok.picked f member), may_is]
  have signed : (caller c).id ≠ none := by simp [caller]
  have serves {r : Reply} {w : World} (h : (p.means t).serve t.means c.world (caller c) (p.gets test.inputs c) = some (r, w)) :
      p.serves t c.world (caller c) (p.gets test.inputs c) = some (.gives r w) := by
    simp [Procedure.serves, signed, h]
  by_cases reads : readable t p c.world (caller c) c.row
  · have run := whole_run c.world (caller c) (p.gets test.inputs c) c.id c.row ok there reads here
    simp only [came, may.mpr reads, Bool.not_true, Bool.false_eq_true, ite_false]
    cases o : whole p.steps with
    | done f =>
      refine ⟨c.world, serves ?_, by simpa [with_nothing] using there⟩
      simp [Roleplay.Proc.serve, run, o, Out.gives, reply_is]
    | save sets f =>
      have free := whole_free ok o
      have allows := allows_is c.world (caller c) (p.gets test.inputs c) c.id c.row ok inside there free
      have edit : (sets.all fun s => (goes t c).may (right t.edit s.1)) = sets.all fun s => t.means.mayEdit c.world (caller c) c.row (t.column s.1) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        exact forall₂_congr fun s member => by rw [mayEdit_is _ _ _ ok (free s member).1, may_is]
      simp only [edit]
      split
      · rename_i can
        refine ⟨c.world.apply { id := c.id, sets := sets.map (put p (p.gets test.inputs c) t) }, serves ?_, ?_⟩
        · simp [Roleplay.Proc.serve, run, o, Out.gives, allows, can, reply_is]
        · have same : sets.map (put p (p.gets test.inputs c) t) = (sets.map fun s => comes t test.inputs (s.1, s.2 + 1)).map (real c) := by
            simp [put_is, Function.comp_def]
          rw [← same]; simp [World.apply, there]
      · rename_i can
        refine ⟨c.world, serves ?_, by simpa [with_nothing] using there⟩
        simp [Roleplay.Proc.serve, run, o, Out.gives, allows, can, Came.is]
  · have no : (p.pick.all fun f => (goes t c).may (right t.read f)) = false := by
      rw [Bool.eq_false_iff]; exact fun h => reads (may.mp h)
    refine ⟨c.world, serves ?_, ?_⟩
    · simp only [came, no]
      exact serves_none c.world (caller c) _ c.id ok here fun row is => by rw [there] at is; cases is; exact reads
    · simpa [came, no, with_nothing] using there

end

/-- The same for what stands in the two files: when a test is called proven, the program in the one file does what the test in the other says, in every case. -/
theorem said_proven_holds {words : List Nat} {f : Roleplay.File.File} (is : read words = some f) {test : Test} (h : Test.said f test = .proven) :
    f.words = words ∧ ∃ p t, f.procedures[test.asks]? = some p ∧ f.tables[p.table]? = some t ∧ test.holds p t := by
  obtain ⟨same, ok⟩ := read_is is
  refine ⟨same, ?_⟩
  unfold Test.said at h
  split at h
  · cases h
  · rename_i p asked
    split at h
    · cases h
    · rename_i t reads
      split at h
      · cases h
      · split at h
        · rename_i yes
          have member := List.mem_of_getElem? asked
          obtain ⟨sound, inside, _⟩ := sound ok member reads
          refine ⟨p, t, asked, reads, proven_holds sound inside ?_ yes⟩
          simp only [File.fits, Bool.and_eq_true, List.all_eq_true] at ok
          have fits := ok.1.1.2 p member
          simp only [Procedure.fits, Bool.and_eq_true] at fits
          exact distinct_nodup.mp fits.1.1.1.2
        · split at h <;> cases h

end Engine
