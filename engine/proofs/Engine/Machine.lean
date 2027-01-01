import Mathlib.Tactic
import Engine.Program

/-! What the machine does with `found`, for every program that can stand in the memory: the three loops, step by step. -/

namespace Engine
open Wasm Wasm.SmallStep

/-- These numbers stand in the memory from byte `a` on, and all of them lie inside. -/
def Has (m : Mem) : Nat → List UInt32 → Prop
  | _, [] => True
  | a, w :: more => a + 4 < 2 ^ 32 ∧ a + 4 ≤ m.pages * 65536 ∧ m.read32 (.ofNat a) = w ∧ Has m (a + 4) more

theorem Has.append {m : Mem} {one two : List UInt32} {a : Nat} : Has m a (one ++ two) ↔ Has m a one ∧ Has m (a + 4 * one.length) two := by
  induction one generalizing a with
  | nil => simp [Has]
  | cons w more ih => simp only [List.cons_append, Has, ih, List.length_cons, and_assoc]; rw [show a + 4 + 4 * more.length = a + 4 * (more.length + 1) by ring]

theorem onward_toNat (a b : Nat) : UInt32.ofNat b + UInt32.ofNat a = UInt32.ofNat (a + b) := by
  rw [Nat.add_comm, UInt32.ofNat_add]

theorem next4 (a : Nat) : 4 + UInt32.ofNat a = UInt32.ofNat (a + 4) := onward_toNat a 4
theorem next8 (a : Nat) : 8 + UInt32.ofNat a = UInt32.ofNat (a + 8) := onward_toNat a 8
theorem next12 (a : Nat) : 12 + UInt32.ofNat a = UInt32.ofNat (a + 12) := onward_toNat a 12

theorem less (n : Nat) : UInt32.ofNat (n + 1) - 1 = UInt32.ofNat n := by
  rw [UInt32.ofNat_add]; exact UInt32.add_sub_cancel _ _

theorem toNat_small {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by simp [UInt32.toNat_ofNat']; omega

theorem some_left {n : Nat} (h : n + 1 < 2 ^ 32) : UInt32.ofNat (n + 1) ≠ 0 := by
  intro z; have := congrArg UInt32.toNat z
  rw [toNat_small h] at this; simp at this

def Reaches {α : Type} (a b : Config α) : Prop := ∃ trace, Steps a trace b

theorem Reaches.head {α : Type} {a b c : Config α} {kind : StepKind} (step : Step a kind b) : Reaches b c → Reaches a c
  | ⟨_, rest⟩ => ⟨_, .cons step rest⟩

/-- A call of one function of a module ends with these results and leaves the store as it was, and with it the memory. Every run that ends gives them, and no run traps. `arguments` and `values` are stacks: the last one comes first. -/
def Runs {α : Type} (instance_ : ModuleInstance α) (function : Nat) (store : Store α) (arguments values : List Value) : Prop :=
  ∃ start, initConfig instance_ function store arguments = .ok start ∧
    TerminatesWith start (fun out after => out = values ∧ after.wasm = store) ∧
    PartiallyMeets start (fun out after => out = values ∧ after.wasm = store) ∧
    ∀ reason, ¬ TrapsWith start reason (fun _ => True)

theorem runs_of_reaches {α : Type} {instance_ : ModuleInstance α} {function : Nat} {store : Store α}
    {arguments values : List Value} {start : Config α} {runtime : RuntimeEnv α}
    (hstart : initConfig instance_ function store arguments = .ok start)
    (h : Reaches start ⟨.done values, ⟨runtime, store⟩⟩) : Runs instance_ function store arguments values := by
  obtain ⟨trace, steps⟩ := h
  have hends : TerminatesWith start (fun out after => out = values ∧ after.wasm = store) := ⟨trace, _, _, steps, rfl, rfl⟩
  exact ⟨start, hstart, hends, hends.toPartiallyMeets, fun _ trapped => hends.not_trapsWith trapped⟩

theorem Reaches.trans {α : Type} {a b c : Config α} : Reaches a b → Reaches b c → Reaches a c
  | ⟨_, one⟩, ⟨_, two⟩ => ⟨_, one.trans two⟩

macro "walk" : tactic => `(tactic| repeat (first
  | refine Reaches.head Step.const ?_ | refine Reaches.head (Step.localGet rfl) ?_
  | refine Reaches.head (Step.localSet rfl) ?_ | refine Reaches.head Step.add ?_ | refine Reaches.head Step.sub ?_
  | refine Reaches.head Step.and ?_ | refine Reaches.head (Step.eqz rfl) ?_ | refine Reaches.head (Step.eq rfl) ?_
  | refine Reaches.head (Step.exitControl rfl) ?_))

/-- An `if` whose condition is known. -/
macro "yes" : tactic => `(tactic| (refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_; · simp [*]; done))
macro "no" : tactic => `(tactic| (refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_; · simp [*]; done))

theorem inside {m : Mem} {a : Nat} (small : a + 4 < 2 ^ 32) (room : a + 4 ≤ m.pages * 65536) :
    (UInt32.ofNat a).toNat + (0 : UInt32).toNat + 4 ≤ m.pages * 65536 := by
  rw [toNat_small (by omega)]; simpa using room

/-- Reads the number that stands at `at`. -/
macro "load" small:term:max room:term:max is:term:max : tactic => `(tactic| (
  refine Reaches.head (Step.load32 rfl (inside $small $room)) ?_; rw [UInt32.add_zero, $is:term]))

variable {α : Type} (store : MachineStore α) (facts : UInt32)

/-- Where `found` stands with its locals, in the body of a loop that `after` follows. -/
def inLoop (body after : Wasm.Program) (a : Nat) (there left list : UInt32) : Config α :=
  ⟨.running ⟨⟨[.i32 (.ofNat a), .i32 there, .i32 facts], [.i32 left, .i32 list], []⟩, body, 2, [],
    [⟨.loop, 0, 0, body, after, []⟩], []⟩, store⟩

def outside (code : Wasm.Program) (a : Nat) (there left list : UInt32) : Config α :=
  ⟨.running ⟨⟨[.i32 (.ofNat a), .i32 there, .i32 facts], [.i32 left, .i32 list], []⟩, code, 2, [], [], []⟩, store⟩

attribute [local irreducible] afterPicks afterSteps afterSets

/-- Whether one of these rights is among the facts. -/
def holds (facts right : UInt32) : Bool := right &&& facts ≠ 0

theorem picks (rights : List UInt32) (rest : List UInt32) (a : Nat) (there list : UInt32) (small : rights.length < 2 ^ 32)
    (has : Has store.wasm.mem a (rights ++ rest)) :
    Reaches (inLoop store facts picksBody afterPicks a there (.ofNat rights.length) list)
      (outside store facts afterPicks (a + 4 * rights.length) (if rights.all (holds facts) then there else 0) 0 list) := by
  induction rights generalizing a there with
  | nil =>
    unfold inLoop outside picksBody
    walk
    no
    walk
    exact ⟨_, .refl _⟩
  | cons right more ih =>
    obtain ⟨low, room, is, has⟩ := has
    have left := some_left small
    have next := ih (a + 4) (if holds facts right then there else 0) (by simp at small; omega) has
    have same : (if more.all (holds facts) then (if holds facts right then there else 0) else 0) =
        if (right :: more).all (holds facts) then there else 0 := by
      cases h : holds facts right <;> simp [h]
    rw [same, show a + 4 + 4 * more.length = a + 4 * (right :: more).length by simp; ring] at next
    refine Reaches.trans ?_ next
    unfold inLoop
    rw [← less more.length, ← next4 a]
    unfold picksBody withoutRight onward oneLess
    simp only [List.cons_append, List.nil_append, List.length_cons]
    walk
    refine Reaches.head (Step.iff (ite_eq_left left).symm) ?_
    walk
    load low room is
    walk
    by_cases h : right &&& facts = 0
    · have none : holds facts right = false := by simp [holds, h]
      rw [none]
      yes
      walk
      exact ⟨_, .single (.br rfl)⟩
    · have one : holds facts right = true := by simp [holds, h]
      rw [one]
      no
      walk
      exact ⟨_, .single (.br rfl)⟩

/-- The first of these numbers says what comes after the lines `if (found == Nothing) return NotFound`. -/
theorem steps (next : UInt32) (other : next ≠ 1) (rest : List UInt32) (guards a : Nat) (there left list : UInt32)
    (has : Has store.wasm.mem a (List.replicate guards 1 ++ next :: rest)) :
    Reaches (inLoop store facts stepsBody afterSteps a there left list)
      (if there = 0 ∧ guards ≠ 0 then ⟨.done [.i32 0, .i32 0], store⟩ else outside store facts afterSteps (a + 4 * guards) there left list) := by
  induction guards generalizing a with
  | zero =>
    obtain ⟨low, room, is, _⟩ := has
    simp only [ne_eq, not_true_eq_false, and_false, ite_false, Nat.mul_zero, Nat.add_zero]
    unfold inLoop outside stepsBody
    walk
    load low room is
    walk
    no
    walk
    exact ⟨_, .refl _⟩
  | succ n ih =>
    obtain ⟨low, room, is, has⟩ := has
    by_cases gone : there = 0
    · subst gone
      simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, and_self, ite_true]
      unfold inLoop stepsBody only
      simp only [List.cons_append, List.nil_append]
      walk
      load low room is
      walk
      yes
      walk
      yes
      walk
      exact ⟨_, .single .returnFromFunction⟩
    · have next := ih (a + 4) has
      simp only [gone, false_and, ite_false] at next ⊢
      rw [show a + 4 + 4 * n = a + 4 * (n + 1) by ring] at next
      refine Reaches.trans ?_ next
      unfold inLoop
      rw [← next4 a]
      unfold stepsBody onward
      simp only [List.cons_append, List.nil_append]
      walk
      load low room is
      walk
      yes
      walk
      no
      walk
      exact ⟨_, .single (.br rfl)⟩

/-- What one field takes that a save sets: the rights to edit it, which field it is, and which input it gets. -/
abbrev Sets := UInt32 × UInt32 × UInt32
def Sets.words (s : Sets) : List UInt32 := [s.1, s.2.1, s.2.2]

theorem sets (all : List Sets) (rest : List UInt32) (a : Nat) (there list : UInt32) (small : all.length < 2 ^ 32)
    (has : Has store.wasm.mem a (all.flatMap Sets.words ++ rest)) :
    Reaches (inLoop store facts setsBody afterSets a there (.ofNat all.length) list)
      ⟨.done (if all.all (holds facts ·.1) then [.i32 list, .i32 2] else [.i32 0, .i32 1]), store⟩ := by
  induction all generalizing a with
  | nil =>
    unfold inLoop setsBody
    walk
    no
    walk
    unfold afterSets
    walk
    exact ⟨_, .single .finish⟩
  | cons one more ih =>
    obtain ⟨low, room, is, _, _, _, _, _, _, has⟩ := has
    have left := some_left small
    by_cases h : one.1 &&& facts = 0
    · have none : holds facts one.1 = false := by simp [holds, h]
      simp only [List.all_cons, none, Bool.false_and, Bool.false_eq_true, ite_false]
      unfold inLoop setsBody withoutRight only
      simp only [List.cons_append, List.nil_append, List.length_cons]
      walk
      refine Reaches.head (Step.iff (ite_eq_left left).symm) ?_
      walk
      load low room is
      walk
      yes
      walk
      exact ⟨_, .single .returnFromFunction⟩
    · have may : holds facts one.1 = true := by simp [holds, h]
      have next := ih (a + 12) (by simp at small; omega) has
      simp only [List.all_cons, may, Bool.true_and]
      refine Reaches.trans ?_ next
      unfold inLoop
      rw [← less more.length, ← next12 a]
      unfold setsBody withoutRight onward oneLess
      simp only [List.cons_append, List.nil_append, List.length_cons]
      walk
      refine Reaches.head (Step.iff (ite_eq_left left).symm) ?_
      walk
      load low room is
      walk
      no
      walk
      exact ⟨_, .single (.br rfl)⟩

/-! ## The whole of `found` -/

/-- How a procedure ends. Behind an answer and behind a save stands what the tools need, and the engine only says where. -/
inductive End where
  | notFound
  | answer (rest : List UInt32)
  | save (all : List Sets) (rest : List UInt32)

def End.words : End → List UInt32
  | .notFound => [0]
  | .answer rest => 3 :: rest
  | .save all rest => 2 :: .ofNat all.length :: (all.flatMap Sets.words ++ rest)

/-- The code of one procedure: the rights to read each field behind `pick`, how often a line looks for Nothing, and the end. -/
structure Code where
  picks : List UInt32
  guards : Nat
  ends : End

def Code.words (c : Code) : List UInt32 := .ofNat c.picks.length :: (c.picks ++ (List.replicate c.guards 1 ++ c.ends.words))

def End.decides (facts list : UInt32) : End → UInt32 × UInt32
  | .notFound => (0, 0)
  | .answer _ => (3, list)
  | .save all _ => if all.all (holds facts ·.1) then (2, list) else (1, 0)

/-- No list is so long that its length doesn't fit in a number. -/
def End.small : End → Prop
  | .save all _ => all.length < 2 ^ 32
  | _ => True

/-- What `found` decides: what to do, and where in the memory it stands. -/
def Code.decides (c : Code) (a : Nat) (there facts : UInt32) : UInt32 × UInt32 :=
  let there := if c.picks.all (holds facts) then there else 0
  let list := UInt32.ofNat (a + 4 + 4 * c.picks.length + 4 * c.guards + 4)
  if there = 0 ∧ c.guards ≠ 0 then (0, 0)
  else c.ends.decides facts list

def results (d : UInt32 × UInt32) : List Value := [.i32 d.2, .i32 d.1]

theorem ends (e : End) (a : Nat) (there left list : UInt32) (small : e.small)
    (has : Has store.wasm.mem a e.words) :
    Reaches (outside store facts afterSteps a there left list)
      ⟨.done (results (e.decides facts (.ofNat (a + 4)))), store⟩ := by
  cases e with
  | notFound =>
    obtain ⟨low, room, is, _⟩ := has
    unfold outside afterSteps only results End.decides
    simp only [List.cons_append, List.nil_append]
    walk
    load low room is
    walk
    yes
    walk
    exact ⟨_, .single .returnFromFunction⟩
  | answer rest =>
    obtain ⟨low, room, is, _⟩ := has
    unfold outside afterSteps only results End.decides
    simp only [List.cons_append, List.nil_append]
    rw [← next4 a]
    walk
    load low room is
    walk
    no
    walk
    load low room is
    walk
    yes
    walk
    exact ⟨_, .single .returnFromFunction⟩
  | save all rest =>
    obtain ⟨low, room, is, low', room', is', has⟩ := has
    have all_ := sets store facts all rest (a + 8) there (.ofNat (a + 4)) small has
    have same : results (if all.all (holds facts ·.1) then (2, .ofNat (a + 4)) else (1, 0)) =
        if all.all (holds facts ·.1) then [.i32 (.ofNat (a + 4)), .i32 2] else [.i32 0, .i32 1] := by split <;> rfl
    show Reaches _ ⟨.done (results (if all.all (holds facts ·.1) then (2, .ofNat (a + 4)) else (1, 0))), store⟩
    rw [same]
    refine Reaches.trans ?_ all_
    unfold outside inLoop afterSteps only onward
    simp only [List.cons_append, List.nil_append]
    rw [← next8 a]
    walk
    load low room is
    walk
    no
    walk
    load low room is
    walk
    no
    walk
    rw [next4]
    load low' room' is'
    walk
    exact ⟨_, .single .loop⟩

theorem found_ends (c : Code) (a : Nat) (there : UInt32) (few : c.picks.length < 2 ^ 32)
    (small : c.ends.small) (has : Has store.wasm.mem a c.words) :
    Reaches (outside store facts foundFunction.body a there 0 0) ⟨.done (results (c.decides a there facts)), store⟩ := by
  obtain ⟨low, room, is, has⟩ := has
  refine Reaches.trans (b := inLoop store facts picksBody afterPicks (a + 4) there (.ofNat c.picks.length) 0) ?_ ?_
  · unfold outside inLoop foundFunction onward
    simp only [List.cons_append, List.nil_append]
    rw [← next4 a]
    walk
    load low room is
    walk
    exact ⟨_, .single .loop⟩
  refine Reaches.trans (picks store facts c.picks _ (a + 4) there 0 few has) ?_
  unfold Code.decides
  generalize (if c.picks.all (holds facts) then there else 0) = there
  have behind := (Has.append.mp has).2
  have last := (Has.append.mp behind).2
  obtain ⟨next, rest, is_, other⟩ : ∃ next rest, c.ends.words = next :: rest ∧ next ≠ 1 := by
    cases c.ends <;> exact ⟨_, _, rfl, by decide⟩
  have through := steps store facts next other rest c.guards (a + 4 + 4 * c.picks.length) there 0 0 (by rw [← is_]; exact behind)
  refine Reaches.trans (b := inLoop store facts stepsBody afterSteps (a + 4 + 4 * c.picks.length) there 0 0) ?_ (Reaches.trans through ?_)
  · unfold outside inLoop afterPicks
    simp only [List.cons_append, List.nil_append]
    exact ⟨_, .single .loop⟩
  by_cases gone : there = 0 ∧ c.guards ≠ 0
  · simp only [gone, ne_eq, not_false_eq_true, and_self, ite_true]; exact ⟨_, .refl _⟩
  · rw [ite_eq_right gone, ite_eq_right gone]
    rw [List.length_replicate] at last
    exact ends store facts c.ends _ there 0 0 small last

/-- A call of `found`, for every program whose code stands at `a`. -/
theorem found_runs {instance_ : ModuleInstance α} (h : instance_.module = engine) (store : Store α) (c : Code) (a : Nat) (there facts : UInt32)
    (few : c.picks.length < 2 ^ 32) (small : c.ends.small) (has : Has store.mem a c.words) :
    Runs instance_ 1 store [.i32 facts, .i32 there, .i32 (.ofNat a)] (results (c.decides a there facts)) :=
  runs_of_reaches (by simp [initConfig, h, engine, foundFunction, Function.toLocals, Function.numParams]; rfl)
    (found_ends ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩ facts c a there few small has)

/-! ## The other two -/

theorem begin_runs {instance_ : ModuleInstance α} (h : instance_.module = engine) (store : Store α) (me : UInt64) :
    Runs instance_ 0 store [.i64 me] [.i32 (if me = 0 then 0 else 1)] := by
  suffices reaches : Reaches ⟨.running ⟨⟨[.i64 me], [], []⟩, beginFunction.body, 1, [], [], []⟩, ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩⟩ ⟨.done [.i32 (if me = 0 then 0 else 1)], ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩⟩ from
    runs_of_reaches (by simp [initConfig, h, engine, beginFunction, Function.toLocals, Function.numParams]) reaches
  refine Reaches.head (Step.localGet rfl) (Reaches.head Step.constI64 (Reaches.head (Step.neI64 rfl) ?_))
  by_cases z : me = 0 <;> simp only [z, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> exact ⟨_, .single .finish⟩

theorem saved_runs {instance_ : ModuleInstance α} (h : instance_.module = engine) (store : Store α) (outcome tries : UInt32) :
    Runs instance_ 2 store [.i32 tries, .i32 outcome]
      [.i32 (if outcome = 0 then 0 else if outcome = 1 ∧ tries < 3 then 1 else if outcome = 1 then 2 else 3)] := by
  suffices reaches : Reaches ⟨.running ⟨⟨[.i32 outcome, .i32 tries], [], []⟩, savedFunction.body, 1, [], [], []⟩, ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩⟩ ⟨.done [.i32 (if outcome = 0 then 0 else if outcome = 1 ∧ tries < 3 then 1 else if outcome = 1 then 2 else 3)], ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩⟩ from
    runs_of_reaches (by simp [initConfig, h, engine, savedFunction, Function.toLocals, Function.numParams]) reaches
  by_cases a : outcome = 0 <;> by_cases b : outcome = 1 <;> by_cases c : tries < 3 <;>
    simp only [a, b, c, and_true, and_false, ite_true, ite_false] <;>
    repeat (first
      | refine Reaches.head Step.const ?_ | refine Reaches.head (Step.localGet rfl) ?_ | refine Reaches.head Step.and ?_
      | refine Reaches.head (Step.eq rfl) ?_ | refine Reaches.head (Step.eqz rfl) ?_ | refine Reaches.head (Step.ltU rfl) ?_
      | refine Reaches.head (Step.exitControl rfl) ?_ | yes | no
      | exact ⟨_, .single .returnFromFunction⟩ | exact ⟨_, .single .finish⟩)

end Engine
