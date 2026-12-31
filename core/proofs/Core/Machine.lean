import Mathlib.Tactic
import Core.Program

/-! What the machine does with the two functions, for every input. `Runs` is the same statement the watertight project uses. -/

namespace Core
open Wasm Wasm.SmallStep

def Reaches {α : Type} (a b : Config α) : Prop := ∃ trace, Steps a trace b

theorem Reaches.head {α : Type} {a b c : Config α} {kind : StepKind} (step : Step a kind b) : Reaches b c → Reaches a c
  | ⟨_, rest⟩ => ⟨_, .cons step rest⟩

/-- A call of one function of a module ends with these results and leaves the store as it was. Every run that ends gives them, and no run traps. `arguments` and `values` are stacks: the last one comes first. -/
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

/-- Runs the program as far as what is known decides where it goes. -/
macro "go" : tactic => `(tactic| repeat (first
  | refine Reaches.head Step.const ?_ | refine Reaches.head Step.constI64 ?_ | refine Reaches.head (Step.localGet rfl) ?_
  | refine Reaches.head Step.and ?_ | refine Reaches.head Step.or ?_ | refine Reaches.head (Step.eq rfl) ?_
  | refine Reaches.head (Step.eqz rfl) ?_ | refine Reaches.head (Step.eqzI64 rfl) ?_ | refine Reaches.head (Step.eqI64 rfl) ?_
  | refine Reaches.head (Step.ltU rfl) ?_ | refine Reaches.head (Step.exitControl rfl) ?_
  | (refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_; · simp [*]; done)
  | (refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_; · simp [*]; done)
  | exact ⟨_, .single .returnFromFunction⟩ | exact ⟨_, .single .finish⟩))

/-- What `found` decides: the code, the row to save, its new title and the url for the answer. -/
def decision (me id : UInt64) (newTitle there : UInt32) (owner teamOwner : UInt64) (role url : UInt32) :
    UInt32 × UInt64 × UInt32 × UInt32 :=
  if me = 0 ∨ there = 0 then (0, 0, 0, 0)
  else if owner = me ∨ role = 2 then (2, id, newTitle, url)
  else if teamOwner = me ∨ role = 1 then (1, 0, 0, 0)
  else (0, 0, 0, 0)

def results (d : UInt32 × UInt64 × UInt32 × UInt32) : List Value := [.i32 d.2.2.2, .i32 d.2.2.1, .i64 d.2.1, .i32 d.1]

/-- Where a call of a function begins, and where it ends. -/
def ends {α : Type} (instance_ : ModuleInstance α) (store : Store α) (f : Function) (params values : List Value) : Prop :=
  Reaches ⟨.running ⟨⟨params, [], []⟩, f.body, f.results.length, [], [], []⟩, ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩⟩
    ⟨.done values, ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩⟩

theorem found_ends {α : Type} (instance_ : ModuleInstance α) (store : Store α)
    (me id : UInt64) (newTitle there : UInt32) (owner teamOwner : UInt64) (role url : UInt32) :
    ends instance_ store foundFunction [.i64 me, .i64 id, .i32 newTitle, .i32 there, .i64 owner, .i64 teamOwner, .i32 role, .i32 url]
      (results (decision me id newTitle there owner teamOwner role url)) := by
  unfold ends decision
  by_cases a : me = 0 ∨ there = 0
  · rw [ite_eq_left a]; by_cases b : me = 0 <;> by_cases c : there = 0 <;> first | (exfalso; simp_all; done) | go
  · rw [ite_eq_right a]
    obtain ⟨a, b⟩ := not_or.mp a
    by_cases c : owner = me <;> by_cases d : role = 2 <;> by_cases e : teamOwner = me <;> by_cases f : role = 1 <;>
      simp only [c, d, e, f, or_true, or_false, ite_true, ite_false] <;> go

theorem saved_ends {α : Type} (instance_ : ModuleInstance α) (store : Store α) (outcome tries : UInt32) :
    ends instance_ store savedFunction [.i32 outcome, .i32 tries]
      [.i32 (if outcome = 0 then 0 else if outcome = 1 ∧ tries < 3 then 1 else if outcome = 1 then 2 else 3)] := by
  unfold ends
  by_cases a : outcome = 0 <;> by_cases b : outcome = 1 <;> by_cases c : tries < 3 <;>
    simp only [a, b, c, and_true, and_false, ite_true, ite_false] <;> go

macro "starts" h:ident : tactic => `(tactic| simp [initConfig, $h:ident, program, foundFunction, savedFunction, Function.toLocals, Function.numParams])

theorem found_runs {α : Type} {instance_ : ModuleInstance α} (h : instance_.module = program) (store : Store α)
    (me id : UInt64) (newTitle there : UInt32) (owner teamOwner : UInt64) (role url : UInt32) :
    Runs instance_ 0 store [.i32 url, .i32 role, .i64 teamOwner, .i64 owner, .i32 there, .i32 newTitle, .i64 id, .i64 me]
      (results (decision me id newTitle there owner teamOwner role url)) :=
  runs_of_reaches (by starts h) (found_ends instance_ store ..)

theorem saved_runs {α : Type} {instance_ : ModuleInstance α} (h : instance_.module = program) (store : Store α) (outcome tries : UInt32) :
    Runs instance_ 1 store [.i32 tries, .i32 outcome]
      [.i32 (if outcome = 0 then 0 else if outcome = 1 ∧ tries < 3 then 1 else if outcome = 1 then 2 else 3)] :=
  runs_of_reaches (by starts h) (saved_ends instance_ store ..)

end Core
