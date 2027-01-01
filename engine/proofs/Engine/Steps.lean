import Engine.Machine
import Engine.Memory

/-! What `work` does with each single step, for every program and every memory. -/

namespace Engine
open Wasm Wasm.SmallStep

/-- Where the loop stands: the next step, the names, the end of the stack, the stack and how many steps are left. -/
structure Now where
  next : Nat
  frame : Nat
  heap : Nat
  left : Nat
  top : Nat
  mem : Mem

/-- What the other locals hold. Each step sets those it needs, so it doesn't matter between two steps. -/
structure Junk where
  op : UInt32
  n : UInt32
  source : UInt32
  target : UInt32
  a : UInt64
  b : UInt64

variable {α : Type} (base : MachineStore α)

def outOf : Config α → Mem → Config α := fun c m => { c with store := { c.store with wasm := { c.store.wasm with mem := m } } }

def storeOf (m : Mem) : MachineStore α := { base with wasm := { base.wasm with mem := m } }

def loopControl : ControlFrame := ⟨.loop, 0, 0, workBody, [.const 0, .constI64 0], []⟩

/-- In the loop, with this code still to do. -/
def within (s : Now) (j : Junk) (code : Wasm.Program) (values : List Value := []) (controls : List ControlFrame := []) : Config α :=
  ⟨.running ⟨⟨[.i32 (.ofNat s.next), .i32 (.ofNat s.frame), .i32 (.ofNat s.heap), .i32 (.ofNat s.left)],
    [.i32 (.ofNat s.top), .i32 j.op, .i32 j.n, .i32 j.source, .i32 j.target, .i64 j.a, .i64 j.b], values⟩, code, 2, [], controls ++ [loopControl], []⟩, storeOf base s.mem⟩

/-- Where a step begins. -/
def head (s : Now) (j : Junk) : Config α := within base s j workBody

/-- It had no room or no time left, or it found something that no file has that passed its check. -/
def gaveUp (m : Mem) : Config α := ⟨.done [.i64 0, .i32 0], storeOf base m⟩

theorem Reaches.of_eq {a b : Config α} (h : a = b) : Reaches a b := h ▸ ⟨_, .refl _⟩

theorem reads32 {m : Mem} {a : Nat} (small : a + 4 < 2 ^ 32) (room : a + 4 ≤ m.pages * 65536) :
    (UInt32.ofNat a).toNat + (0 : UInt32).toNat + 4 ≤ m.pages * 65536 := inside small room

theorem reads64 {m : Mem} {a : Nat} (small : a < 2 ^ 32) (room : a + 8 ≤ m.pages * 65536) :
    (UInt32.ofNat a).toNat + (0 : UInt32).toNat + 8 ≤ m.pages * 65536 := by
  rw [small32 small]; simpa using room

theorem extend_is (x : UInt32) : evalScalarInt1? .extendUI32 (.i32 x) = some (.i64 x.toUInt64) := by
  simp [evalScalarInt1?, extendUnsigned32To64_eq]
theorem wrap_is (x : UInt64) : evalScalarInt1? .wrapI64 (.i64 x) = some (.i32 x.toUInt32) := by
  simp only [evalScalarInt1?, wrap64To32_eq, Option.some.injEq, Value.i32.injEq]
  apply UInt32.toNat_inj.mp
  simp

/-! The locals as plain lists after each instruction, so that no proof has to look through an older state. -/
section Plain
variable {α : Type} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 v : Value} {values remainder : List Value} {code : Wasm.Program} {arity : Nat}
  {controls : List ControlFrame} {calls : List CallFrame} {store : MachineStore α} {c : Config α}
theorem set0 (h : Reaches ⟨.running ⟨⟨[v,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 0 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get0 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x0 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 0 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
theorem set1 (h : Reaches ⟨.running ⟨⟨[x0,v,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 1 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get1 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x1 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 1 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
theorem set2 (h : Reaches ⟨.running ⟨⟨[x0,x1,v,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 2 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get2 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x2 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 2 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
theorem set3 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,v], [x4,x5,x6,x7,x8,x9,x10], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 3 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get3 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x3 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 3 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
theorem set4 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [v,x5,x6,x7,x8,x9,x10], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 4 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get4 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x4 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 4 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
theorem set5 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,v,x6,x7,x8,x9,x10], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 5 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get5 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x5 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 5 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
theorem set6 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,v,x7,x8,x9,x10], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 6 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get6 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x6 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 6 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
theorem set7 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,v,x8,x9,x10], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 7 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get7 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x7 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 7 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
theorem set8 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,v,x9,x10], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 8 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get8 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x8 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 8 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
theorem set9 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,v,x10], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 9 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get9 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x9 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 9 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
theorem set10 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,v], values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], v :: values⟩, .localSet 10 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localSet rfl) h
theorem get10 (h : Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], x10 :: values⟩, code, arity, remainder, controls, calls⟩, store⟩ c) :
    Reaches ⟨.running ⟨⟨[x0,x1,x2,x3], [x4,x5,x6,x7,x8,x9,x10], values⟩, .localGet 10 :: code, arity, remainder, controls, calls⟩, store⟩ c := Reaches.head (Step.localGet rfl) h
end Plain

/-- One instruction after the other, as long as none of them needs to know anything. -/
macro "walks" : tactic => `(tactic| repeat (first
  | refine Reaches.head Step.const ?_ | refine Reaches.head Step.constI64 ?_
  | refine get0 ?_ | refine set0 ?_
  | refine get1 ?_ | refine set1 ?_
  | refine get2 ?_ | refine set2 ?_
  | refine get3 ?_ | refine set3 ?_
  | refine get4 ?_ | refine set4 ?_
  | refine get5 ?_ | refine set5 ?_
  | refine get6 ?_ | refine set6 ?_
  | refine get7 ?_ | refine set7 ?_
  | refine get8 ?_ | refine set8 ?_
  | refine get9 ?_ | refine set9 ?_
  | refine get10 ?_ | refine set10 ?_
  | refine Reaches.head (Step.scalarInt1 (extend_is _)) ?_ | refine Reaches.head (Step.scalarInt1 (wrap_is _)) ?_
  | refine Reaches.head (Step.scalarInt1 rfl) ?_ | refine Reaches.head (Step.scalarInt2 rfl rfl) ?_
  | refine Reaches.head (Step.exitControl rfl) ?_))

theorem add_ofNat (a b : Nat) : UInt32.ofNat b + UInt32.ofNat a = UInt32.ofNat (a + b) := onward_toNat a b
theorem sub_ofNat {a b : Nat} (h : b ≤ a) : UInt32.ofNat a - UInt32.ofNat b = UInt32.ofNat (a - b) := by
  rw [UInt32.ofNat_sub h]

theorem lt_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : UInt32.ofNat a < UInt32.ofNat b ↔ a < b := by
  rw [UInt32.lt_iff_toNat_lt, small32 ha, small32 hb]

/-- The checks before a step: it gives up, or it has read which step comes. -/
theorem readies (s : Now) (j : Junk) (small : s.top + 8 < 2 ^ 32) (heap : s.heap < 2 ^ 32) (left : s.left < 2 ^ 32)
    (low : s.next + 4 < 2 ^ 32) (room : s.next + 4 ≤ s.mem.pages * 65536) (rest : Wasm.Program) :
    Reaches (within base s j (ready ++ rest)) (if s.left = 0 ∨ s.heap < s.top + 8 then gaveUp base s.mem
      else within base { s with next := s.next + 4, left := s.left - 1 } { j with op := at32 s.mem s.next } rest) := by
  unfold within ready
  simp only [List.cons_append, List.nil_append]
  walks
  have eight : (8 : UInt32) + .ofNat s.top = .ofNat (s.top + 8) := add_ofNat s.top 8
  by_cases stop : s.left = 0 ∨ s.heap < s.top + 8
  · rw [ite_eq_left stop]
    refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
    · rw [eight]
      rcases stop with none | full
      · simp only [none]; split <;> split <;> first | decide | (rename_i z _; exact absurd rfl z)
      · have more : UInt32.ofNat (s.top + 8) > .ofNat s.heap := (lt_ofNat heap small).mpr full
        rw [ite_eq_left more]; split <;> decide
    walks
    exact ⟨_, .single .returnFromFunction⟩
  · rw [ite_eq_right stop]
    have some_ : s.left ≠ 0 := fun z => stop (.inl z)
    have fits : ¬ s.heap < s.top + 8 := fun f => stop (.inr f)
    refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
    · rw [eight]
      have : UInt32.ofNat s.left ≠ 0 := by
        intro z; have := congrArg UInt32.toNat z; rw [small32 left] at this; exact some_ (by simpa using this)
      have less : ¬ UInt32.ofNat (s.top + 8) > .ofNat s.heap := fun more => fits ((lt_ofNat heap small).mp more)
      rw [ite_eq_right less, ite_eq_right this]; decide
    walks
    refine Reaches.head (Step.load32 rfl (reads32 low room)) ?_
    walks
    refine Reaches.of_eq ?_
    have one : UInt32.ofNat s.left - 1 = .ofNat (s.left - 1) := sub_ofNat (b := 1) (by omega)
    have four : (4 : UInt32) + .ofNat s.next = .ofNat (s.next + 4) := add_ofNat s.next 4
    rw [one, four, UInt32.add_zero]
    rfl

/-- Passes by a step that isn't the one. -/
theorem skips (s : Now) (j : Junk) (how : UInt32) (does rest : Wasm.Program) (other : j.op ≠ how) :
    Reaches (within base s j (step how does ++ rest)) (within base s j rest) := by
  unfold within step
  by_cases zero : how = 0
  · subst zero
    simp only [ite_true, List.cons_append, List.nil_append]
    walks
    refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
    · rw [ite_eq_right other]; decide
    walks
    exact ⟨_, .refl _⟩
  · simp only [zero, ite_false, List.cons_append, List.nil_append]
    walks
    refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
    · rw [ite_eq_right other]; decide
    walks
    exact ⟨_, .refl _⟩

def blockControl (does rest : Wasm.Program) : ControlFrame := ⟨.block, 0, 0, does, rest, []⟩

theorem enters (s : Now) (j : Junk) (how : UInt32) (does rest : Wasm.Program) (same : j.op = how) :
    Reaches (within base s j (step how does ++ rest)) (within base s j does [] [blockControl does rest]) := by
  unfold within step
  by_cases zero : how = 0
  · subst zero
    simp only [ite_true, List.cons_append, List.nil_append]
    walks
    refine Reaches.head (Step.iff (ite_eq_left ?_).symm) (Reaches.of_eq rfl)
    rw [ite_eq_left same]; decide
  · simp only [zero, ite_false, List.cons_append, List.nil_append]
    walks
    refine Reaches.head (Step.iff (ite_eq_left ?_).symm) (Reaches.of_eq rfl)
    rw [ite_eq_left same]; decide

/-- The steps before this one are passed by, and this one begins. -/
macro "finds" : tactic => `(tactic| (
  repeat refine Reaches.trans (skips _ _ _ _ _ _ (by dsimp only; decide)) ?_
  refine Reaches.trans (enters _ _ _ _ _ _ rfl) ?_))

/-- What is behind the checks. -/
def dispatch : Wasm.Program :=
  step 0 fixedStep ++ (step 1 nameStep ++ (step 2 setStep ++ (step 3 jumpStep ++ (step 4 unlessStep ++ (step 5 textStep ++ (step 6 callStep ++
  (step 7 backStep ++ (step 8 listStep ++ (takesOne ++ (step 9 notStep ++ (step 10 longStep ++ (step 11 partStep ++ (step 12 restStep ++ (step 13 digitsStep ++
  (takesTwo ++ (step 14 addStep ++ (step 15 subStep ++ (step 16 mulStep ++ (step 17 divStep ++ (step 18 modStep ++ (step 19 equalStep ++ (step 20 lessStep ++
  (step 21 firstStep ++ (step 22 sameStep ++ step 23 joinStep))))))))))))))))))))))))

theorem workBody_is : workBody = ready ++ dispatch := by simp only [workBody, dispatch, List.append_assoc]

theorem back_to_head : branchTarget? 2 1 [blockControl d r, loopControl] ([] : List Value) = some (workBody, [loopControl], []) := rfl

/-- The stack and what was made so far lie in the memory, and all places fit in 32 bits. -/
structure Now.Good (s : Now) : Prop where
  low : s.frame ≤ s.top
  fits : s.top + 8 ≤ s.heap
  inside : s.heap ≤ s.mem.pages * 65536
  small : s.heap < 2 ^ 32

/-- So many bytes of the file stand from the next step on. -/
def Now.code (s : Now) (bytes : Nat) : Prop := s.next + bytes < 2 ^ 32 ∧ s.next + bytes ≤ s.mem.pages * 65536

def push (s : Now) (v : UInt64) : Now := { s with top := s.top + 8, mem := s.mem.write64 (.ofNat s.top) v }

theorem fixed_step (s : Now) (j : Junk) (good : s.Good) (code : s.code 8) :
    Reaches (within base s { j with op := 0 } dispatch) (head base { push s (at64 s.mem s.next) with next := s.next + 8 } { j with op := 0 }) := by
  unfold dispatch
  finds
  unfold within fixedStep
  walks
  refine Reaches.head (Step.load64 rfl (reads64 (by have := code.1; omega) code.2)) ?_
  refine Reaches.head (Step.store64 rfl (reads64 (by have := good.fits; have := good.small; omega) (good.fits.trans good.inside))) ?_
  walks
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  have one : (8 : UInt32) + .ofNat s.next = .ofNat (s.next + 8) := add_ofNat s.next 8
  have two : (8 : UInt32) + .ofNat s.top = .ofNat (s.top + 8) := add_ofNat s.top 8
  rw [one, two, UInt32.add_zero, UInt32.add_zero]
  rfl

theorem times8 (n : Nat) : UInt32.ofNat n <<< ((3 : UInt32) % 32) = .ofNat (8 * n) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftLeft]
  simp [UInt32.toNat_ofNat', Nat.shiftLeft_eq]
  omega

theorem times4 (n : Nat) : UInt32.ofNat n <<< ((2 : UInt32) % 32) = .ofNat (4 * n) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftLeft]
  simp [UInt32.toNat_ofNat', Nat.shiftLeft_eq]
  omega

theorem eight_on (a : Nat) : (8 : UInt32) + .ofNat a = .ofNat (a + 8) := add_ofNat a 8
theorem four_on (a : Nat) : (4 : UInt32) + .ofNat a = .ofNat (a + 4) := add_ofNat a 4
theorem eight_off {a : Nat} (h : 8 ≤ a) : UInt32.ofNat a - 8 = .ofNat (a - 8) := sub_ofNat (b := 8) h
theorem four_off {a : Nat} (h : 4 ≤ a) : UInt32.ofNat a - 4 = .ofNat (a - 4) := sub_ofNat (b := 4) h
theorem one_off {a : Nat} (h : 1 ≤ a) : UInt32.ofNat a - 1 = .ofNat (a - 1) := sub_ofNat (b := 1) h

/-- Reads or writes at a place that lies in the memory. -/
macro "loads64" small:term:max room:term:max : tactic => `(tactic| (refine Reaches.head (Step.load64 rfl (reads64 $small $room)) ?_; rw [UInt32.add_zero]))
macro "loads32" small:term:max room:term:max : tactic => `(tactic| (refine Reaches.head (Step.load32 rfl (reads32 $small $room)) ?_; rw [UInt32.add_zero]))
macro "stores64" small:term:max room:term:max : tactic => `(tactic| (refine Reaches.head (Step.store64 rfl (reads64 $small $room)) ?_; rw [UInt32.add_zero]))

theorem name_step (s : Now) (j : Junk) (good : s.Good) (code : s.code 4) {i : Nat} (is : at32 s.mem s.next = .ofNat i) (ours : s.frame + 8 * i + 8 ≤ s.top) :
    Reaches (within base s { j with op := 1 } dispatch)
      (head base { push s (at64 s.mem (s.frame + 8 * i)) with next := s.next + 4 } { j with op := 1 }) := by
  obtain ⟨low, fits, inside, small⟩ := good
  unfold dispatch
  finds
  unfold within nameStep
  walks
  loads32 code.1 code.2
  rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat s.next) = .ofNat i from is]
  walks
  rw [times8, add_ofNat, Nat.add_comm]
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  rw [four_on, eight_on, Nat.add_comm (8 * i)]
  rfl

theorem set_step (s : Now) (j : Junk) (good : s.Good) (code : s.code 4) {i : Nat} (is : at32 s.mem s.next = .ofNat i) (ours : s.frame + 8 * i + 8 ≤ s.top - 8) (some_ : s.frame + 8 ≤ s.top) :
    Reaches (within base s { j with op := 2 } dispatch)
      (head base { s with next := s.next + 4, top := s.top - 8, mem := s.mem.write64 (.ofNat (s.frame + 8 * i)) (at64 s.mem (s.top - 8)) } { j with op := 2 }) := by
  obtain ⟨low, fits, inside, small⟩ := good
  unfold dispatch
  finds
  unfold within setStep
  walks
  loads32 code.1 code.2
  rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat s.next) = .ofNat i from is]
  walks
  rw [times8, add_ofNat, eight_off (by omega)]
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  rw [four_on]
  rfl

theorem jump_step (s : Now) (j : Junk) (code : s.code 4) {goal : Nat} (is : at32 s.mem s.next + .ofNat (s.next + 4) = .ofNat goal) :
    Reaches (within base s { j with op := 3 } dispatch) (head base { s with next := goal } { j with op := 3 }) := by
  unfold dispatch
  finds
  unfold within jumpStep
  walks
  loads32 code.1 code.2
  walks
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  rw [four_on, show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat s.next) + .ofNat (s.next + 4) = .ofNat goal from is]
  rfl

theorem unless_step (s : Now) (j : Junk) (good : s.Good) (code : s.code 4) (some_ : s.frame + 8 ≤ s.top) {goal : Nat} (is : at32 s.mem s.next + .ofNat (s.next + 4) = .ofNat goal) :
    ∃ j', Reaches (within base s { j with op := 4 } dispatch)
      (head base { s with next := if at64 s.mem (s.top - 8) = 0 then goal else s.next + 4, top := s.top - 8 } j') := by
  obtain ⟨low, fits, inside, small⟩ := good
  refine ⟨{ j with op := 4, n := at32 s.mem s.next }, ?_⟩
  unfold dispatch
  finds
  unfold within unlessStep
  walks
  loads32 code.1 code.2
  walks
  rw [eight_off (by omega)]
  loads64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  by_cases zero : at64 s.mem (s.top - 8) = 0
  · refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
    · rw [show (storeOf base s.mem).wasm.mem.read64 (UInt32.ofNat (s.top - 8)) = 0 from zero]; decide
    walks
    refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
    rw [four_on, show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat s.next) + .ofNat (s.next + 4) = .ofNat goal from is, ite_eq_left zero]
    rfl
  · refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
    · rw [ite_eq_right (show ¬ (storeOf base s.mem).wasm.mem.read64 (UInt32.ofNat (s.top - 8)) = 0 from zero)]; decide
    walks
    refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
    rw [four_on, ite_eq_right zero]
    rfl

/-- How a text, a list or a set is written in one number: how many, and where. -/
def slice (many place : Nat) : UInt64 := .ofNat (many * 2 ^ 32 + place)

theorem slice_is {many place : Nat} (h : place < 2 ^ 32) (k : many < 2 ^ 32) :
    (UInt32.ofNat many).toUInt64 <<< ((32 : UInt64) % 64) ||| (UInt32.ofNat place).toUInt64 = slice many place := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, small32 h, small32 k, slice, UInt64.toNat_ofNat']
  rw [show ((32 : UInt64) % 64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show many * 2 ^ 32 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

theorem text_step (s : Now) (j : Junk) (good : s.Good) {n : Nat} (code : s.code (4 + 4 * n)) (is : at32 s.mem s.next = .ofNat n) :
    ∃ j', Reaches (within base s { j with op := 5 } dispatch)
      (head base { push s (slice n (s.next + 4)) with next := s.next + 4 + 4 * n } j') := by
  obtain ⟨low, fits, inside, small⟩ := good
  obtain ⟨one, two⟩ := code
  refine ⟨{ j with op := 5, n := .ofNat n }, ?_⟩
  unfold dispatch
  finds
  unfold within textStep
  walks
  loads32 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  rw [show (storeOf base s.mem).wasm.mem.read32 (UInt32.ofNat s.next) = .ofNat n from is]
  walks
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  refine Reaches.head (Step.br rfl) (Reaches.of_eq ?_)
  rw [four_on, eight_on, times4, add_ofNat, slice_is (by omega) (by omega)]
  rfl

end Engine
