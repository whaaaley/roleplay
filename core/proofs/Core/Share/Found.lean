import Core.Share.Machine

/-! The whole of `found`: what it decides, and what the memory holds then. -/

namespace Core.Share
open Wasm Wasm.SmallStep

instance (m : Mem) (i : Nat) : Decidable (isFriend m i) := inferInstanceAs (Decidable (_ ≠ _))

/-- What `found` decides: the code, the title and the url for the messages, and the memory with the new shares. -/
def decision (m : Mem) (me : UInt64) (member : UInt32) (id : UInt64) (message there : UInt32) (owner : UInt64) (title url : UInt32) (total : Nat) :
    (UInt32 × UInt32 × UInt32) × Mem :=
  if me = 0 ∨ there = 0 ∨ owner ≠ me then ((0, 0, 0), m)
  else if ∃ j < total, ¬ isFriend m j then ((1, 0, 0), m)
  else if member = 0 then ((2, 0, 0), m)
  else ((3, title, url), writeAll me id message m 0 total)

def results (d : UInt32 × UInt32 × UInt32) : List Value := [.i32 d.2.2, .i32 d.2.1, .i32 d.1]

/-- A call ends with these results and leaves this memory, and nothing else in the store is changed. Every run that ends gives them, and no run traps. -/
def Leaves {α : Type} (instance_ : ModuleInstance α) (function : Nat) (store : Store α) (arguments values : List Value) (m : Mem) : Prop :=
  ∃ start, initConfig instance_ function store arguments = .ok start ∧
    TerminatesWith start (fun out after => out = values ∧ after.wasm = { store with mem := m }) ∧
    PartiallyMeets start (fun out after => out = values ∧ after.wasm = { store with mem := m }) ∧
    ∀ reason, ¬ TrapsWith start reason (fun _ => True)

theorem leaves_of_reaches {α : Type} {instance_ : ModuleInstance α} {function : Nat} {store : Store α} {m : Mem}
    {arguments values : List Value} {start : Config α} {runtime : RuntimeEnv α}
    (hstart : initConfig instance_ function store arguments = .ok start)
    (h : Reaches start ⟨.done values, ⟨runtime, { store with mem := m }⟩⟩) : Leaves instance_ function store arguments values m := by
  obtain ⟨trace, steps⟩ := h
  have hends : TerminatesWith start (fun out after => out = values ∧ after.wasm = { store with mem := m }) := ⟨trace, _, _, steps, rfl, rfl⟩
  exact ⟨start, hstart, hends, hends.toPartiallyMeets, fun _ trapped => hends.not_trapsWith trapped⟩

theorem shl_total {count : UInt32} (h : count.toNat ≤ 50) : count <<< (4 % 32) = friendAt count.toNat := by
  apply UInt32.toNat_inj.mp; rw [friendAt_toNat h]; simp [Nat.shiftLeft_eq]; omega

attribute [local irreducible] everyBody afterEvery forBody ending friendAt shareAt

theorem found_ends {α : Type} (store : MachineStore α) (me id owner : UInt64) (member message there title url count : UInt32)
    (room : 1 ≤ store.wasm.mem.pages) (small : count.toNat ≤ 50) :
    Reaches ⟨.running ⟨⟨given me member id message there owner title url count, [.i32 0, .i32 0, .i32 0], []⟩, foundFunction.body, 3, [], [], []⟩, store⟩
      ⟨.done (results (decision store.wasm.mem me member id message there owner title url count.toNat).1),
        withMem store (decision store.wasm.mem me member id message there owner title url count.toNat).2⟩ := by
  unfold decision given
  by_cases a : me = 0 ∨ there = 0 ∨ owner ≠ me
  · rw [ite_eq_left a]
    unfold foundFunction only
    walk
    refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
    · by_cases x : me = 0 <;> by_cases y : there = 0 <;> by_cases z : owner = me <;> simp_all
    walk
    exact ⟨_, .single .returnFromFunction⟩
  rw [ite_eq_right a]
  obtain ⟨x, y, z⟩ : me ≠ 0 ∧ there ≠ 0 ∧ owner = me := by simpa [not_or] using a
  -- As far as the first loop.
  have first : friendAt 0 = 0 := by unfold friendAt; rfl
  refine Reaches.trans (b := inEvery store me id owner member message there title url count count.toNat 0) ?_ ?_
  · unfold foundFunction inEvery given only
    rw [first, ← shl_total small]
    walk
    refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
    · simp [x, y, z]
    walk
    exact ⟨_, .single .loop⟩
  by_cases b : ∃ j < count.toNat, ¬ isFriend store.wasm.mem j
  · rw [ite_eq_left b]
    exact every_stops store me id owner member message there title url count _ room small _ 0 (Nat.zero_add _) (by obtain ⟨j, h⟩ := b; exact ⟨j, by omega, h⟩)
  rw [ite_eq_right b]
  refine Reaches.trans (every_goes_on store me id owner member message there title url count _ room small _ 0 (Nat.zero_add _) fun j _ l => by_contra fun no_ => b ⟨j, l, no_⟩) ?_
  by_cases c : member = 0
  · rw [ite_eq_left c]
    unfold afterEvery given only
    walk
    yes
    walk
    exact ⟨_, .single .returnFromFunction⟩
  rw [ite_eq_right c]
  refine Reaches.trans (b := inFor store me id owner member message there title url count count.toNat 0) ?_
    (for_writes store me id owner member message there title url count _ room small _ 0 (Nat.zero_add _))
  unfold afterEvery inFor given
  rw [first, show shareAt 0 = 1024 by unfold shareAt; rfl]
  walk
  no
  walk
  exact ⟨_, .single .loop⟩

theorem found_leaves {α : Type} {instance_ : ModuleInstance α} (h : instance_.module = program) (store : Store α)
    (me id owner : UInt64) (member message there title url count : UInt32) (room : 1 ≤ store.mem.pages) (small : count.toNat ≤ 50) :
    Leaves instance_ 0 store [.i32 count, .i32 url, .i32 title, .i64 owner, .i32 there, .i32 message, .i64 id, .i32 member, .i64 me]
      (results (decision store.mem me member id message there owner title url count.toNat).1)
      (decision store.mem me member id message there owner title url count.toNat).2 :=
  leaves_of_reaches (by simp [initConfig, h, program, foundFunction, Function.toLocals, Function.numParams]; exact ⟨rfl, rfl⟩)
    (found_ends ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩ me id owner member message there title url count room small)

end Core.Share
