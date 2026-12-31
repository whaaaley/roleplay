import Core.Machine
import Core.Share.Program
import Core.Share.Memory

/-! What the machine does with `found`, for every input and every memory: the two loops, step by step. -/

namespace Core.Share
open Wasm Wasm.SmallStep

/-- Where friend `i` and share `i` stand in the memory. -/
def friendAt (i : Nat) : UInt32 := .ofNat (16 * i)
def shareAt (i : Nat) : UInt32 := .ofNat (1024 + 32 * i)

theorem friendAt_toNat {i : Nat} (h : i ≤ 50) : (friendAt i).toNat = 16 * i := by simp [friendAt]; omega
theorem shareAt_toNat {i : Nat} (h : i ≤ 50) : (shareAt i).toNat = 1024 + 32 * i := by simp [shareAt]; omega

theorem friendAt_next {i : Nat} (h : i < 50) : 16 + friendAt i = friendAt (i + 1) := by
  apply UInt32.toNat_inj.mp; rw [UInt32.toNat_add, friendAt_toNat h.le, friendAt_toNat h]; simp; omega
theorem shareAt_next {i : Nat} (h : i < 50) : 32 + shareAt i = shareAt (i + 1) := by
  apply UInt32.toNat_inj.mp; rw [UInt32.toNat_add, shareAt_toNat h.le, shareAt_toNat h]; simp; omega

theorem friendAt_lt {i n : Nat} (hi : i ≤ 50) (hn : n ≤ 50) : friendAt i < friendAt n ↔ i < n := by
  rw [UInt32.lt_iff_toNat_lt, friendAt_toNat hi, friendAt_toNat hn]; omega

/-- Whether the hook found a friendship for friend `i`. -/
def isFriend (m : Mem) (i : Nat) : Prop := m.read32 (friendAt i + 8) ≠ 0

/-- The memory once share `i` is written. -/
def writeOne (me id : UInt64) (message : UInt32) (m : Mem) (i : Nat) : Mem :=
  let named := (m.write64 (shareAt i + 0) id).write64 (shareAt i + 8) me
  (named.write64 (shareAt i + 16) (named.read64 (friendAt i + 0))).write32 (shareAt i + 24) message

/-- The memory once `n` shares are written, from share `i` on. -/
def writeAll (me id : UInt64) (message : UInt32) (m : Mem) (i : Nat) : Nat → Mem
  | 0 => m
  | n + 1 => writeAll me id message (writeOne me id message m i) (i + 1) n

theorem writeOne_pages {me id : UInt64} {message : UInt32} {m : Mem} {i : Nat} : (writeOne me id message m i).pages = m.pages := rfl

/-- The nine parameters of `found`. -/
def given (me : UInt64) (member : UInt32) (id : UInt64) (message there : UInt32) (owner : UInt64) (title url count : UInt32) : List Value :=
  [.i64 me, .i32 member, .i64 id, .i32 message, .i32 there, .i64 owner, .i32 title, .i32 url, .i32 count]

def withMem {α : Type} (store : MachineStore α) (m : Mem) : MachineStore α := { store with wasm := { store.wasm with mem := m } }

theorem Reaches.trans {α : Type} {a b c : Config α} : Reaches a b → Reaches b c → Reaches a c
  | ⟨_, one⟩, ⟨_, two⟩ => ⟨_, one.trans two⟩

macro "walk" : tactic => `(tactic| repeat (first
  | refine Reaches.head Step.const ?_ | refine Reaches.head Step.constI64 ?_ | refine Reaches.head (Step.localGet rfl) ?_
  | refine Reaches.head (Step.localSet rfl) ?_ | refine Reaches.head Step.add ?_ | refine Reaches.head Step.shl ?_
  | refine Reaches.head Step.or ?_ | refine Reaches.head (Step.eqz rfl) ?_ | refine Reaches.head (Step.eqzI64 rfl) ?_
  | refine Reaches.head (Step.neI64 rfl) ?_ | refine Reaches.head (Step.ltU rfl) ?_ | refine Reaches.head (Step.exitControl rfl) ?_))

/-- An `if` whose condition is known. -/
macro "yes" : tactic => `(tactic| (refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_; · simp [*]; done))
macro "no" : tactic => `(tactic| (refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_; · simp [*]; done))

variable {α : Type} (store : MachineStore α) (me id owner : UInt64) (member message there title url count : UInt32) (total : Nat)

/-! `walk` stops where these begin. -/
attribute [local irreducible] everyBody afterEvery forBody ending friendAt shareAt

/-- In the first loop, at friend `i`. -/
def inEvery (i : Nat) : Config α :=
  ⟨.running ⟨⟨given me member id message there owner title url count, [.i32 (friendAt i), .i32 (friendAt total), .i32 0], []⟩, everyBody, 3, [],
    [⟨.loop, 0, 0, everyBody, afterEvery, []⟩], []⟩, store⟩

theorem every_goes_on (room : 1 ≤ store.wasm.mem.pages) (small : total ≤ 50) (n i : Nat) (hi : i + n = total)
    (all : ∀ j, i ≤ j → j < total → isFriend store.wasm.mem j) :
    Reaches (inEvery store me id owner member message there title url count total i)
      ⟨.running ⟨⟨given me member id message there owner title url count, [.i32 (friendAt total), .i32 (friendAt total), .i32 0], []⟩, afterEvery, 3, [], [], []⟩, store⟩ := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = total := by omega
    have : ¬ friendAt i < friendAt i := by rw [friendAt_lt small small]; omega
    unfold inEvery everyBody given
    walk
    no
    walk
    exact ⟨_, .refl _⟩
  | succ n ih =>
    have less : friendAt i < friendAt total := by rw [friendAt_lt (by omega) small]; omega
    have yes_ : store.wasm.mem.read32 (friendAt i + 8) ≠ 0 := all i le_rfl (by omega)
    refine Reaches.trans ?_ (ih (i + 1) (by omega) fun j h => all j (by omega))
    unfold inEvery given
    rw [← friendAt_next (by omega)]
    unfold everyBody
    walk
    yes
    walk
    refine Reaches.head (Step.load32 rfl (by rw [friendAt_toNat (by omega)]; simp; omega)) ?_
    walk
    no
    walk
    exact ⟨_, .single (.br rfl)⟩

/-- One friend who is none ends it. -/
theorem every_stops (room : 1 ≤ store.wasm.mem.pages) (small : total ≤ 50) (n i : Nat) (hi : i + n = total)
    (one : ∃ j, i ≤ j ∧ j < total ∧ ¬ isFriend store.wasm.mem j) :
    Reaches (inEvery store me id owner member message there title url count total i) ⟨.done [.i32 0, .i32 0, .i32 1], store⟩ := by
  induction n generalizing i with
  | zero => obtain ⟨j, h⟩ := one; omega
  | succ n ih =>
    have less : friendAt i < friendAt total := by rw [friendAt_lt (by omega) small]; omega
    have bound : (friendAt i).toNat + (8 : UInt32).toNat + 4 ≤ store.wasm.mem.pages * 65536 := by rw [friendAt_toNat (by omega)]; simp; omega
    by_cases here : store.wasm.mem.read32 (friendAt i + 8) = 0
    · unfold inEvery given everyBody
      walk
      yes
      walk
      refine Reaches.head (Step.load32 rfl bound) ?_
      walk
      yes
      unfold only
      walk
      exact ⟨_, .single .returnFromFunction⟩
    · obtain ⟨j, h, l, no_⟩ := one
      have : j ≠ i := by rintro rfl; exact no_ here
      refine Reaches.trans ?_ (ih (i + 1) (by omega) ⟨j, by omega, l, no_⟩)
      unfold inEvery given
      rw [← friendAt_next (by omega)]
      unfold everyBody
      walk
      yes
      walk
      refine Reaches.head (Step.load32 rfl bound) ?_
      walk
      no
      walk
      exact ⟨_, .single (.br rfl)⟩

/-- In the second loop, at friend `i`. -/
def inFor (i : Nat) : Config α :=
  ⟨.running ⟨⟨given me member id message there owner title url count, [.i32 (friendAt i), .i32 (friendAt total), .i32 (shareAt i)], []⟩, forBody, 3, [],
    [⟨.loop, 0, 0, forBody, ending, []⟩], []⟩, store⟩

theorem for_writes (room : 1 ≤ store.wasm.mem.pages) (small : total ≤ 50) (n i : Nat) (hi : i + n = total) :
    Reaches (inFor store me id owner member message there title url count total i)
      ⟨.done [.i32 url, .i32 title, .i32 3], withMem store (writeAll me id message store.wasm.mem i n)⟩ := by
  induction n generalizing i store with
  | zero =>
    obtain rfl : i = total := by omega
    have : ¬ friendAt i < friendAt i := by rw [friendAt_lt small small]; omega
    unfold inFor forBody given
    walk
    no
    walk
    unfold ending
    walk
    exact ⟨_, .single .finish⟩
  | succ n ih =>
    have less : friendAt i < friendAt total := by rw [friendAt_lt (by omega) small]; omega
    have f := friendAt_toNat (i := i) (by omega)
    have s := shareAt_toNat (i := i) (by omega)
    have fits (offset : UInt32) (size : Nat) (h : offset.toNat + size ≤ 32) : (shareAt i).toNat + offset.toNat + size ≤ store.wasm.mem.pages * 65536 := by omega
    have fits' : (friendAt i).toNat + (0 : UInt32).toNat + 8 ≤ store.wasm.mem.pages * 65536 := by rw [f]; show 16 * i + 0 + 8 ≤ _; omega
    refine Reaches.trans ?_ (ih (withMem store (writeOne me id message store.wasm.mem i)) room (i + 1) (by omega))
    unfold inFor given
    rw [← friendAt_next (by omega), ← shareAt_next (by omega)]
    unfold forBody
    walk
    yes
    walk
    refine Reaches.head (Step.store64 rfl (fits 0 8 (by decide))) ?_
    walk
    refine Reaches.head (Step.store64 rfl (fits 8 8 (by decide))) ?_
    walk
    refine Reaches.head (Step.load64 rfl fits') ?_
    refine Reaches.head (Step.store64 rfl (fits 16 8 (by decide))) ?_
    walk
    refine Reaches.head (Step.store32 rfl (fits 24 4 (by decide))) ?_
    walk
    exact ⟨_, .single (.br rfl)⟩

/-! What stands in the memory afterwards. -/

theorem writeOne_bytes {m : Mem} {i a : Nat} (h : i < 50) (out : a < 1024 + 32 * i ∨ 1024 + 32 * (i + 1) ≤ a) :
    (writeOne me id message m i).bytes a = m.bytes a := by
  have at_ (offset : UInt32) (small : offset.toNat ≤ 24) : (shareAt i + offset).toNat = 1024 + 32 * i + offset.toNat := by
    rw [UInt32.toNat_add, shareAt_toNat h.le]; omega
  have a0 := at_ 0 (by decide); have a8 := at_ 8 (by decide); have a16 := at_ 16 (by decide); have a24 := at_ 24 (by decide)
  have n0 : (0 : UInt32).toNat = 0 := rfl; have n8 : (8 : UInt32).toNat = 8 := rfl; have n16 : (16 : UInt32).toNat = 16 := rfl; have n24 : (24 : UInt32).toNat = 24 := rfl
  unfold writeOne
  rw [write32_bytes (by omega), write64_bytes (by omega), write64_bytes (by omega), write64_bytes (by omega)]

theorem writeAll_bytes {m : Mem} {n i a : Nat} (h : i + n ≤ 50) (out : a < 1024 + 32 * i ∨ 1024 + 32 * (i + n) ≤ a) :
    (writeAll me id message m i n).bytes a = m.bytes a := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih => rw [writeAll, ih (by omega) (by omega), writeOne_bytes _ _ _ (by omega) (by omega)]

/-- Share `j`, as the hooks read it: the bookmark, the sender, the receiver and the message. -/
def shareIn (m : Mem) (j : Nat) : UInt64 × UInt64 × UInt64 × UInt32 :=
  (m.read64 (shareAt j + 0), m.read64 (shareAt j + 8), m.read64 (shareAt j + 16), m.read32 (shareAt j + 24))

/-- Friend `j`, as the hooks wrote it. -/
def friendIn (m : Mem) (j : Nat) : UInt64 := m.read64 (friendAt j + 0)

theorem shareIn_congr {m n : Mem} {j : Nat} (h : j < 50) (same : ∀ a, 1024 + 32 * j ≤ a → a < 1024 + 32 * (j + 1) → m.bytes a = n.bytes a) : shareIn m j = shareIn n j := by
  have at_ (offset : UInt32) (small : offset.toNat ≤ 24) : (shareAt j + offset).toNat = 1024 + 32 * j + offset.toNat := by
    rw [UInt32.toNat_add, shareAt_toNat h.le]; omega
  have a0 := at_ 0 (by decide); have a8 := at_ 8 (by decide); have a16 := at_ 16 (by decide); have a24 := at_ 24 (by decide)
  have n0 : (0 : UInt32).toNat = 0 := rfl; have n8 : (8 : UInt32).toNat = 8 := rfl; have n16 : (16 : UInt32).toNat = 16 := rfl; have n24 : (24 : UInt32).toNat = 24 := rfl
  unfold shareIn
  rw [read64_congr (n := n) fun k _ => same _ (by omega) (by omega), read64_congr (n := n) (a := shareAt j + 8) fun k _ => same _ (by omega) (by omega),
    read64_congr (n := n) (a := shareAt j + 16) fun k _ => same _ (by omega) (by omega), read32_congr (n := n) fun k _ => same _ (by omega) (by omega)]

theorem friendIn_congr {m n : Mem} {j : Nat} (h : j < 50) (same : ∀ a, a < 1024 → m.bytes a = n.bytes a) : friendIn m j = friendIn n j := by
  have : (friendAt j + 0).toNat = 16 * j := by rw [UInt32.add_zero, friendAt_toNat h.le]
  exact read64_congr fun k _ => same _ (by omega)

theorem writeOne_share {m : Mem} {i : Nat} (h : i < 50) : shareIn (writeOne me id message m i) i = (id, me, friendIn m i, message) := by
  have at_ (offset : UInt32) (small : offset.toNat ≤ 24) : (shareAt i + offset).toNat = 1024 + 32 * i + offset.toNat := by
    rw [UInt32.toNat_add, shareAt_toNat h.le]; omega
  have a0 := at_ 0 (by decide); have a8 := at_ 8 (by decide); have a16 := at_ 16 (by decide); have a24 := at_ 24 (by decide)
  have n0 : (0 : UInt32).toNat = 0 := rfl; have n8 : (8 : UInt32).toNat = 8 := rfl; have n16 : (16 : UInt32).toNat = 16 := rfl; have n24 : (24 : UInt32).toNat = 24 := rfl
  have before : friendIn ((m.write64 (shareAt i + 0) id).write64 (shareAt i + 8) me) i = friendIn m i :=
    friendIn_congr h fun a _ => by rw [write64_bytes (by omega), write64_bytes (by omega)]
  unfold friendIn at before
  unfold shareIn writeOne
  simp only [before, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, read32_write32 ..⟩
  · rw [read64_congr fun k _ => (write32_bytes (by omega)).trans ((write64_bytes (by omega)).trans (write64_bytes (by omega))), read64_write64]
  · rw [read64_congr fun k _ => (write32_bytes (by omega)).trans (write64_bytes (by omega)), read64_write64]
  · rw [read64_congr fun k _ => write32_bytes (by omega), read64_write64]; rfl

theorem writeAll_share {m : Mem} {n i j : Nat} (h : i + n ≤ 50) (from_ : i ≤ j) (upto : j < i + n) :
    shareIn (writeAll me id message m i n) j = (id, me, friendIn m j, message) := by
  induction n generalizing i m with
  | zero => omega
  | succ n ih =>
    rw [writeAll]
    by_cases here : j = i
    · subst here
      rw [shareIn_congr (by omega) fun a _ _ => writeAll_bytes _ _ _ (by omega) (by omega), writeOne_share _ _ _ (by omega)]
    · rw [ih (by omega) (by omega) (by omega), friendIn_congr (by omega) fun a _ => writeOne_bytes _ _ _ (by omega) (by omega)]

end Core.Share
