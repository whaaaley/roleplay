import Engine.Calling

/-! The steps of a whole calculation give what the calculation means. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places Tree Line Reckon Went truth nothing back loop loopHead)

variable {α : Type} (base : MachineStore α)

/-- What a calculation leaves behind: its value at `place`, where the stack now ends, and the names as they are by then. -/
structure Comes (g : Ground) (n : Nat) (s : Now) (next place : Nat) (w : Worth) (p : Places) (t : Now) : Prop where
  gives : Gives g n s next place w t
  held : Held t.mem (g.area t) t.frame p
  many : p.length = n

/-- Only names may have changed. -/
structure Rests (g : Ground) (n : Nat) (s : Now) (next : Nat) (p : Places) (t : Now) : Prop where
  next : t.next = next
  top : t.top = s.top
  did : Did g n s.top s t
  held : Held t.mem (g.area t) t.frame p
  many : p.length = n

/-- The same for several values, one behind the other. -/
structure Row (g : Ground) (n : Nat) (s : Now) (next : Nat) (ws : List Worth) (p : Places) (t : Now) : Prop where
  next : t.next = next
  top : t.top = s.top + 8 * ws.length
  did : Did g n s.top s t
  all : AllStand t.mem (g.area t) ws s.top
  held : Held t.mem (g.area t) t.frame p
  many : p.length = n

/-- Everything is where it has to be before a calculation begins. -/
structure Set_ (g : Ground) (s : Now) (p : Places) : Prop where
  fine : Fine g s
  room : s.frame + 8 * p.length + 8 ≤ s.top
  held : Held s.mem (g.area s) s.frame p

/-- Each function stands in the file, with few enough names. -/
structure Stood (g : Ground) (fs : List Reckon) (begins : List Nat) : Prop where
  there : ∀ i r, fs[i]? = some r → At g (begins.getD i 0) (r.code begins)
  few : ∀ r ∈ fs, r.names ≤ 2 ^ 20

theorem Comes.set {g : Ground} {n : Nat} {s t : Now} {next place : Nat} {w : Worth} {p q : Places} (c : Comes g n s next place w q t) (room : s.frame + 8 * n + 8 ≤ place) : Set_ g t q :=
  ⟨c.gives.did.fine, by rw [c.many, c.gives.top, c.gives.did.frame]; omega, c.held⟩

theorem Rests.set {g : Ground} {n : Nat} {s t : Now} {next : Nat} {q : Places} (c : Rests g n s next q t) (room : s.frame + 8 * n + 8 ≤ s.top) : Set_ g t q :=
  ⟨c.did.fine, by rw [c.many, c.top, c.did.frame]; exact room, c.held⟩

/-- A step that leaves the names alone. -/
theorem Set_.gives {g : Ground} {s t : Now} {next place : Nat} {w : Worth} {p : Places} (b : Set_ g s p) (d : Gives g 0 s next place w t) (room : s.frame + 8 * p.length ≤ place) (near : place ≤ s.top) :
    Comes g p.length s next place w p t := by
  have := b.fine.topSmall
  exact ⟨⟨d.next, d.top, d.did.names _, d.is⟩, d.did.held b.fine room (by omega) b.held, rfl⟩

/-- One after the other. The second one may end further down the stack, and never above where the first one began. -/
theorem Comes.then {g : Ground} {n : Nat} {s t u : Now} {next next' place place' : Nat} {w v : Worth} {p q : Places} (c : Comes g n s next place w p t) (d : Comes g n t next' place' v q u) (h : place' ≤ place) :
    Comes g n s next' place' v q u :=
  ⟨⟨d.gives.next, d.gives.top, (c.gives.did.weak h).trans d.gives.did (le_refl _), d.gives.is⟩, d.held, d.many⟩

end Engine
