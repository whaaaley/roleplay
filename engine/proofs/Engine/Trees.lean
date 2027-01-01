import Engine.Calling

/-! The steps of a whole calculation give what the calculation means. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places Tree Line Reckon Went truth nothing back loop loopHead)

variable {α : Type} (base : MachineStore α)

/-- What the value of a calculation leaves behind: itself on the stack, and the names as they are by then. -/
structure Comes (g : Ground) (n : Nat) (s : Now) (next : Nat) (w : Worth) (p : Places) (t : Now) : Prop where
  gives : Gives g n s next s.top w t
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

theorem Comes.set {g : Ground} {n : Nat} {s t : Now} {next : Nat} {w : Worth} {p q : Places} (b : Set_ g s p) (c : Comes g n s next w q t) (same : p.length = n) : Set_ g t q := by
  have := b.room
  exact ⟨c.gives.did.fine, by rw [c.many, c.gives.top, c.gives.did.frame]; omega, c.held⟩

/-- A step that leaves the names alone, behind something that may have changed them. -/
theorem Comes.after {g : Ground} {n : Nat} {s t u : Now} {next next' place : Nat} {w v : Worth} {p q : Places} (b : Set_ g s p) (c : Comes g n s next w q t) (same : p.length = n)
    (d : Gives g 0 t next' place v u) (at_ : place = s.top) : Comes g n s next' v q u := by
  subst at_
  have := b.room; have := b.fine.topSmall
  exact ⟨⟨d.next, d.top, c.gives.did.trans (d.did.names n) (le_refl _), d.is⟩, d.did.held c.gives.did.fine (by rw [c.gives.did.frame, c.many]; omega) (by omega) c.held, c.many⟩

theorem Comes.start {g : Ground} {s t : Now} {next : Nat} {w : Worth} {p : Places} (b : Set_ g s p) (d : Gives g 0 s next s.top w t) : Comes g p.length s next w p t := by
  have := b.room; have := b.fine.topSmall
  exact ⟨⟨d.next, d.top, d.did.names _, d.is⟩, d.did.held b.fine (by omega) (by omega) b.held, rfl⟩

end Engine
