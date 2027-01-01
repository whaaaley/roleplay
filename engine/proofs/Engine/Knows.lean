import Engine.Loops

/-! What is to be shown of every part of a calculation, for one depth of calls. Each depth follows from the one before it. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places Tree Line Reckon Went truth nothing back loop loopHead)

variable {α : Type} (base : MachineStore α) (g : Ground) (fs : List Reckon) (begins : List Nat)

/-- A line goes on behind itself, or it stands before the step that gives the answer. -/
def Lands (n : Nat) (s : Now) (next : Nat) : Went → Now → Prop
  | .on q, t => Rests g n s next q t
  | .answer w, t => At g t.next [7, n] ∧ t.top = s.top + 8 ∧ Did g n s.top s t ∧ Stands t.mem (g.area t) w (at64 t.mem s.top)

def keepCode (left item count : Nat) (only : List Tree) (is : Tree) : List Nat :=
  loop left item (Tree.onlyCode begins loopHead only ++ is.code begins ++ [1, count, 0, 1, 0, 14, 2, count, 3, back (loopHead + (Tree.onlyCode begins loopHead only).length + (is.code begins).length + 10)]) ++ [1, count, 8]

def sumCode (left item : Nat) (is : Tree) : List Nat := loop left item (is.code begins ++ [14, 3, back (loopHead + (is.code begins).length + 3)])

def someCode (left item : Nat) (is : Tree) : List Nat := loop left item (is.code begins ++ [4, back (loopHead + (is.code begins).length + 2), 0, 1, 0, 3, 12]) ++ [0, 0, 0]

structure Knows (n : Nat) : Prop where
  tree : ∀ {s : Now} {j : Junk} {p q : Places} {t : Tree} {w : Worth}, Tree.worth fs n p t = some (w, q) → Set_ g s p → At g s.next (t.code begins) →
    Ends base (head base s j) (Comes g p.length s (s.next + 4 * (t.code begins).length) s.top w q)
  trees : ∀ {s : Now} {j : Junk} {p q : Places} {ts : List Tree} {ws : List Worth}, Tree.worths fs n p ts = some (ws, q) → Set_ g s p → At g s.next (Tree.allCode begins ts) →
    Ends base (head base s j) (Row g p.length s (s.next + 4 * (Tree.allCode begins ts).length) ws q)
  func : ∀ {r : Reckon} {ws : List Worth} {w : Worth}, Reckon.worth fs n r ws = some w → ws.length = r.takes.length ∧ ws.length ≤ r.names ∧
    ∀ {t : Now} {j : Junk}, Fine g t → At g t.next (Line.allCode begins r.names r.lines) → t.top = t.frame + 8 * r.names + 8 → Held t.mem (g.area t) t.frame (begun ws r.names) →
      Ends base (head base t j) (Lands g r.names t 0 (.answer w))
  keeps : ∀ {s : Now} {j : Junk} {p q : Places} {left item count : Nat} {only : List Tree} {is : Tree} {kept : List Worth} {w : Worth} {T : Nat},
    Roleplay.File.keeps fs n p left item count only is kept = some (w, q) → Fine g s → s.top = T + 8 * kept.length → s.frame + 8 * p.length + 8 ≤ T → Held s.mem (g.area s) s.frame p →
    AllStand s.mem (g.area s) kept T → At g s.next (keepCode begins left item count only is) →
    Ends base (head base s j) (Comes g p.length s (s.next + 4 * (keepCode begins left item count only is).length) T w q)
  alls : ∀ {s : Now} {j : Junk} {p q : Places} {ts : List Tree} {ok : Bool} {start from_ : Nat}, Roleplay.File.alls fs n p ts = some (ok, q) → Set_ g s p → s.next = start + 4 * from_ →
    At g s.next (Tree.onlyCode begins from_ ts) →
    Ends base (head base s j) (Rests g p.length s (if ok then s.next + 4 * (Tree.onlyCode begins from_ ts).length else start) q)
  sums : ∀ {s : Now} {j : Junk} {p q : Places} {left item : Nat} {is : Tree} {so : UInt64} {w : Worth} {T : Nat},
    Roleplay.File.sums fs n p left item is so = some (w, q) → Fine g s → s.top = T + 8 → s.frame + 8 * p.length + 8 ≤ T → Held s.mem (g.area s) s.frame p → at64 s.mem T = so →
    At g s.next (sumCode begins left item is) → Ends base (head base s j) (Comes g p.length s (s.next + 4 * (sumCode begins left item is).length) T w q)
  somes : ∀ {s : Now} {j : Junk} {p q : Places} {left item : Nat} {is : Tree} {w : Worth}, Roleplay.File.somes fs n p left item is = some (w, q) → Set_ g s p →
    At g s.next (someCode begins left item is) → Ends base (head base s j) (Comes g p.length s (s.next + 4 * (someCode begins left item is).length) s.top w q)
  line : ∀ {s : Now} {j : Junk} {p : Places} {l : Line} {w : Went}, Line.worth fs n p l = some w → Set_ g s p → At g s.next (l.code begins p.length) →
    Ends base (head base s j) (Lands g p.length s (s.next + 4 * (l.code begins p.length).length) w)
  lines : ∀ {s : Now} {j : Junk} {p : Places} {ls : List Line} {w : Went}, Line.worths fs n p ls = some w → Set_ g s p → At g s.next (Line.allCode begins p.length ls) →
    Ends base (head base s j) (Lands g p.length s (s.next + 4 * (Line.allCode begins p.length ls).length) w)

variable {base} {g} {fs} {begins}

/-- With no depth left nothing comes of anything. -/
theorem knows_nothing : Knows base g fs begins 0 := by
  constructor <;> intros <;> rename_i h _ <;> first | (simp [Tree.worth, Tree.worths, Reckon.worth, Roleplay.File.keeps, Roleplay.File.alls, Roleplay.File.sums, Roleplay.File.somes, Line.worth, Line.worths] at *)

/-- What stands on the stack stays there. -/
theorem AllStand.stays {n level T : Nat} {s t : Now} {l : List Worth} (f : Fine g s) (d : Did g n level s t) (low : s.frame + 8 * n ≤ T) (high : T + 8 * l.length ≤ level) (few : level < 2 ^ 32)
    (h : AllStand s.mem (g.area s) l T) : AllStand t.mem (g.area t) l T :=
  AllStand.still (d.still f) (by omega) (d.between.within low high) h

/-- A fixed number, on top of what is there. -/
theorem fixedOn {s : Now} {j : Junk} {p : Places} {bits : Nat} (b : Set_ g s p) (code : At g s.next (0 :: Roleplay.File.wide bits)) :
    Ends base (head base s j) (Comes g p.length s (s.next + 12) s.top (.number (.ofNat bits)) p) := by
  have := b.room
  exact (fixed_goes base b.fine code).weaken base fun t d => b.gives d (by omega) (le_refl _)

/-- Two values become one. -/
theorem twoed {n : Nat} {s t u : Now} {j : Junk} {p q : Places} {next how : Nat} {a b w : Worth} (f : Fine g s) (c : Comes g n s next s.top a p t) (d : Comes g n t u.next t.top b q u)
    (room : s.frame + 8 * n + 8 ≤ s.top) (is : Roleplay.File.two how a b = some w) (code : At g u.next (twoCode how)) :
    Ends base (head base u j) (Comes g n s (u.next + 4 * (twoCode how).length) s.top w q) := by
  have top := c.gives.top; have frame := c.gives.did.frame; have top' := d.gives.top; have frame' := d.gives.did.frame; have small := c.gives.did.fine.topSmall; have many := d.many
  have e : u.top - 16 = s.top := by omega
  have e' : u.top - 8 = t.top := by omega
  have first : Stands u.mem (g.area u) a (at64 u.mem s.top) := by
    rw [(d.gives.did.between.within (low' := s.top) (high' := s.top + 8) (by omega) (by omega)).at64 (by omega)]
    exact c.gives.is.still (d.gives.did.still c.gives.did.fine)
  refine (two_goes base d.gives.did.fine (by omega) is code (by rw [e]; exact first) (by rw [e']; exact d.gives.is)).weaken base fun v h => ?_
  rw [e] at h
  have set_ := d.set (by omega)
  exact c.then (d.then (many ▸ set_.gives h (by omega) (by omega)) (by omega)) (le_refl _)

end Engine
