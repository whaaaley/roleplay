import Engine.Trees

/-! One round of a loop, as the calculation says it. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places truth nothing back loop)

variable {α : Type} (base : MachineStore α)

theorem back_is {k a : Nat} (h : 4 * k ≤ a) (few : a < 2 ^ 32) : UInt32.ofNat (back k) + .ofNat a = .ofNat (a - 4 * k) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_ofNat', small32 few, small32 (by omega), back]
  omega

theorem on_is (k a : Nat) : UInt32.ofNat k + .ofNat a = .ofNat (a + k) := add_ofNat a k

theorem named {g : Ground} {s : Now} {j : Junk} {p : Places} {i : Nat} {w : Worth} (b : Set_ g s p) (is : p.worth i = some w) (code : At g s.next [1, i]) :
    Ends base (head base s j) (Comes g p.length s (s.next + 8) s.top w p) := by
  have := b.room
  exact (name_goes base b.fine code (by omega) b.held is).weaken base fun t d => b.gives d (by omega) (le_refl _)

theorem oned {g : Ground} {n : Nat} {s t : Now} {j : Junk} {p : Places} {next how : Nat} {a w : Worth} (c : Comes g n s next s.top a p t) (room : s.frame + 8 * n + 8 ≤ s.top)
    (is : Roleplay.File.one how a = some w) (code : At g next [how]) : Ends base (head base t j) (Comes g n s (next + 4) s.top w p) := by
  have b := c.set room
  have top := c.gives.top; have frame := c.gives.did.frame; have many := c.many
  have e : t.top - 8 = s.top := by omega
  refine (one_goes base c.gives.did.fine (by omega) is (c.gives.next ▸ code) (by rw [e]; exact c.gives.is)).weaken base fun u d => ?_
  rw [c.gives.next, e] at d
  exact c.then (many ▸ b.gives d (by omega) (by omega)) (le_refl _)

theorem parted {g : Ground} {n : Nat} {s t : Now} {j : Junk} {p : Places} {next i : Nat} {items : List Worth} {w : Worth} (c : Comes g n s next s.top (.list items) p t) (room : s.frame + 8 * n + 8 ≤ s.top)
    (is : items[i]? = some w) (code : At g next [11, i]) : Ends base (head base t j) (Comes g n s (next + 8) s.top w p) := by
  have b := c.set room
  have top := c.gives.top; have frame := c.gives.did.frame; have many := c.many
  have e : t.top - 8 = s.top := by omega
  refine (part_goes base c.gives.did.fine (by omega) (c.gives.next ▸ code) is (by rw [e]; exact c.gives.is)).weaken base fun u d => ?_
  rw [c.gives.next, e] at d
  exact c.then (many ▸ b.gives d (by omega) (by omega)) (le_refl _)

theorem putted {g : Ground} {n : Nat} {s t : Now} {j : Junk} {p q : Places} {next i : Nat} {w : Worth} (c : Comes g n s next s.top w p t) (room : s.frame + 8 * n + 8 ≤ s.top)
    (is : p.put i w = some q) (code : At g next [2, i]) : Ends base (head base t j) (Rests g n s (next + 8) q) := by
  have top := c.gives.top; have frame := c.gives.did.frame; have many := c.many
  have e : t.top - 8 = s.top := by omega
  refine (set_goes base c.gives.did.fine (c.gives.next ▸ code) (by omega) c.held (by rw [e]; exact c.gives.is) is s.top (by omega)).weaken base fun u => ?_
  rintro ⟨next', top', did, held⟩
  rw [many] at did
  exact ⟨by rw [next', c.gives.next], by omega, c.gives.did.trans did (le_refl _), held, by rw [put_length is, many]⟩

/-- On, or elsewhere when the value is zero. -/
theorem unlessed {g : Ground} {n : Nat} {s t : Now} {j : Junk} {p : Places} {next by_ goal : Nat} {a : UInt64} (c : Comes g n s next s.top (.number a) p t) (room : s.frame + 8 * n + 8 ≤ s.top)
    (code : At g next [4, by_]) (is : UInt32.ofNat by_ + .ofNat (next + 8) = .ofNat goal) : Ends base (head base t j) (Rests g n s (if a = 0 then goal else next + 8) p) := by
  have top := c.gives.top; have frame := c.gives.did.frame; have many := c.many; have small := c.gives.did.fine.topSmall
  have e : t.top - 8 = s.top := by omega
  have v : at64 t.mem (t.top - 8) = a := by rw [e]; exact stands_number c.gives.is
  refine (unless_goes base c.gives.did.fine (by omega) (c.gives.next ▸ code) (by rw [c.gives.next]; exact is) v s.top).weaken base fun u => ?_
  rintro ⟨next', top', did⟩
  rw [c.gives.next] at next'
  exact ⟨next', by omega, c.gives.did.trans (did.names n) (le_refl _), did.held c.gives.did.fine (by omega) (by omega) c.held, many⟩

theorem jumped {g : Ground} {n : Nat} {s t : Now} {j : Junk} {p : Places} {next by_ goal : Nat} (c : Rests g n s next p t) (room : s.frame + 8 * n + 8 ≤ s.top)
    (code : At g next [3, by_]) (is : UInt32.ofNat by_ + .ofNat (next + 8) = .ofNat goal) : Ends base (head base t j) (Rests g n s goal p) := by
  have top := c.top; have frame := c.did.frame; have many := c.many; have small := c.did.fine.topSmall
  refine (jump_goes base c.did.fine (c.next ▸ code) (by rw [c.next]; exact is) s.top).weaken base fun u => ?_
  rintro ⟨next', top', did⟩
  exact ⟨next', by omega, c.did.trans (did.names n) (le_refl _), did.held c.did.fine (by omega) (by omega) c.held, many⟩

/-- What comes after something that only changed names. -/
theorem Rests.comes {g : Ground} {n : Nat} {s t u : Now} {next next' : Nat} {w : Worth} {p q : Places} (c : Rests g n s next p t) (d : Comes g p.length t next' t.top w q u) : Comes g n s next' s.top w q u := by
  have h := d.gives
  rw [c.top, c.many] at h
  exact ⟨⟨h.next, h.top, c.did.trans h.did (le_refl _), h.is⟩, d.held, d.many.trans c.many⟩

theorem Rests.rests {g : Ground} {n : Nat} {s t u : Now} {next next' : Nat} {p q : Places} (c : Rests g n s next p t) (d : Rests g p.length t next' q u) : Rests g n s next' q u := by
  have h := d.did
  rw [c.top, c.many] at h
  exact ⟨d.next, d.top.trans c.top, c.did.trans h (le_refl _), d.held, d.many.trans c.many⟩

/-- Where a loop goes on: behind itself when no item is left, or where this round's item has its name. -/
def Turned (g : Ground) (n : Nat) (s : Now) (does : List Nat) : Option Places → Places → Now → Prop
  | none, p, t => Rests g n s (s.next + 4 * (16 + does.length)) p t
  | some q, _, t => Rests g n s (s.next + 64) q t

theorem round_goes {g : Ground} {s : Now} {j : Junk} {p : Places} {left item : Nat} {does : List Nat} {r : Option Places} (b : Set_ g s p) (is : p.round left item = some r)
    (code : At g s.next (loop left item does)) : Ends base (head base s j) (Turned g p.length s does r p) := by
  have room := b.room
  have long := b.fine.code code
  unfold loop at code long
  simp only [List.cons_append, List.nil_append, List.length_cons] at code long
  unfold Places.round at is
  cases held : p.worth left with
  | none => simp [held] at is
  | some w =>
    rw [held] at is
    have begins : ∀ {k : Nat}, Roleplay.File.one 10 w = some (.number (.ofNat k)) →
        Ends base (head base s j) (Rests g p.length s (if (UInt64.ofNat k) = 0 then s.next + 4 * (16 + does.length) else s.next + 20) p) := fun {k} h => by
      refine (named base b held (code.append (one := [1, left])).1).then base fun t j c => ?_
      refine (oned base c room h ((code.append (one := [1, left])).2.append (one := [10])).1).then base fun t j c => ?_
      exact unlessed base c room ((code.append (one := [1, left, 10])).2.append (one := [4, _])).1 (by rw [on_is]; congr 1; omega)
    match w, is with
    | .list [], is =>
      have : r = none := by simpa using is.symm
      subst this
      refine (begins (k := 0) rfl).weaken base fun t c => ?_
      simpa [Turned] using c
    | .list (x :: more), is =>
      have apart : left ≠ item := fun e => by simp [e] at is
      simp only [Option.bind_eq_bind, Option.bind_some, apart, ite_false] at is
      obtain ⟨p1, one, is⟩ := Option.bind_eq_some_iff.mp is
      obtain ⟨p2, two, is⟩ := Option.bind_eq_some_iff.mp is
      have : r = some p2 := (Option.some.inj is).symm
      subst this
      have few : (x :: more).length < 2 ^ 31 := by
        obtain ⟨_, _, lies, _⟩ := stands_list (b.held left _ held)
        have := b.fine.lies lies
        by_contra far
        omega
      have some_ : UInt64.ofNat (x :: more).length ≠ 0 := fun z => by
        have := congrArg UInt64.toNat z
        rw [UInt64.toNat_ofNat', List.length_cons, UInt64.toNat_zero] at this
        rw [List.length_cons] at few
        omega
      refine (begins (k := (x :: more).length) rfl).then base fun t j c => ?_
      rw [ite_eq_right some_] at c
      have bt := c.set room
      refine (named base bt held (by rw [c.next]; exact ((code.append (one := [1, left, 10, 4, _])).2.append (one := [1, left])).1)).then base fun u j d => ?_
      have d := c.comes d
      rw [c.next] at d
      refine (parted base d room (i := 0) rfl ((code.append (one := [1, left, 10, 4, _, 1, left])).2.append (one := [11, 0])).1).then base fun u j d => ?_
      refine (putted base d room one ((code.append (one := [1, left, 10, 4, _, 1, left, 11, 0])).2.append (one := [2, item])).1).then base fun u j d => ?_
      have still : p1.worth left = some (.list (x :: more)) := by
        rw [(put_is one).2, ← held]; simp [Places.worth, List.getElem?_set_ne (Ne.symm apart)]
      refine (named base (d.set room) still (by rw [d.next]; exact ((code.append (one := [1, left, 10, 4, _, 1, left, 11, 0, 2, item])).2.append (one := [1, left])).1)).then base fun v j e => ?_
      have e := d.comes e
      rw [d.next] at e
      refine (oned base e room (how := 12) (w := .list more) rfl ((code.append (one := [1, left, 10, 4, _, 1, left, 11, 0, 2, item, 1, left])).2.append (one := [12])).1).then base fun v j e => ?_
      exact putted base e room two ((code.append (one := [1, left, 10, 4, _, 1, left, 11, 0, 2, item, 1, left, 12])).2.append (one := [2, left])).1
    | .number _, is => simp at is
    | .text _, is => simp at is

end Engine
