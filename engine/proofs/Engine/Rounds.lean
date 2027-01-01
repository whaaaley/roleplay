import Engine.Knows

/-! The loops: each round leads to the next one. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places Tree Line Reckon Went truth nothing back loop loopHead)

variable {α : Type} {base : MachineStore α} {g : Ground} {fs : List Reckon} {begins : List Nat} {n : Nat}

theorem loop_length (left item : Nat) (does : List Nat) : (loop left item does).length = 16 + does.length := by simp [loop]; omega

/-- What a round does stands behind its head. -/
theorem At.does {a left item : Nat} {does more : List Nat} (h : At g a (loop left item does ++ more)) : At g (a + 64) does ∧ At g (a + 4 * (16 + does.length)) more := by
  refine ⟨?_, by have := h.append.2; rwa [loop_length] at this⟩
  have := h.append.1
  unfold loop at this
  exact this.append.2

/-- The place a loop goes back to, from behind what it does. -/
theorem round_back {a next k : Nat} (is : next + 8 = a + 4 * k) (few : next + 8 < 2 ^ 32) : UInt32.ofNat (back k) + .ofNat (next + 8) = .ofNat a := by
  rw [back_is (by omega) few]; congr 1; omega

theorem somes_next (k : Knows base g fs begins n) {s : Now} {j : Junk} {p q : Places} {left item : Nat} {is : Tree} {w : Worth} (h : Roleplay.File.somes fs (n + 1) p left item is = some (w, q)) (b : Set_ g s p)
    (code : At g s.next (someCode begins left item is)) : Ends base (head base s j) (Comes g p.length s (s.next + 4 * (someCode begins left item is).length) s.top w q) := by
  have room := b.room
  have long := (b.fine.code code).1
  have all := code
  unfold someCode at code long ⊢
  obtain ⟨does, behind⟩ := code.does
  rw [List.length_append, loop_length] at long ⊢
  simp only [List.length_append, List.length_cons, List.length_nil, loopHead] at behind long ⊢
  simp only [Roleplay.File.somes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, one, h⟩ := h
  refine (round_goes base b one code.append.1).then base fun t j c => ?_
  cases r with
  | none =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have c : Rests g _ _ _ _ _ := c
    have next' := c.next
    simp only [List.length_append, List.length_cons, List.length_nil, loopHead] at next'
    refine (fixedOn (bits := 0) (c.set (by omega)) (by rw [next']; exact behind)).weaken base fun u d => ?_
    have d := c.comes d
    rw [next'] at d
    exact (congrArg (fun x => Comes g p.length s x s.top _ _ u) (by omega : _ = _)).mp d
  | some p1 =>
    have c : Rests g _ _ _ _ _ := c
    have next' := c.next
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p2⟩, two, h⟩ := h
    refine (k.tree two (c.set (by omega)) (by rw [next']; exact does.append.1)).then base fun u j d => ?_
    have d := c.comes d
    rw [next'] at d
    have more := does.append.2
    cases a with
    | text _ => simp at h
    | list _ => simp at h
    | number a =>
      simp only at h
      refine (unlessed base d (by omega) (goal := s.next) (more.append (one := [4, _])).1 (round_back (by unfold loopHead; omega) (by omega))).then base fun u j d => ?_
      have next' := d.next
      by_cases zero : a = 0
      · rw [ite_eq_left zero] at h next' d
        refine (k.somes h (d.set (by omega)) (by rw [next']; exact all)).weaken base fun v e => ?_
        have e := d.comes e
        rw [next'] at e
        refine (congrArg (fun x => Comes g p.length s x s.top _ _ v) (?_ : _ = _)).mp e
        unfold someCode
        rw [List.length_append, loop_length]
        simp only [List.length_append, List.length_cons, List.length_nil, loopHead]
      · rw [ite_eq_right zero] at h next' d
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have last := (more.append (one := [4, _])).2
        refine (fixedOn (bits := 1) (d.set (by omega)) (by rw [next']; exact (last.append (one := [0, 1, 0])).1)).then base fun v j e => ?_
        have e := d.comes e
        rw [next'] at e
        have top := e.gives.top; have small := e.gives.did.fine.topSmall; have frame := e.gives.did.frame; have many := e.many
        refine (jump_goes base e.gives.did.fine (by rw [e.gives.next]; exact (last.append (one := [0, 1, 0])).2) (goal := s.next + 4 * (16 + ((is.code begins).length + 7) + 3)) (by rw [e.gives.next, on_is]; congr 1; omega) v.top).weaken base fun x => ?_
        rintro ⟨next'', top', did⟩
        have all_ : Did g p.length s.top s x := e.gives.did.trans (did.names _) (by omega)
        refine ⟨⟨next'', by omega, all_, ?_⟩, did.held e.gives.did.fine (by omega) (by omega) e.held, many⟩
        rw [(did.between.within (low' := s.top) (high' := s.top + 8) (by omega) (by omega)).at64 (by omega)]
        exact e.gives.is.still (did.still e.gives.did.fine)

end Engine
