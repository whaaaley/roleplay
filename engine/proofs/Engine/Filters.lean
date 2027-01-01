import Engine.Keeps

/-! The loop that keeps what fits and makes something of each. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places Tree Line Reckon Went truth nothing back loop loopHead)

variable {α : Type} {base : MachineStore α} {g : Ground} {fs : List Reckon} {begins : List Nat} {n : Nat}

/-- One more was kept, and it goes back to where the loop begins. -/
theorem counts {s : Now} {j : Junk} {p q : Places} {count by_ goal : Nat} {c : UInt64} (b : Set_ g s p) (is : p.worth count = some (.number c)) (did : p.put count (.number (c + 1)) = some q)
    (code : At g s.next [1, count, 0, 1, 0, 14, 2, count, 3, by_]) (to_ : UInt32.ofNat by_ + .ofNat (s.next + 40) = .ofNat goal) : Ends base (head base s j) (Rests g p.length s goal q) := by
  have room := b.room
  refine (named base b is (code.append (one := [1, count])).1).then base fun t j c1 => ?_
  have top := c1.gives.top; have frame := c1.gives.did.frame; have next' := c1.gives.next
  refine (fixedOn (bits := 1) (c1.set (by omega)) (by rw [next']; exact ((code.append (one := [1, count])).2.append (one := [0, 1, 0])).1)).then base fun u j d => ?_
  have nextU := d.gives.next
  have d' : Comes g p.length t u.next t.top (.number (.ofNat 1)) p u := by rw [nextU]; exact d
  refine (twoed b.fine c1 d' (by omega) (how := 14) (w := .number (c + 1)) rfl (by rw [nextU, next']; exact ((code.append (one := [1, count, 0, 1, 0])).2.append (one := [14])).1)).then base fun v j e => ?_
  refine (putted base e (by omega) did (by rw [nextU, next']; exact ((code.append (one := [1, count, 0, 1, 0, 14])).2.append (one := [2, count])).1)).then base fun v j e => ?_
  refine jumped base e (by omega) (by rw [nextU, next']; exact (code.append (one := [1, count, 0, 1, 0, 14, 2, count])).2) ?_
  rw [nextU, next']
  exact to_

theorem keeps_next (k : Knows base g fs begins n) {s : Now} {j : Junk} {p q : Places} {left item count : Nat} {only : List Tree} {is : Tree} {kept : List Worth} {w : Worth} {T : Nat}
    (h : Roleplay.File.keeps fs (n + 1) p left item count only is kept = some (w, q)) (f : Fine g s) (top : s.top = T + 8 * kept.length) (room : s.frame + 8 * p.length + 8 ≤ T)
    (held : Held s.mem (g.area s) s.frame p) (stand : AllStand s.mem (g.area s) kept T) (code : At g s.next (keepCode begins left item count only is)) :
    Ends base (head base s j) (Comes g p.length s (s.next + 4 * (keepCode begins left item count only is).length) T w q) := by
  have b : Set_ g s p := ⟨f, by omega, held⟩
  have all := code
  have long := (f.code code).1
  have small := f.topSmall
  have sixteen : loopHead = 16 := rfl
  have total : (keepCode begins left item count only is).length = 16 + ((Tree.onlyCode begins loopHead only).length + (is.code begins).length + 10) + 3 := by
    unfold keepCode; rw [List.length_append, loop_length]; simp only [List.length_append, List.length_cons, List.length_nil]
  rw [total] at long ⊢
  unfold keepCode at code
  obtain ⟨does, behind⟩ := code.does
  simp only [List.length_append, List.length_cons, List.length_nil] at behind
  simp only [Roleplay.File.keeps, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, one, h⟩ := h
  refine (round_goes base b one code.append.1).then base fun t j c => ?_
  cases r with
  | none =>
    have c : Rests g _ _ _ _ _ := c
    have next' := c.next
    simp only [List.length_append, List.length_cons, List.length_nil] at next'
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨v, is', h⟩ := h
    cases v with
    | text _ => simp at h
    | list _ => simp at h
    | number m =>
      simp only at h
      split at h
      · rename_i many
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine (named base (c.set (by omega)) is' (by rw [next']; exact (behind.append (one := [1, count])).1)).then base fun u j d => ?_
        have d := c.comes d
        rw [next'] at d
        have topU := d.gives.top; have frameU := d.gives.did.frame; have smallU := d.gives.did.fine.topSmall
        have e : u.top - 8 - 8 * kept.length = T := by omega
        have e' : u.top - 8 = s.top := by omega
        refine (list_goes base (items := kept) d.gives.did.fine (by rw [d.gives.next]; exact (behind.append (one := [1, count])).2) (by omega) (by rw [e']; exact (stands_number d.gives.is).trans many)
          (by rw [e]; exact stand.stays f d.gives.did (by omega) (by omega) (by omega))).weaken base fun v l => ?_
        rw [e] at l
        exact ⟨⟨by rw [l.next, d.gives.next]; omega, l.top, (d.gives.did.weak (by omega)).trans (l.did.names _) (le_refl _), l.is⟩, l.did.held d.gives.did.fine (by omega) (by omega) d.held, c.many⟩
      · cases h
  | some p1 =>
    have c : Rests g _ _ _ _ _ := c
    have next' := c.next
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨ok, p2⟩, two, h⟩ := h
    have onlyAt := does.append.1.append
    refine (k.alls two (start := s.next) (from_ := loopHead) (c.set (by omega)) (by rw [next']; rfl) (by rw [next']; exact onlyAt.1)).then base fun u j d => ?_
    have d := c.rests d
    have topU := d.top; have frameU := d.did.frame; have manyU := d.many; have nextU := d.next
    cases ok with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h nextU
      refine (k.keeps (T := T) h d.did.fine (by omega) (by omega) d.held (stand.stays f d.did (by omega) (by omega) (by omega)) (by rw [nextU]; exact all)).weaken base fun v e => ?_
      rw [manyU, nextU, total] at e
      exact ⟨⟨e.gives.next, e.gives.top, (d.did.weak (by omega)).trans e.gives.did (le_refl _), e.gives.is⟩, e.held, e.many⟩
    | true =>
      simp only [ite_true] at h nextU
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨a, p3⟩, three, h⟩ := h
      simp only at h
      obtain ⟨v, is', h⟩ := h
      refine (k.tree three (d.set (by omega)) (by rw [nextU, next']; exact onlyAt.2)).then base fun u j d1 => ?_
      have d1 := d.comes d1
      rw [nextU, next'] at d1
      have top1 := d1.gives.top; have frame1 := d1.gives.did.frame; have many1 := d1.many; have small1 := d1.gives.did.fine.topSmall; have next1 := d1.gives.next
      cases v with
      | text _ => simp at h
      | list _ => simp at h
      | number m =>
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨p4, four, h⟩ := h
        have bu := d1.set (by omega)
        have rest := does.append.2
        rw [List.length_append] at rest
        refine (counts (goal := s.next) bu is' four (by rw [next1]; exact (congrArg (fun a => At g a _) (by omega : _ = _)).mp rest)
          (round_back (next := u.next + 32) (by omega) (by omega))).then base fun x j e => ?_
        have topX := e.top; have frameX := e.did.frame; have manyX := e.many; have nextX := e.next
        have didX : Did g p.length T s x := (d1.gives.did.weak (by omega)).trans (many1 ▸ e.did) (by omega)
        have stands : AllStand x.mem (g.area x) (kept ++ [a]) T := by
          refine AllStand.append ((stand.stays f d1.gives.did (by omega) (by omega) (by omega)).stays d1.gives.did.fine e.did (by omega) (by omega) (by omega)) ?_
          rw [AllStand, AllStand, ← top, below e.did (by omega) (by omega) (by omega)]
          exact ⟨d1.gives.is.still (e.did.still d1.gives.did.fine), trivial⟩
        refine (k.keeps (T := T) h e.did.fine (by rw [List.length_append, List.length_singleton]; omega) (by omega) e.held stands (by rw [nextX]; exact all)).weaken base fun y z => ?_
        rw [manyX, many1, nextX, total] at z
        exact ⟨⟨z.gives.next, z.gives.top, didX.trans z.gives.did (le_refl _), z.gives.is⟩, z.held, z.many⟩

end Engine
