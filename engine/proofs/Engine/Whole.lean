import Engine.Filters
import Engine.Lines
import Engine.Values

/-! Every calculation, however deep: what the engine's steps give is what the calculation means. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places Tree Line Reckon Went truth nothing back loop loopHead)

variable {α : Type} {base : MachineStore α} {g : Ground} {fs : List Reckon} {begins : List Nat} {n : Nat}

theorem moved {s t : Now} {m a b place : Nat} {w : Worth} {p : Places} (is : a = b) (c : Comes g m s a place w p t) : Comes g m s b place w p t := is ▸ c

theorem tree_next (k : Knows base g fs begins n) (stood : Stood g fs begins) {s : Now} {j : Junk} {p q : Places} {t : Tree} {w : Worth} (h : Tree.worth fs (n + 1) p t = some (w, q)) (b : Set_ g s p)
    (code : At g s.next (t.code begins)) : Ends base (head base s j) (Comes g p.length s (s.next + 4 * (t.code begins).length) s.top w q) := by
  have room := b.room
  cases t with
  | fixed bits =>
    simp only [Tree.worth, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fixedOn b code
  | text letters =>
    simp only [Tree.worth, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine (text_goes base b.fine code).weaken base fun t d => ?_
    exact moved (by rw [Tree.code]; simp only [List.length_cons]; omega) (b.gives d (by omega) (le_refl _))
  | name place =>
    simp only [Tree.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, one, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact named base b one code
  | one how of =>
    simp only [Tree.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, c, two, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Tree.code] at code ⊢
    refine (k.tree one b code.append.1).then base fun t j c => ?_
    refine (oned base c (by omega) two code.append.2).weaken base fun u d => moved ?_ d
    simp only [List.length_append, List.length_singleton]; omega
  | part place of =>
    simp only [Tree.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, h⟩ := h
    cases a with
    | text _ => simp at h
    | number _ => simp at h
    | list items =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨c, two, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Tree.code] at code ⊢
      refine (k.tree one b code.append.1).then base fun t j c => ?_
      refine (parted base c (by omega) two code.append.2).weaken base fun u d => moved ?_ d
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | two how left right =>
    simp only [Tree.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, ⟨a', p2⟩, two, c, three, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Tree.code] at code ⊢
    refine (k.tree one b code.append.1.append.1).then base fun t j c => ?_
    refine (k.tree two (c.set (by omega)) (by rw [c.gives.next]; exact code.append.1.append.2)).then base fun u j d => ?_
    have next' := d.gives.next
    rw [c.many] at d
    have d' : Comes g p.length t u.next t.top a' p2 u := by rw [next']; exact d
    have last := code.append.2
    refine (twoed b.fine c d' (by omega) three (by rw [next', c.gives.next]; rw [List.length_append] at last; exact (congrArg (fun a => At g a _) (by omega : _ = _)).mp last)).weaken base fun v e => moved ?_ e
    rw [next', c.gives.next]
    simp only [List.length_append, twoCode]; omega
  | call function inputs => exact call_next k stood h b code
  | list items => exact list_next k h b code
  | bind place is then_ =>
    simp only [Tree.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, p2, two, h⟩ := h
    rw [Tree.code] at code ⊢
    refine (k.tree one b code.append.1).then base fun t j c => ?_
    have rest := code.append.2
    refine (putted base c (by omega) two (rest.append (one := [2, place])).1).then base fun u j d => ?_
    refine (k.tree h (d.set (by omega)) (by rw [d.next]; exact (rest.append (one := [2, place])).2)).weaken base fun v e => ?_
    have e := d.comes e
    rw [d.next] at e
    refine moved ?_ e
    simp only [List.length_append, List.length_cons]; omega
  | keep left item count of only is =>
    simp only [Tree.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, p2, two, p3, three, h⟩ := h
    have shape : (Tree.keep left item count of only is).code begins = of.code begins ++ ([2, left, 0, 0, 0, 2, count] ++ keepCode begins left item count only is) := by
      rw [Tree.code, keepCode]; simp only [List.append_assoc]
    rw [shape] at code ⊢
    refine (k.tree one b code.append.1).then base fun t j c => ?_
    have rest := code.append.2
    refine (putted base c (by omega) two (rest.append (one := [2, left])).1).then base fun u j d => ?_
    refine (fixedOn (bits := 0) (d.set (by omega)) (by rw [d.next]; exact ((rest.append (one := [2, left])).2.append (one := [0, 0, 0])).1)).then base fun u j e => ?_
    have e := d.comes e
    rw [d.next] at e
    refine (putted base e (by omega) three ((rest.append (one := [2, left, 0, 0, 0])).2.append (one := [2, count])).1).then base fun u j d => ?_
    have frame := d.did.frame; have many := d.many; have top := d.top
    refine (k.keeps (T := u.top) h d.did.fine rfl (by omega) d.held (by rw [AllStand]; trivial) (by rw [d.next]; exact (rest.append (one := [2, left, 0, 0, 0, 2, count])).2)).weaken base fun v e => ?_
    have e := d.comes e
    rw [d.next] at e
    refine moved ?_ e
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | sum left item of is =>
    simp only [Tree.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, p2, two, h⟩ := h
    have shape : (Tree.sum left item of is).code begins = of.code begins ++ ([2, left, 0, 0, 0] ++ sumCode begins left item is) := by
      rw [Tree.code, sumCode]; simp only [List.append_assoc]
    rw [shape] at code ⊢
    refine (k.tree one b code.append.1).then base fun t j c => ?_
    have rest := code.append.2
    refine (putted base c (by omega) two (rest.append (one := [2, left])).1).then base fun u j d => ?_
    have frame := d.did.frame; have many := d.many; have top := d.top; have bu := d.set (by omega)
    refine (fixedOn (bits := 0) bu (by rw [d.next]; exact ((rest.append (one := [2, left])).2.append (one := [0, 0, 0])).1)).then base fun v j e => ?_
    have topV := e.gives.top; have frameV := e.gives.did.frame; have nextV := e.gives.next
    refine (k.sums (T := u.top) h e.gives.did.fine topV (by omega) e.held (stands_number e.gives.is) (by rw [nextV, d.next]; exact (rest.append (one := [2, left, 0, 0, 0])).2)).weaken base fun x z => ?_
    have z := d.comes (e.then z (le_refl _))
    rw [nextV, d.next] at z
    refine moved ?_ z
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | some left item of is =>
    simp only [Tree.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, p2, two, h⟩ := h
    have shape : (Tree.some left item of is).code begins = of.code begins ++ ([2, left] ++ someCode begins left item is) := by
      rw [Tree.code, someCode]; simp only [List.append_assoc]
    rw [shape] at code ⊢
    refine (k.tree one b code.append.1).then base fun t j c => ?_
    have rest := code.append.2
    refine (putted base c (by omega) two (rest.append (one := [2, left])).1).then base fun u j d => ?_
    refine (k.somes h (d.set (by omega)) (by rw [d.next]; exact (rest.append (one := [2, left])).2)).weaken base fun v e => ?_
    have e := d.comes e
    rw [d.next] at e
    refine moved ?_ e
    simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- However deep it goes. -/
theorem knows (stood : Stood g fs begins) : ∀ n, Knows base g fs begins n
  | 0 => knows_nothing
  | n + 1 =>
    have k := knows stood n
    { tree := tree_next k stood, trees := trees_next k, func := func_next k, keeps := keeps_next k, alls := alls_next k, sums := sums_next k, somes := somes_next k, line := line_next k, lines := lines_next k }

end Engine
