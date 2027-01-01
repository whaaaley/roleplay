import Engine.Rounds

/-! The loops that carry something on the stack from round to round: what was added up, or what was kept. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places Tree Line Reckon Went truth nothing back loop loopHead)

variable {α : Type} {base : MachineStore α} {g : Ground} {fs : List Reckon} {begins : List Nat} {n : Nat}

/-- Something further down the stack stayed, since only what is above it and the names changed. -/
theorem below {n level place : Nat} {s t : Now} (d : Did g n level s t) (low : s.frame + 8 * n ≤ place) (high : place + 8 ≤ level) (few : level < 2 ^ 32) : at64 t.mem place = at64 s.mem place :=
  (d.between.within low high).at64 (by omega)

theorem alls_next (k : Knows base g fs begins n) {s : Now} {j : Junk} {p q : Places} {ts : List Tree} {ok : Bool} {start from_ : Nat} (h : Roleplay.File.alls fs (n + 1) p ts = some (ok, q)) (b : Set_ g s p)
    (at_ : s.next = start + 4 * from_) (code : At g s.next (Tree.onlyCode begins from_ ts)) :
    Ends base (head base s j) (Rests g p.length s (if ok then s.next + 4 * (Tree.onlyCode begins from_ ts).length else start) q) := by
  have room := b.room
  cases ts with
  | nil =>
    simp only [Roleplay.File.alls, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .now base ⟨_, .refl _⟩ ⟨rfl, rfl, Did.refl b.fine _ _, b.held, rfl⟩
  | cons t more =>
    have long := (b.fine.code code).1
    simp only [Roleplay.File.alls, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, h⟩ := h
    simp only [Tree.onlyCode] at code long ⊢
    simp only [List.length_append, List.length_cons] at long ⊢
    refine (k.tree one b code.append.1).then base fun t' j c => ?_
    have rest := code.append.2
    cases a with
    | text _ => simp at h
    | list _ => simp at h
    | number a =>
      simp only at h
      refine (unlessed base c (by omega) (goal := start) (rest.append (one := [4, _])).1 (round_back (by omega) (by omega))).then base fun u j d => ?_
      by_cases zero : a = 0
      · rw [ite_eq_left zero] at h d
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .now base ⟨_, .refl _⟩ d
      · rw [ite_eq_right zero] at h d
        have next' := d.next
        refine (k.alls h (start := start) (from_ := from_ + (t.code begins).length + 2) (d.set (by omega)) (by omega) (by rw [next']; exact (rest.append (one := [4, _])).2)).weaken base fun v e => ?_
        have e := d.rests e
        rw [next'] at e
        refine (congrArg (fun x => Rests g p.length s x q v) (?_ : _ = _)).mp e
        cases ok
        · rfl
        · simp only [ite_true]; omega

theorem sums_next (k : Knows base g fs begins n) {s : Now} {j : Junk} {p q : Places} {left item : Nat} {is : Tree} {so : UInt64} {w : Worth} {T : Nat}
    (h : Roleplay.File.sums fs (n + 1) p left item is so = some (w, q)) (f : Fine g s) (top : s.top = T + 8) (room : s.frame + 8 * p.length + 8 ≤ T) (held : Held s.mem (g.area s) s.frame p) (sum : at64 s.mem T = so)
    (code : At g s.next (sumCode begins left item is)) : Ends base (head base s j) (Comes g p.length s (s.next + 4 * (sumCode begins left item is).length) T w q) := by
  have b : Set_ g s p := ⟨f, by omega, held⟩
  have all := code
  have long := (f.code code).1
  have small := f.topSmall
  unfold sumCode at code long ⊢
  rw [loop_length] at long ⊢
  obtain ⟨does, -⟩ := (show At g s.next (loop left item (is.code begins ++ [14, 3, back (loopHead + (is.code begins).length + 3)]) ++ []) from by rw [List.append_nil]; exact code).does
  simp only [List.length_append, List.length_cons, List.length_nil, loopHead] at long ⊢
  simp only [Roleplay.File.sums, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, one, h⟩ := h
  refine (round_goes base b one code).then base fun t j c => ?_
  cases r with
  | none =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have c : Rests g _ _ _ _ _ := c
    have next' := c.next
    simp only [List.length_append, List.length_cons, List.length_nil, loopHead] at next'
    refine .now base ⟨_, .refl _⟩ ⟨⟨by rw [next'], by rw [c.top, top], c.did.weak (by omega), ?_⟩, c.held, c.many⟩
    rw [Stands, below c.did (by omega) (by omega) (by omega)]
    exact sum
  | some p1 =>
    have c : Rests g _ _ _ _ _ := c
    have next' := c.next
    have topT := c.top; have frameT := c.did.frame; have manyT := c.many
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
      have topU := d.gives.top; have frameU := d.gives.did.frame; have smallU := d.gives.did.fine.topSmall; have manyU := d.many; have nextU := d.gives.next
      have e : u.top - 16 = T := by omega
      have e' : u.top - 8 = s.top := by omega
      refine (add_goes base d.gives.did.fine (by omega) (by rw [nextU]; exact (more.append (one := [14])).1) (a := so) (b := a)
        (by rw [e, below d.gives.did (by omega) (by omega) (by omega)]; exact sum) (by rw [e']; exact stands_number d.gives.is)).then base fun v j e1 => ?_
      rw [e, nextU] at e1
      have bu : Set_ g u p2 := ⟨d.gives.did.fine, by omega, d.held⟩
      have sumV := bu.gives e1 (by omega) (by omega)
      have didV : Did g p.length T s v := (d.gives.did.weak (by omega)).trans (e1.did.names _) (le_refl _)
      have topV := e1.top; have frameV := didV.frame; have smallV := didV.fine.topSmall; have nextV := e1.next
      refine (jump_goes base didV.fine (by rw [nextV]; exact (more.append (one := [14])).2) (goal := s.next) (by rw [nextV]; exact round_back (by unfold loopHead; omega) (by omega)) v.top).then base fun x j => ?_
      rintro ⟨nextX, topX, didX⟩
      have didAll : Did g p.length T s x := didV.trans (didX.names _) (by omega)
      have heldX := didX.held didV.fine (by omega) (by omega) sumV.held
      have many2 : p2.length = p.length := manyU
      refine (k.sums (T := T) h didAll.fine (by omega) (by rw [didAll.frame, many2]; omega) heldX (by rw [below (didX.names p2.length) (by omega) (by omega) (by omega)]; exact stands_number e1.is) (by rw [nextX]; exact all)).weaken base fun y z => ?_
      rw [many2, nextX] at z
      have gz := z.gives
      refine ⟨⟨?_, gz.top, didAll.trans gz.did (le_refl _), gz.is⟩, z.held, z.many⟩
      rw [gz.next]; unfold sumCode
      rw [loop_length]
      simp only [List.length_append, List.length_cons, List.length_nil, loopHead]

end Engine
