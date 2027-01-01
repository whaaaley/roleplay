import Engine.Knows

/-! A value, and several values: each follows from what it is made of. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places Tree Line Reckon Went truth nothing back loop loopHead)

variable {α : Type} {base : MachineStore α} {g : Ground} {fs : List Reckon} {begins : List Nat} {n : Nat}

theorem worths_length : ∀ n {p q : Places} {ts : List Tree} {ws : List Worth}, Tree.worths fs n p ts = some (ws, q) → ws.length = ts.length
  | 0, _, _, _, _, h => by simp [Tree.worths] at h
  | n + 1, p, q, [], ws, h => by simp [Tree.worths] at h; simp [← h.1]
  | n + 1, p, q, t :: more, ws, h => by
    simp only [Tree.worths, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, _, ⟨b, p2⟩, two, h⟩ := h
    have := worths_length n two
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1, this]

theorem trees_next (k : Knows base g fs begins n) {s : Now} {j : Junk} {p q : Places} {ts : List Tree} {ws : List Worth} (h : Tree.worths fs (n + 1) p ts = some (ws, q)) (b : Set_ g s p)
    (code : At g s.next (Tree.allCode begins ts)) : Ends base (head base s j) (Row g p.length s (s.next + 4 * (Tree.allCode begins ts).length) ws q) := by
  have room := b.room
  cases ts with
  | nil =>
    simp only [Tree.worths, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .now base ⟨_, .refl _⟩ ⟨rfl, rfl, Did.refl b.fine _ _, by rw [AllStand]; trivial, b.held, rfl⟩
  | cons t more =>
    simp only [Tree.worths, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, ⟨rest, p2⟩, two, h⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Tree.allCode] at code ⊢
    refine (k.tree one b code.append.1).then base fun t' j c => ?_
    have small := c.gives.did.fine.topSmall; have top := c.gives.top
    refine (k.trees two (c.set (by omega)) (by rw [c.gives.next]; exact code.append.2)).weaken base fun u d => ?_
    have did := d.did
    rw [c.many] at did
    have small' := did.fine.topSmall; have top' := d.top
    refine ⟨by rw [d.next, c.gives.next, List.length_append]; omega, by rw [top', top, List.length_cons]; omega, c.gives.did.trans did (by omega), ?_, d.held, d.many.trans c.many⟩
    rw [AllStand]
    refine ⟨?_, by rw [← top]; exact d.all⟩
    have frame := c.gives.did.frame
    rw [(did.between.within (low' := s.top) (high' := s.top + 8) (by omega) (by omega)).at64 (by omega)]
    exact c.gives.is.still (did.still c.gives.did.fine)

theorem call_next (k : Knows base g fs begins n) (stood : Stood g fs begins) {s : Now} {j : Junk} {p q : Places} {function : Nat} {inputs : List Tree} {w : Worth}
    (h : Tree.worth fs (n + 1) p (.call function inputs) = some (w, q)) (b : Set_ g s p) (code : At g s.next ((Tree.call function inputs).code begins)) :
    Ends base (head base s j) (Comes g p.length s (s.next + 4 * ((Tree.call function inputs).code begins).length) s.top w q) := by
  have room := b.room
  simp only [Tree.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ws, p1⟩, one, r, is, _, two, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [Tree.code] at code ⊢
  obtain ⟨takes, few, body⟩ := k.func two
  have there := stood.there function r is
  rw [Reckon.code, ← takes] at there
  refine (k.trees one b code.append.1).then base fun t j c => ?_
  have top := c.top; have frame := c.did.frame; have small := c.did.fine.topSmall; have many := c.many
  have e : t.top - 8 * ws.length = s.top := by omega
  refine (call_goes base (inputs := ws) c.did.fine (by rw [c.next]; exact code.append.2) there few (stood.few r (List.mem_of_getElem? is)) (by omega) (by rw [e]; exact c.all)
    fun t j f at_ top held => body f at_ top held).weaken base fun u d => ?_
  rw [e] at d
  refine ⟨⟨by rw [d.next, c.next, List.length_append]; simp; omega, d.top, c.did.trans (d.did.names _) (le_refl _), d.is⟩, d.did.held c.did.fine (by omega) (by omega) c.held, many⟩

theorem list_next (k : Knows base g fs begins n) {s : Now} {j : Junk} {p q : Places} {items : List Tree} {w : Worth}
    (h : Tree.worth fs (n + 1) p (.list items) = some (w, q)) (b : Set_ g s p) (code : At g s.next ((Tree.list items).code begins)) :
    Ends base (head base s j) (Comes g p.length s (s.next + 4 * ((Tree.list items).code begins).length) s.top w q) := by
  have room := b.room
  simp only [Tree.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ws, p1⟩, one, h⟩ := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [Tree.code] at code ⊢
  have long := worths_length n one
  rw [← long] at code ⊢
  refine (k.trees one b code.append.1).then base fun t j c => ?_
  have top := c.top; have frame := c.did.frame; have small := c.did.fine.topSmall; have many := c.many
  have bt : Set_ g t p1 := ⟨c.did.fine, by omega, c.held⟩
  have more := code.append.2
  rw [← List.cons_append] at more
  refine (fixedOn bt (by rw [c.next]; exact more.append.1)).then base fun u j d => ?_
  have dd := d.gives.did
  have top' := d.gives.top; have small' := dd.fine.topSmall; have frame' := dd.frame; have next' := d.gives.next
  have e : u.top - 8 - 8 * ws.length = s.top := by omega
  have e' : u.top - 8 = t.top := by omega
  refine (list_goes base (items := ws) dd.fine (by rw [next', c.next]; exact more.append.2) (by omega) (by rw [e']; exact stands_number d.gives.is)
    (by rw [e]; exact c.all.stays c.did.fine dd (by omega) (by omega) (by omega))).weaken base fun v h => ?_
  rw [e] at h
  have all : Did g p.length s.top s v := (c.did.trans (many ▸ dd) (by omega)).trans (h.did.names _) (le_refl _)
  exact ⟨⟨by rw [h.next, next', c.next]; simp [Roleplay.File.wide]; omega, h.top, all, h.is⟩, h.did.held (p := p1) dd.fine (by omega) (by omega) d.held, d.many.trans many⟩

end Engine
