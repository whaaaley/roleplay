import Engine.Knows

/-! A line, several lines and a whole function: each follows from what it is made of. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places Tree Line Reckon Went truth nothing back loop loopHead)

variable {α : Type} {base : MachineStore α} {g : Ground} {fs : List Reckon} {begins : List Nat} {n : Nat}

/-- What comes after something that only changed names. -/
theorem Rests.lands {n : Nat} {s t u : Now} {next next' : Nat} {p : Places} {w : Went} (c : Rests g n s next p t) (d : Lands g p.length t next' w u) : Lands g n s next' w u := by
  cases w with
  | on q => exact c.rests d
  | answer w =>
    obtain ⟨at_, top, did, is⟩ := d
    rw [c.many] at at_ did
    rw [c.top] at top did is
    exact ⟨at_, top, c.did.trans did (le_refl _), is⟩

theorem line_next (k : Knows base g fs begins n) {s : Now} {j : Junk} {p : Places} {l : Line} {w : Went} (h : Line.worth fs (n + 1) p l = some w) (b : Set_ g s p)
    (code : At g s.next (l.code begins p.length)) : Ends base (head base s j) (Lands g p.length s (s.next + 4 * (l.code begins p.length).length) w) := by
  have room := b.room
  cases l with
  | set place is =>
    simp only [Line.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, p2, two, h⟩ := h
    obtain rfl := Option.some.inj h
    rw [Line.code] at code ⊢
    refine (k.tree one b code.append.1).then base fun t j c => ?_
    refine (putted base c (by omega) two code.append.2).weaken base fun u d => ?_
    rw [Lands, List.length_append]
    exact ⟨by rw [d.next]; simp; omega, d.top, d.did, d.held, d.many⟩
  | ret is =>
    simp only [Line.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, h⟩ := h
    obtain rfl := Option.some.inj h
    rw [Line.code] at code ⊢
    refine (k.tree one b code.append.1).weaken base fun t c => ?_
    exact ⟨by rw [c.gives.next]; exact code.append.2, c.gives.top, c.gives.did, c.gives.is⟩
  | if_ holds lines =>
    simp only [Line.worth, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, p1⟩, one, h⟩ := h
    rw [Line.code] at code ⊢
    refine (k.tree one b code.append.1).then base fun t j c => ?_
    have more := code.append.2
    cases a with
    | text _ => simp at h
    | list _ => simp at h
    | number a =>
      simp only at h
      refine (unlessed base c (by omega) (more.append (one := [4, _])).1 (by rw [on_is])).then base fun u j d => ?_
      by_cases zero : a = 0
      · rw [ite_eq_left zero] at h d
        obtain rfl := Option.some.inj h
        refine .now base ⟨_, .refl _⟩ ?_
        rw [Lands]
        exact ⟨by rw [d.next]; simp; omega, d.top, d.did, d.held, d.many⟩
      · rw [ite_eq_right zero] at h d
        have last := (more.append (one := [4, _])).2
        have next' := d.next
        refine (k.lines h (d.set (by omega)) (by rw [d.many, next']; exact last)).weaken base fun v e => ?_
        have e := d.lands e
        rw [d.many, next'] at e
        refine (congrArg (fun x => Lands g p.length s x w v) (?_ : _ = _)).mp e
        simp only [List.length_append, List.length_cons]; omega

theorem lines_next (k : Knows base g fs begins n) {s : Now} {j : Junk} {p : Places} {ls : List Line} {w : Went} (h : Line.worths fs (n + 1) p ls = some w) (b : Set_ g s p)
    (code : At g s.next (Line.allCode begins p.length ls)) : Ends base (head base s j) (Lands g p.length s (s.next + 4 * (Line.allCode begins p.length ls).length) w) := by
  have room := b.room
  cases ls with
  | nil =>
    simp only [Line.worths, Option.some.injEq] at h
    subst h
    exact .now base ⟨_, .refl _⟩ ⟨rfl, rfl, Did.refl b.fine _ _, b.held, rfl⟩
  | cons l more =>
    simp only [Line.worths, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, one, h⟩ := h
    rw [Line.allCode] at code ⊢
    refine (k.line one b code.append.1).then base fun t j c => ?_
    cases v with
    | on q =>
      simp only at h
      have c : Rests g _ _ _ _ _ := c
      have next' := c.next
      refine (k.lines h (c.set (by omega)) (by rw [c.many, next']; exact code.append.2)).weaken base fun u d => ?_
      have d := c.lands d
      rw [c.many, next'] at d
      refine (congrArg (fun x => Lands g p.length s x w u) (?_ : _ = _)).mp d
      simp only [List.length_append]; omega
    | answer a =>
      obtain rfl := Option.some.inj h
      exact .now base ⟨_, .refl _⟩ c

theorem func_next (k : Knows base g fs begins n) {r : Reckon} {ws : List Worth} {w : Worth} (h : Reckon.worth fs (n + 1) r ws = some w) : ws.length = r.takes.length ∧ ws.length ≤ r.names ∧
    ∀ {t : Now} {j : Junk}, Fine g t → At g t.next (Line.allCode begins r.names r.lines) → t.top = t.frame + 8 * r.names + 8 → Held t.mem (g.area t) t.frame (begun ws r.names) →
      Ends base (head base t j) (Lands g r.names t 0 (.answer w)) := by
  unfold Reckon.worth at h
  split at h
  · rename_i fits
    have few : ws.length ≤ r.names := by omega
    refine ⟨fits.1, few, fun {t j} f code top held => ?_⟩
    have many := begun_length few
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨went, one, h⟩ := h
    cases went with
    | on _ => simp at h
    | answer a =>
      obtain rfl := Option.some.inj h
      have := k.lines (base := base) (j := j) one ⟨f, by show t.frame + 8 * (begun ws r.names).length + 8 ≤ _; rw [many]; omega, held⟩ (by show At g t.next (Line.allCode begins (begun ws r.names).length _); rw [many]; exact code)
      change Ends base _ (Lands g (begun ws r.names).length _ _ _) at this
      rw [many] at this
      exact this
  · cases h

end Engine
