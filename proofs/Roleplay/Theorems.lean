import Roleplay.Meaning

/-! What holds for every program in the language, whatever it says. -/

namespace Roleplay

/-! ## Reading: nothing gets out that the caller may not read -/

/-- Two worlds look the same to a caller, if each field the caller may read is the same in both. Everything else may differ. -/
def SameToSee (t : Table) (c : Caller) (w₁ w₂ : World) : Prop :=
  ∀ n f, t.sees w₁ c n f = t.sees w₂ c n f

theorem look_same {t : Table} {c : Caller} {w₁ w₂ : World} (h : SameToSee t c w₁ w₂) (n : Nat) (fields : List Field) :
    t.look w₁ c n fields = t.look w₂ c n fields := by
  have sees : t.sees w₁ c n = t.sees w₂ c n := funext (h n)
  simp [Table.look, Table.knows, sees]

/-- What a procedure answers and wants to write depends only on what the caller may read. So a program can't tell anyone about a hidden field, not even by the way it goes. -/
theorem run_same {t : Table} {c : Caller} {w₁ w₂ : World} (h : SameToSee t c w₁ w₂) (p : Proc) :
    ∀ env, p.run t w₁ c env = p.run t w₂ c env := by
  induction p with
  | read x id fields rest ih => intro env; simp [Proc.run, look_same h, ih]
  | ifNothing x block rest ihb ihr => intro env; simp [Proc.run, ihb, ihr]
  | ifHolds cond block rest ihb ihr => intro env; simp [Proc.run, ihb, ihr]
  | change y x sets rest ih => intro env; simp [Proc.run, ih]
  | save x answer => intro env; rfl
  | ret answer => intro env; rfl

/-- The same for the whole request. The only thing more a caller can learn is whether they have the right to a write. -/
theorem answer_same {t : Table} {c : Caller} {w₁ w₂ : World} (h : SameToSee t c w₁ w₂)
    (rights : ∀ write, t.allows w₁ c write = t.allows w₂ c write) (input : Name → Val) (p : Proc) :
    (p.serve t w₁ c input).map (·.1) = (p.serve t w₂ c input).map (·.1) := by
  simp only [Proc.serve, run_same h p]
  split
  · rfl
  · rfl
  · rw [rights]; split <;> rfl

/-! ## Writing: nothing changes without the right -/

theorem lookup_mem {sets : List (Field × Val)} {f : Field} {v : Val} (h : sets.lookup f = some v) : (f, v) ∈ sets := by
  induction sets with
  | nil => simp at h
  | cons s more ih =>
    obtain ⟨g, u⟩ := s
    by_cases e : f = g
    · subst e; simp at h; simp [h]
    · have : (f == g) = false := by simp [e]
      simp [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- If a field of a row is different after a request, the caller may edit this field, on the row as it was and as it is now. -/
theorem writes_need_right {t : Table} {w after : World} {c : Caller} {input : Name → Val} {p : Proc} {reply : Reply}
    (served : p.serve t w c input = some (reply, after)) {n : Nat} {f : Field} {old new : Row}
    (before : w.rows n = some old) (now : after.rows n = some new) (differs : new f ≠ old f) :
    t.mayEdit w c old f = true ∧ t.mayEdit w c new f = true := by
  have unchanged : ∀ {v : World}, v = w → v.rows n = some new → False := by
    intro v e hv; subst e; rw [before] at hv; cases hv; exact differs rfl
  unfold Proc.serve at served
  split at served
  · cases served
  · cases served; exact (unchanged rfl now).elim
  · rename_i write _
    split at served
    · rename_i ok
      cases served
      by_cases e : n = write.id
      · subst e
        simp [World.apply, before] at now
        subst now
        simp only [Table.allows, before, List.all_eq_true] at ok
        cases l : write.sets.lookup f with
        | none => exact (differs (by simp [Row.with, l])).elim
        | some v =>
          have := ok _ (lookup_mem l)
          simpa using this
      · simp [World.apply, e, before] at now
        subst now; exact (differs rfl).elim
    · cases served; exact (unchanged rfl now).elim

/-- No row comes or goes, since this part of the language has no `new` and no `remove`. -/
theorem no_row_comes_or_goes {t : Table} {w after : World} {c : Caller} {input : Name → Val} {p : Proc} {reply : Reply}
    (served : p.serve t w c input = some (reply, after)) (n : Nat) : (after.rows n).isSome = (w.rows n).isSome := by
  unfold Proc.serve at served
  split at served
  · cases served
  · cases served; rfl
  · split at served
    · cases served; simp only [World.apply]; split <;> simp
    · cases served; rfl

/-- All or nothing: afterwards the whole write is stored, or everything is as it was. -/
theorem all_or_nothing {t : Table} {w after : World} {c : Caller} {input : Name → Val} {p : Proc} {reply : Reply}
    (served : p.serve t w c input = some (reply, after)) :
    after = w ∨ ∃ write, p.run t w c { input, rows := fun _ => none } = some (reply, some write) ∧ after = w.apply write := by
  unfold Proc.serve at served
  split at served
  · cases served
  · cases served; exact .inl rfl
  · rename_i ran
    split at served
    · cases served; exact .inr ⟨_, ran, rfl⟩
    · cases served; exact .inl rfl

end Roleplay
