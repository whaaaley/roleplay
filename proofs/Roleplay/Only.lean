import Roleplay.Meaning

/-! `only: changes bookmark where { id }`: no other row is ever written. -/

namespace Roleplay

/-- A value that is the same everywhere in a procedure: a fixed one, an input, or `me`. -/
def Expr.steady : Expr → Bool
  | .lit _ | .param _ | .me => true
  | _ => false

/-- For each name, by which id its row was read. -/
abbrev Origins := Name → Option Expr

def Origins.set (origins : Origins) (x : Name) (id : Option Expr) : Origins :=
  fun y => if y = x then id else origins y

/-- What the compiler checks for `only`: each row that is saved was read by one of the ids in the line. -/
def Proc.within (limit : List Expr) (origins : Origins) : Proc → Bool
  | .read x id _ rest => rest.within limit (origins.set x (if id.steady then some id else none))
  | .ifNothing _ block rest | .ifHolds _ block rest => block.within limit origins && rest.within limit origins
  | .change y x _ rest => rest.within limit (origins.set y (origins x))
  | .save x _ => match origins x with
    | some id => limit.contains id
    | none => false
  | .ret _ => true

theorem steady_set {c : Caller} {env : Env} {x : Name} {o : Option Found} {e : Expr} (h : e.steady) :
    e.eval c (env.set x o) = e.eval c env := by
  cases e <;> simp_all [Expr.steady, Expr.eval, Env.set]

theorem look_id {t : Table} {w : World} {c : Caller} {n : Nat} {fields : List Field} {r : Found}
    (h : t.look w c n fields = some r) : r.id = n := by
  unfold Table.look at h; split at h
  · cases h; rfl
  · cases h

/-- Each name's row is the one its id says. -/
def Origins.right (origins : Origins) (c : Caller) (env : Env) : Prop :=
  ∀ x r e, env.rows x = some (some r) → origins x = some e → e.steady ∧ e.eval c env = some (.ref r.id)

theorem within_run {t : Table} {w : World} {c : Caller} {limit : List Expr} (p : Proc) :
    ∀ origins env reply write, p.within limit origins → origins.right c env →
      p.run t w c env = some (reply, some write) → ∃ e ∈ limit, e.steady ∧ e.eval c env = some (.ref write.id) := by
  induction p with
  | read x id fields rest ih =>
    intro origins env reply write ok right ran
    simp only [Proc.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨v, hv, ran⟩ := ran
    obtain ⟨e, m, s, h⟩ := ih _ _ reply write ok (by
      intro y r e hr he
      simp only [Env.set] at hr; simp only [Origins.set] at he
      split at hr
      · rename_i eq; subst eq
        simp only [ite_true] at he
        split at he
        · rename_i steady
          cases he
          refine ⟨steady, ?_⟩
          rw [steady_set steady, hv]
          simp only [Option.some.injEq] at hr
          split at hr
          · rw [look_id hr]
          · cases hr
        · cases he
      · rename_i ne
        simp only [ne, ite_false] at he
        obtain ⟨steady, h⟩ := right y r e hr he
        exact ⟨steady, by rw [steady_set steady]; exact h⟩) ran
    exact ⟨e, m, s, by rw [← steady_set s]; exact h⟩
  | ifNothing x block rest ihb ihr =>
    intro origins env reply write ok right ran
    simp only [Proc.within, Bool.and_eq_true] at ok
    simp only [Proc.run] at ran
    split at ran
    · cases ran
    · exact ihb _ _ _ _ ok.1 right ran
    · exact ihr _ _ _ _ ok.2 right ran
  | ifHolds q block rest ihb ihr =>
    intro origins env reply write ok right ran
    simp only [Proc.within, Bool.and_eq_true] at ok
    simp only [Proc.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨b, _, ran⟩ := ran
    cases b with
    | true => exact ihb _ _ _ _ ok.1 right ran
    | false => exact ihr _ _ _ _ ok.2 right ran
  | change y x sets rest ih =>
    intro origins env reply write ok right ran
    simp only [Proc.run] at ran
    split at ran
    · rename_i r hr
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
      obtain ⟨new, _, ran⟩ := ran
      obtain ⟨e, m, s, h⟩ := ih _ _ reply write ok (by
        intro z r' e hz he
        simp only [Env.set] at hz; simp only [Origins.set] at he
        split at hz
        · rename_i eq; subst eq
          simp only [ite_true] at he
          simp only [Option.some.injEq] at hz; subst hz
          obtain ⟨steady, h⟩ := right x r e hr he
          exact ⟨steady, by rw [steady_set steady]; exact h⟩
        · rename_i ne
          simp only [ne, ite_false] at he
          obtain ⟨steady, h⟩ := right z r' e hz he
          exact ⟨steady, by rw [steady_set steady]; exact h⟩) ran
      exact ⟨e, m, s, by rw [← steady_set s]; exact h⟩
    · cases ran
  | save x answer =>
    intro origins env reply write ok right ran
    simp only [Proc.within] at ok
    split at ok
    · rename_i e he
      simp only [Proc.run] at ran
      split at ran
      · rename_i r hr
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
        obtain ⟨_, _, ran⟩ := ran
        cases ran
        exact ⟨e, by simpa using ok, right x r e hr he⟩
      · cases ran
    · cases ok
  | ret answer =>
    intro origins env reply write _ _ ran
    simp only [Proc.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨_, _, ran⟩ := ran
    cases ran

/-- What `only` promises: a row that isn't in the line is after the request as it was before. -/
theorem only_holds {limit : List Expr} {p : Proc} (ok : p.within limit fun _ => none)
    {t : Table} {w after : World} {c : Caller} {input : Name → Val} {reply : Reply}
    (served : p.serve t w c input = some (reply, after)) {n : Nat}
    (outside : ∀ e ∈ limit, e.eval c { input, rows := fun _ => none } ≠ some (.ref n)) :
    after.rows n = w.rows n := by
  unfold Proc.serve at served
  split at served
  · cases served
  · cases served; rfl
  · rename_i write ran
    split at served
    · cases served
      obtain ⟨e, m, _, h⟩ := within_run p _ _ _ _ ok (fun _ _ _ _ he => by cases he) ran
      have : n ≠ write.id := fun eq => outside e m (eq ▸ h)
      simp [World.apply, this]
    · cases served; rfl

end Roleplay
