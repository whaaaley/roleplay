import Roleplay.Meaning

/-! What the compiler looks at before it accepts a program, as far as this small part needs it, and what that guarantees. -/

namespace Roleplay

/-! ## A name is used only where it holds a row, and a field only where it was read or set -/

/-- What is known about a name at one place in the program. -/
inductive Known where
  | unknown
  /-- just read, so it may be Nothing -/
  | maybe (fields : List Field)
  /-- Nothing has been ruled out -/
  | row (fields : List Field)

abbrev Knowledge := Name → Known

def Knowledge.set (k : Knowledge) (x : Name) (what : Known) : Knowledge :=
  fun y => if y = x then what else k y

def Known.has (fields : List Field) : Known → Bool
  | .row known => fields.all (known.contains ·)
  | _ => false

def Expr.fits (k : Knowledge) : Expr → Bool
  | .field x f => (k x).has [f]
  | .idOf x => (k x).has ["id"]
  | _ => true

def Cond.fits (k : Knowledge) : Cond → Bool
  | .equal a b => a.fits k && b.fits k
  | .not c => c.fits k
  | .and a b | .or a b => a.fits k && b.fits k

def Answer.fits (k : Knowledge) : Answer → Bool
  | .pick x fields => (k x).has fields
  | _ => true

def Proc.fits (k : Knowledge) : Proc → Bool
  | .read x id fields rest => id.fits k && rest.fits (k.set x (.maybe fields))
  | .ifNothing x block rest => match k x with
    | .maybe fields => block.fits (k.set x .unknown) && rest.fits (k.set x (.row fields))
    | _ => false
  | .ifHolds c block rest => c.fits k && block.fits k && rest.fits k
  | .change y x sets rest => match k x with
    | .row fields => sets.all (·.2.fits k) && rest.fits (k.set y (.row (sets.map (·.1) ++ fields)))
    | _ => false
  | .save x answer => (k x).has [] && answer.fits k
  | .ret answer => answer.fits k

/-- No comparison with Nothing stands in it. -/
def Cond.withoutNothing : Cond → Bool
  | .equal a b => a != .lit .nothing && b != .lit .nothing
  | .not c => c.withoutNothing
  | .and a b | .or a b => a.withoutNothing && b.withoutNothing

/-- A comparison with Nothing stands alone: it is the whole condition, as `==` or as `!=`. -/
def Cond.standsAlone : Cond → Bool
  | .equal _ _ | .not (.equal _ _) => true
  | c => c.withoutNothing

def Proc.standsAlone : Proc → Bool
  | .read _ _ _ rest | .change _ _ _ rest => rest.standsAlone
  | .ifNothing _ block rest => block.standsAlone && rest.standsAlone
  | .ifHolds c block rest => c.standsAlone && block.standsAlone && rest.standsAlone
  | .save _ _ | .ret _ => true

/-- Each field a `read` names is one the table has. `compiles` below doesn't know the table and takes this for granted. -/
def Proc.namesFields (t : Table) : Proc → Bool
  | .read _ _ fields rest => fields.all (t.fields.contains ·) && rest.namesFields t
  | .change _ _ sets rest => sets.all (fun s => t.fields.contains s.1) && rest.namesFields t
  | .ifNothing _ block rest | .ifHolds _ block rest => block.namesFields t && rest.namesFields t
  | .save _ _ | .ret _ => true

/-- A procedure starts without any row. -/
def Proc.compiles (p : Proc) : Bool := (p.fits fun _ => .unknown) && p.standsAlone

/-! ## A program that compiles never gets stuck -/

def Found.covers (r : Found) (fields : List Field) : Prop := ∀ f ∈ fields, ∃ v, r.get f = some v

/-- A name holds what the compiler thinks. -/
def Holds (env : Env) (x : Name) : Known → Prop
  | .unknown => True
  | .maybe fields => ∃ o, env.rows x = some o ∧ ∀ r, o = some r → r.covers fields
  | .row fields => ∃ r, env.rows x = some (some r) ∧ r.covers fields

def Ready (k : Knowledge) (env : Env) : Prop := ∀ x, Holds env x (k x)

theorem Ready.set {k : Knowledge} {env : Env} (ready : Ready k env) {x : Name} {what : Known} {o : Option Found}
    (h : Holds (env.set x o) x what) : Ready (k.set x what) (env.set x o) := by
  intro y; by_cases e : y = x
  · subst e; simpa [Knowledge.set] using h
  · have := ready y; simp only [Knowledge.set, e, ite_false]
    cases hk : k y <;> simp_all [Holds, Env.set]

theorem Ready.know {k : Knowledge} {env : Env} (ready : Ready k env) {x : Name} {what : Known}
    (h : Holds env x what) : Ready (k.set x what) env := by
  intro y; by_cases e : y = x
  · subst e; simpa [Knowledge.set] using h
  · simpa [Knowledge.set, e] using ready y

theorem Ready.has {k : Knowledge} {env : Env} (ready : Ready k env) {x : Name} {fields : List Field} (h : (k x).has fields) :
    ∃ r, env.rows x = some (some r) ∧ r.covers fields := by
  have := ready x
  cases hk : k x with
  | row known =>
    rw [hk] at this h; obtain ⟨r, hr, covers⟩ := this
    simp only [Known.has, List.all_eq_true, List.contains_iff_mem] at h
    exact ⟨r, hr, fun f m => covers f (h f m)⟩
  | _ => rw [hk] at h; simp [Known.has] at h

theorem Expr.eval_some {c : Caller} {k : Knowledge} {env : Env} (ready : Ready k env) {e : Expr} (fits : e.fits k) :
    ∃ v, e.eval c env = some v := by
  cases e with
  | field x f =>
    obtain ⟨r, hr, covers⟩ := ready.has fits
    obtain ⟨v, hv⟩ := covers f (by simp); exact ⟨v, by simp [Expr.eval, hr, hv]⟩
  | idOf x => obtain ⟨r, hr, _⟩ := ready.has fits; exact ⟨.ref r.id, by simp [Expr.eval, hr]⟩
  | _ => exact ⟨_, rfl⟩

theorem Cond.eval_some {c : Caller} {k : Knowledge} {env : Env} (ready : Ready k env) {q : Cond} :
    q.fits k → ∃ b, q.eval c env = some b := by
  induction q with
  | equal a b =>
    intro fits; simp only [Cond.fits, Bool.and_eq_true] at fits
    obtain ⟨u, hu⟩ := Expr.eval_some (c := c) ready fits.1
    obtain ⟨v, hv⟩ := Expr.eval_some (c := c) ready fits.2
    exact ⟨u == v, by simp [Cond.eval, hu, hv]⟩
  | not a ih => intro fits; obtain ⟨b, h⟩ := ih fits; exact ⟨!b, by simp [Cond.eval, h]⟩
  | and a b iha ihb | or a b iha ihb =>
    intro fits; simp only [Cond.fits, Bool.and_eq_true] at fits
    obtain ⟨u, hu⟩ := iha fits.1; obtain ⟨v, hv⟩ := ihb fits.2
    cases u <;> simp [Cond.eval, hu, hv]

theorem getAll_some {r : Found} : ∀ {fields : List Field}, r.covers fields → ∃ l, getAll r fields = some l
  | [], _ => ⟨[], rfl⟩
  | f :: more, covers => by
    obtain ⟨v, hv⟩ := covers f (by simp)
    obtain ⟨l, hl⟩ := getAll_some (r := r) (fields := more) fun g m => covers g (by simp [m])
    exact ⟨(f, v) :: l, by simp [getAll, hv, hl]⟩

theorem Answer.eval_some {k : Knowledge} {env : Env} (ready : Ready k env) {a : Answer} (fits : a.fits k) :
    ∃ v, a.eval env = some v := by
  cases a with
  | pick x fields =>
    obtain ⟨r, hr, covers⟩ := ready.has fits
    obtain ⟨l, hl⟩ := getAll_some covers
    exact ⟨.fields l, by simp [Answer.eval, hr, hl]⟩
  | _ => exact ⟨_, rfl⟩

theorem evalSets_some {c : Caller} {k : Knowledge} {env : Env} (ready : Ready k env) :
    ∀ {sets : List (Field × Expr)}, sets.all (·.2.fits k) → ∃ l, evalSets c env sets = some l ∧ l.map (·.1) = sets.map (·.1)
  | [], _ => ⟨[], rfl, rfl⟩
  | (f, e) :: more, fits => by
    simp only [List.all_cons, Bool.and_eq_true] at fits
    obtain ⟨v, hv⟩ := Expr.eval_some (c := c) ready fits.1
    obtain ⟨l, hl, names⟩ := evalSets_some (c := c) ready fits.2
    exact ⟨(f, v) :: l, by simp [evalSets, hv, hl], by simp [names]⟩

theorem lookup_some {f : Field} : ∀ {sets : List (Field × Val)}, f ∈ sets.map (·.1) → ∃ v, sets.lookup f = some v
  | (g, u) :: more, h => by
    by_cases e : f = g
    · exact ⟨u, by simp [e]⟩
    · simp only [List.map_cons, List.mem_cons, e, false_or] at h
      obtain ⟨v, hv⟩ := lookup_some h
      have : (f == g) = false := by simp [e]
      exact ⟨v, by simp [List.lookup, this, hv]⟩

/-- `with` keeps what was there and adds what it sets. -/
theorem covers_with {r : Found} {fields : List Field} {new : List (Field × Val)} (covers : r.covers fields) :
    Found.covers { r with sets := new ++ r.sets } (new.map (·.1) ++ fields) := by
  intro f m
  simp only [Found.get, List.lookup_append]
  cases h : new.lookup f with
  | some v => exact ⟨v, by simp⟩
  | none =>
    rcases List.mem_append.mp m with m | m
    · obtain ⟨v, hv⟩ := lookup_some m; simp [h] at hv
    · simpa [Found.get] using covers f m

/-- `read` gives a row with each field it names. -/
theorem look_covers {t : Table} {w : World} {c : Caller} {n : Nat} {fields : List Field} {r : Found}
    (h : t.look w c n fields = some r) : r.covers fields := by
  unfold Table.look at h; split at h
  · rename_i ok; cases h
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    intro f m; simpa [Found.get, m] using Option.isSome_iff_exists.mp (ok.2 f m)
  · cases h

theorem run_some {t : Table} {w : World} {c : Caller} (p : Proc) :
    ∀ k env, p.fits k → Ready k env → ∃ result, p.run t w c env = some result := by
  induction p with
  | read x id fields rest ih =>
    intro k env fits ready
    simp only [Proc.fits, Bool.and_eq_true] at fits
    obtain ⟨v, hv⟩ := Expr.eval_some (c := c) ready fits.1
    simp only [Proc.run, hv, Option.bind_eq_bind, Option.bind_some]
    refine ih _ _ fits.2 (ready.set ?_)
    refine ⟨_, ite_eq_left rfl, fun r h => ?_⟩
    split at h
    · exact look_covers h
    · cases h
  | ifNothing x block rest ihb ihr =>
    intro k env fits ready
    have known := ready x
    simp only [Proc.fits] at fits; split at fits
    · rename_i fields hk
      rw [hk] at known; obtain ⟨o, ho, covers⟩ := known
      simp only [Bool.and_eq_true] at fits
      cases o with
      | none => simp only [Proc.run, ho]; exact ihb _ _ fits.1 (ready.know trivial)
      | some r => simp only [Proc.run, ho]; exact ihr _ _ fits.2 (ready.know ⟨r, ho, covers r rfl⟩)
    · cases fits
  | ifHolds q block rest ihb ihr =>
    intro k env fits ready
    simp only [Proc.fits, Bool.and_eq_true] at fits
    obtain ⟨b, hb⟩ := Cond.eval_some (c := c) ready fits.1.1
    simp only [Proc.run, hb, Option.bind_eq_bind, Option.bind_some]
    cases b with
    | true => exact ihb _ _ fits.1.2 ready
    | false => exact ihr _ _ fits.2 ready
  | change y x sets rest ih =>
    intro k env fits ready
    have known := ready x
    simp only [Proc.fits] at fits; split at fits
    · rename_i fields hk
      rw [hk] at known; obtain ⟨r, hr, covers⟩ := known
      simp only [Bool.and_eq_true] at fits
      obtain ⟨new, hnew, names⟩ := evalSets_some (c := c) ready fits.1
      simp only [Proc.run, hr, hnew, Option.bind_eq_bind, Option.bind_some]
      exact ih _ _ fits.2 (ready.set ⟨_, by simp only [Env.set, ite_true], names ▸ covers_with covers⟩)
    · cases fits
  | save x answer =>
    intro k env fits ready
    simp only [Proc.fits, Bool.and_eq_true] at fits
    obtain ⟨r, hr, _⟩ := ready.has fits.1
    obtain ⟨v, hv⟩ := Answer.eval_some ready fits.2
    exact ⟨(v, some { id := r.id, sets := r.sets }), by simp [Proc.run, hr, hv]⟩
  | ret answer =>
    intro k env fits ready
    obtain ⟨v, hv⟩ := Answer.eval_some ready fits
    exact ⟨(v, none), by simp [Proc.run, hv]⟩

/-- A program that compiles always gives an answer: no name is empty where a row is needed, and no field is used that wasn't read. -/
theorem never_stuck {p : Proc} (ok : p.compiles) (t : Table) (w : World) (c : Caller) (input : Name → Val) :
    ∃ result, p.serve t w c input = some result := by
  obtain ⟨⟨reply, write⟩, h⟩ := run_some (t := t) (w := w) (c := c) p _ { input, rows := fun _ => none } (Bool.and_eq_true_iff.mp ok).1 fun _ => trivial
  unfold Proc.serve; rw [h]
  cases write with
  | none => exact ⟨_, rfl⟩
  | some write => dsimp only; split <;> exact ⟨_, rfl⟩

end Roleplay
