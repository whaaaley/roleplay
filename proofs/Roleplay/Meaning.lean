import Roleplay.Language

/-! What a program means: from the stored rows, the caller and the input to an answer and a write. This can be run. -/

namespace Roleplay

abbrev Row := Field → Val

/-- What is stored: the rows of the table, and what each role finds in the other tables. -/
structure World where
  rows : Nat → Option Row
  roles : Name → Nat → List Nat

/-- Who asks: the id of the person, if signed in, and which callers they are. -/
structure Caller where
  id : Option Nat
  is : Name → Bool

/-! ## Permissions -/

def Who.has (w : World) (c : Caller) (row : Row) : Who → Bool
  | .field f => match row f, c.id with
    | .ref n, some me => n == me
    | _, _ => false
  | .role name f => match row f, c.id with
    | .ref n, some me => (w.roles name n).contains me
    | _, _ => false
  | .caller name => c.is name
  | .both a b => a.has w c row && b.has w c row

def Table.mayRead (t : Table) (w : World) (c : Caller) (row : Row) (f : Field) : Bool :=
  (t.read f).any (·.has w c row)

def Table.mayEdit (t : Table) (w : World) (c : Caller) (row : Row) (f : Field) : Bool :=
  (t.edit f).any (·.has w c row)

/-- What the caller may see of one field: its value, or nothing at all. -/
def Table.sees (t : Table) (w : World) (c : Caller) (n : Nat) (f : Field) : Option Val :=
  match w.rows n with
  | none => none
  | some row => if t.mayRead w c row f then some (row f) else none

/-- That a row is there is known to who may read at least one of its fields. -/
def Table.knows (t : Table) (w : World) (c : Caller) (n : Nat) : Bool :=
  t.fields.any fun f => (t.sees w c n f).isSome

/-! ## Rows inside a procedure -/

/-- A row that was read, with only the fields that were asked for, and what `with` has set since. -/
structure Found where
  id : Nat
  asked : Field → Option Val
  sets : List (Field × Val)

def Found.get (r : Found) (f : Field) : Option Val :=
  match r.sets.lookup f with
  | some v => some v
  | none => r.asked f

/-- `read`: the row, if it is there and the caller may read each field that `pick` names. -/
def Table.look (t : Table) (w : World) (c : Caller) (n : Nat) (fields : List Field) : Option Found :=
  if t.knows w c n && fields.all (fun f => (t.sees w c n f).isSome) then
    some { id := n, asked := fun f => if f ∈ fields then t.sees w c n f else none, sets := [] }
  else none

/-- The input, and what each name stands for. `some none` is a `read` that found nothing. -/
structure Env where
  input : Name → Val
  rows : Name → Option (Option Found)

def Env.set (env : Env) (x : Name) (r : Option Found) : Env :=
  { env with rows := fun y => if y = x then some r else env.rows y }

/-! ## Running

`none` means that the program asked for something that isn't there. The theorem `never_stuck` says that this doesn't happen to a program that compiles. -/

def Expr.eval (c : Caller) (env : Env) : Expr → Option Val
  | .lit v => some v
  | .param p => some (env.input p)
  | .me => some (match c.id with | some n => .ref n | none => .nothing)
  | .field x f => match env.rows x with
    | some (some r) => r.get f
    | _ => none
  | .idOf x => match env.rows x with
    | some (some r) => some (.ref r.id)
    | _ => none

def Cond.eval (c : Caller) (env : Env) : Cond → Option Bool
  | .equal a b => do return (← a.eval c env) == (← b.eval c env)
  | .not a => do return !(← a.eval c env)
  | .and a b => do if ← a.eval c env then b.eval c env else return false
  | .or a b => do if ← a.eval c env then return true else b.eval c env

def evalSets (c : Caller) (env : Env) : List (Field × Expr) → Option (List (Field × Val))
  | [] => some []
  | (f, e) :: more => do return (f, ← e.eval c env) :: (← evalSets c env more)

inductive Reply where
  | done
  | notFound
  | refused (text : String)
  | fields (values : List (Field × Val))
  deriving DecidableEq, Repr

def getAll (r : Found) : List Field → Option (List (Field × Val))
  | [] => some []
  | f :: more => do return (f, ← r.get f) :: (← getAll r more)

def Answer.eval (env : Env) : Answer → Option Reply
  | .done => some .done
  | .notFound => some .notFound
  | .refused text => some (.refused text)
  | .pick x fields => match env.rows x with
    | some (some r) => (getAll r fields).map .fields
    | _ => none

/-- A write: which row, and the fields it sets. -/
structure Write where
  id : Nat
  sets : List (Field × Val)
  deriving DecidableEq, Repr

def Proc.run (t : Table) (w : World) (c : Caller) (env : Env) : Proc → Option (Reply × Option Write)
  | .read x id fields rest => do
      let found := match ← id.eval c env with
        | .ref n => t.look w c n fields
        | _ => none
      rest.run t w c (env.set x found)
  | .ifNothing x block rest => match env.rows x with
      | none => none
      | some none => block.run t w c env
      | some (some _) => rest.run t w c env
  | .ifHolds cond block rest => do
      if ← cond.eval c env then block.run t w c env else rest.run t w c env
  | .change y x sets rest => match env.rows x with
      | some (some r) => do
          let new ← evalSets c env sets
          rest.run t w c (env.set y (some { r with sets := new ++ r.sets }))
      | _ => none
  | .save x answer => match env.rows x with
      | some (some r) => do return (← answer.eval env, some { id := r.id, sets := r.sets })
      | _ => none
  | .ret answer => do return (← answer.eval env, none)

/-! ## Writing -/

def Row.with (row : Row) (sets : List (Field × Val)) : Row :=
  fun f => (sets.lookup f).getD (row f)

/-- The rights for a write: each field it sets, on the row as it was and as it will be. -/
def Table.allows (t : Table) (w : World) (c : Caller) (write : Write) : Bool :=
  match w.rows write.id with
  | none => false
  | some row => write.sets.all fun s =>
      t.mayEdit w c row s.1 && t.mayEdit w c (row.with write.sets) s.1

def World.apply (w : World) (write : Write) : World :=
  { w with rows := fun n =>
      if n = write.id then (w.rows n).map (·.with write.sets) else w.rows n }

/-- A whole request: the answer, and what is stored afterwards. -/
def Proc.serve (t : Table) (w : World) (c : Caller) (input : Name → Val) (p : Proc) : Option (Reply × World) :=
  match p.run t w c { input, rows := fun _ => none } with
  | none => none
  | some (reply, none) => some (reply, w)
  | some (reply, some write) =>
      if t.allows w c write then some (reply, w.apply write)
      else some (.refused "You may not do this.", w)

end Roleplay
