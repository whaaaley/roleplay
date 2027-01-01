import Roleplay.Meaning

/-! What a program over several tables means: `read` by any unique fields, `every` over a list, and several writes of new rows and messages that stand one behind the other. This can be run.

It stands beside Language.lean and Meaning.lean, which know one table and `save`. What Theorems.lean proves for every program is about that smaller part, and not about this one. -/

namespace Roleplay.Several

/-- A message for one person, kept with the write. -/
structure Note where
  to : Val
  about : List (Field × Val)
  deriving DecidableEq, Repr

/-- What is stored: the rows of each table, and the messages that have to go out. -/
structure World where
  rows : Name → List Row
  notes : List Note

/-- Who asks, as in Meaning.lean, and the secrets that came with the request. Somebody without an account can bring one. -/
structure Caller extends Roleplay.Caller where
  brings : List Val := []

/-- Who has a right. A role is what its `take` finds in the other tables, for the value of a field. When it takes a secret, whoever brought that secret has the right, signed in or not. -/
inductive Who where
  | field (f : Field)
  | role (found : World → Val → List Val) (f : Field)
  | secret (found : World → Val → List Val) (f : Field)
  | caller (name : Name)
  | both (a b : Who)

structure Table where
  fields : List Field
  read : Field → List Who
  add : List Who
  attach : List Who
  /-- The fields that point to a row of another table, each with that table. -/
  points : List (Field × Name)
  unique : List Field

abbrev Tables := Name → Table

/-! ## Permissions -/

def me (c : Caller) : Val := match c.id with | some n => .ref n | none => .nothing

def Who.has (w : World) (c : Caller) (row : Row) : Who → Bool
  | .field f => c.id.isSome && row f == me c
  | .role found f => c.id.isSome && (found w (row f)).contains (me c)
  | .secret found f => (found w (row f)).any c.brings.contains
  | .caller name => c.is name
  | .both a b => a.has w c row && b.has w c row

def Table.mayRead (t : Table) (w : World) (c : Caller) (row : Row) (f : Field) : Bool :=
  (t.read f).any (·.has w c row)

/-! ## Reading -/

/-- The row whose fields have these values. The fields are unique together, so there is one at most. -/
def World.find (w : World) (table : Name) (values : List (Field × Val)) : Option Row :=
  (w.rows table).find? fun row => values.all fun (f, v) => row f == v

/-- `read`: the row, if it is there and the caller may read each field that `pick` or `where` names. -/
def World.look (w : World) (t : Tables) (c : Caller) (table : Name) (values : List (Field × Val)) (fields : List Field) : Option Row :=
  match w.find table values with
  | none => none
  | some row => if (t table).fields.any ((t table).mayRead w c row) && (fields ++ values.map (·.1)).all ((t table).mayRead w c row) then some row else none

/-! ## Programs -/

inductive Cond where
  | equal (a b : Expr)
  | not (c : Cond)
  /-- `every (x of xs, read table where { … } pick { … } != Nothing)` -/
  | everyFound (x xs : Name) (table : Name) (wher : List (Field × Expr)) (fields : List Field)

/-- One of several writes. -/
inductive Step where
  /-- `for (x of xs) saveOnce new table { … }` -/
  | addEach (x xs : Name) (table : Name) (sets : List (Field × Expr))
  /-- `notify xs about { … }` -/
  | notify (xs : Name) (about : List (Field × Expr))

inductive Proc where
  | read (x : Name) (table : Name) (wher : List (Field × Expr)) (fields : List Field) (rest : Proc)
  | ifNothing (x : Name) (block rest : Proc)
  | ifHolds (c : Cond) (block rest : Proc)
  | together (steps : List Step) (answer : Answer)
  | ret (answer : Answer)

/-- The input, single values and lists, and what each `read` found with the fields it named. -/
structure Env where
  input : Name → Val
  lists : Name → List Val
  rows : Name → Option (Option (List Field × Row))

def Env.item (env : Env) (x : Name) (v : Val) : Env := { env with input := fun y => if y = x then v else env.input y }
def Env.set (env : Env) (x : Name) (r : Option (List Field × Row)) : Env := { env with rows := fun y => if y = x then some r else env.rows y }

/-! ## Running

`none` means that the program asked for something that isn't there. -/

def eval (c : Caller) (env : Env) : Expr → Option Val
  | .lit v => some v
  | .param p => some (env.input p)
  | .me => some (me c)
  | .field x f => match env.rows x with
    | some (some (fields, row)) => if f ∈ fields then some (row f) else none
    | _ => none
  | .idOf x => match env.rows x with
    | some (some (fields, row)) => if "id" ∈ fields then some (row "id") else none
    | _ => none

def evalAll (c : Caller) (env : Env) : List (Field × Expr) → Option (List (Field × Val))
  | [] => some []
  | (f, e) :: more => do return (f, ← eval c env e) :: (← evalAll c env more)

def Cond.eval (t : Tables) (w : World) (c : Caller) (env : Env) : Cond → Option Bool
  | .equal a b => do return (← Several.eval c env a) == (← Several.eval c env b)
  | .not a => do return !(← a.eval t w c env)
  | .everyFound x xs table wher fields => do
      let found ← (env.lists xs).mapM fun v => do return (w.look t c table (← evalAll c (env.item x v) wher) fields).isSome
      return found.all id

/-- What all writes of a procedure will do, ready before the database gets it: the rows to add, each with its table, and the messages. -/
structure Plan where
  adds : List (Name × List (Field × Val))
  notes : List Note
  deriving DecidableEq, Repr

def Step.plan (c : Caller) (env : Env) : Step → Option Plan
  | .addEach x xs table sets => do return ⟨← (env.lists xs).mapM fun v => do return (table, ← evalAll c (env.item x v) sets), []⟩
  | .notify xs about => do
      let about ← evalAll c env about
      return ⟨[], (env.lists xs).map (⟨·, about⟩)⟩

def planAll (c : Caller) (env : Env) : List Step → Option Plan
  | [] => some ⟨[], []⟩
  | s :: more => do
      let a ← s.plan c env
      let b ← planAll c env more
      return ⟨a.adds ++ b.adds, a.notes ++ b.notes⟩

def Proc.run (t : Tables) (w : World) (c : Caller) (env : Env) : Proc → Option (Reply × Option Plan)
  | .read x table wher fields rest => do
      let values ← evalAll c env wher
      rest.run t w c (env.set x ((w.look t c table values fields).map (fields, ·)))
  | .ifNothing x block rest => match env.rows x with
      | none => none
      | some none => block.run t w c env
      | some (some _) => rest.run t w c env
  | .ifHolds cond block rest => do
      if ← cond.eval t w c env then block.run t w c env else rest.run t w c env
  | .together steps answer => do
      let plan ← planAll c env steps
      return (← answer.eval { input := env.input, rows := fun _ => none }, some plan)
  | .ret answer => do return (← answer.eval { input := env.input, rows := fun _ => none }, none)

/-! ## Writing -/

/-- A new row: the values it was given, a fresh id, and nothing in every other field. -/
def newRow (id : Val) (sets : List (Field × Val)) : Row := fun f => if f = "id" then id else (sets.lookup f).getD .nothing

/-- The rights for a new row: one to add it, and for each row it points to one to attach something there. -/
def mayAdd (t : Tables) (w : World) (c : Caller) (table : Name) (row : Row) : Bool :=
  (t table).add.any (·.has w c row) && (t table).points.all fun (f, other) =>
    match w.find other [("id", row f)] with
    | none => false
    | some target => (t other).attach.any (·.has w c target)

def Plan.allowed (t : Tables) (w : World) (c : Caller) (plan : Plan) : Bool :=
  plan.adds.all fun (table, sets) => mayAdd t w c table (newRow .nothing sets)

/-- `saveOnce`: where a row with the same unique fields is there, nothing happens. -/
def World.addOnce (t : Tables) (w : World) (table : Name) (row : Row) : World :=
  if (w.rows table).any fun old => (t table).unique.all fun f => old f == row f then w
  else { w with rows := fun name => if name = table then w.rows table ++ [row] else w.rows name }

/-- `fresh` gives each new row its id. -/
def World.apply (t : Tables) (fresh : Nat → Val) (w : World) (plan : Plan) : World :=
  let after := plan.adds.zipIdx.foldl (fun w ((table, sets), n) => w.addOnce t table (newRow (fresh n) sets)) w
  { after with notes := after.notes ++ plan.notes }

/-- A whole request: the answer, and what is stored afterwards. -/
def Proc.serve (t : Tables) (fresh : Nat → Val) (w : World) (c : Caller) (input : Name → Val) (lists : Name → List Val) (p : Proc) : Option (Reply × World) :=
  match p.run t w c { input, lists, rows := fun _ => none } with
  | none => none
  | some (reply, none) => some (reply, w)
  | some (reply, some plan) => if plan.allowed t w c then some (reply, w.apply t fresh plan) else some (.refused "You may not do this.", w)

end Roleplay.Several
