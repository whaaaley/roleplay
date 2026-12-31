/-! The small part of the language the first proofs are about: one table with its permissions, and procedures with `read`, `if`, `with`, `save` and `return`. -/

namespace Roleplay

abbrev Field := String
abbrev Name := String

inductive Val where
  | nothing
  | text (s : String)
  | number (n : Int)
  | ref (id : Nat)
  deriving DecidableEq, Repr

/-- Who has a right: `owner`, `editor(team)`, `member`, or two of these with `&&`. -/
inductive Who where
  | field (f : Field)
  | role (name : Name) (f : Field)
  | caller (name : Name)
  | both (a b : Who)

/-- A table: its fields, and behind each field who may read and who may edit it. A comma in the program is one more item in the list. -/
structure Table where
  fields : List Field
  read : Field → List Who
  edit : Field → List Who

/-- A value in a program. `field` is `found.title`, and `idOf` is `found.id`. -/
inductive Expr where
  | lit (v : Val)
  | param (p : Name)
  | me
  | field (x : Name) (f : Field)
  | idOf (x : Name)
  deriving DecidableEq

inductive Cond where
  | equal (a b : Expr)
  | not (c : Cond)
  | and (a b : Cond)
  | or (a b : Cond)

inductive Answer where
  | done
  | notFound
  | refused (text : String)
  | pick (x : Name) (fields : List Field)

/-- The lines of a procedure, each with what follows it. A `save` is followed by a `return`, since there is one write at most and nothing that can fail after it. -/
inductive Proc where
  /-- `const x = read bookmark where { id: e } pick { … }` -/
  | read (x : Name) (id : Expr) (fields : List Field) (rest : Proc)
  /-- `if (x == Nothing)`, with its block and what comes after it -/
  | ifNothing (x : Name) (block rest : Proc)
  | ifHolds (c : Cond) (block rest : Proc)
  /-- `const y = x with { … }` -/
  | change (y x : Name) (sets : List (Field × Expr)) (rest : Proc)
  | save (x : Name) (answer : Answer)
  | ret (answer : Answer)

end Roleplay
