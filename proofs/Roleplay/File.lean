import Roleplay.Compiles
import Roleplay.Only
import Roleplay.Reckon

/-! The file of a checked program: what it holds, how it is written as numbers, what is checked before an app is built, and what it means. The engine runs these numbers, and docs/file.md says the same in words. -/

namespace Roleplay.File

/-! ## What it holds -/

/-- The type of a field or an input. A table is its place among the names. -/
inductive Of where
  | text (low high : Nat)
  | row (table : Nat)
  deriving DecidableEq, Repr

structure Kind where
  optional : Bool
  of : Of
  deriving DecidableEq, Repr

structure Column where
  name : String
  kind : Kind
  deriving DecidableEq, Repr

/-- What a right can ask about a row. A field is its place in the table. -/
inductive Fact where
  /-- `owner`: this field holds who asks. -/
  | holds (field : Nat)
  /-- `team.owner`: this field points to a row, and that field of it holds who asks. -/
  | through (field : Nat) (name : String)
  /-- `editor(team)`: who asks has this role in the row that this field points to. -/
  | role (name : String) (field : Nat)
  deriving DecidableEq, Repr

/-- A table that a procedure reads. Its first field is the id. `read` and `edit` have one number for each field, in which bit `i` says that fact `i` gives the right. -/
structure Table where
  name : Nat
  fields : List Column
  facts : List Fact
  read : List Nat
  edit : List Nat
  deriving DecidableEq, Repr

/-- Row 0 is the one that was read, and each `with` makes the next one. -/
inductive Answer where
  | notFound
  | pick (row : Nat) (fields : List Nat)
  deriving DecidableEq, Repr

/-- The lines behind the `read`. -/
inductive Steps where
  /-- `if (found == Nothing) return NotFound` -/
  | guard (rest : Steps)
  /-- `const updated = found with { … }`: from which row, and which field gets which input -/
  | change (row : Nat) (sets : List (Nat × Nat)) (rest : Steps)
  /-- `save updated`, and the `return` behind it -/
  | save (row : Nat) (answer : Answer)
  | ret (answer : Answer)
  deriving DecidableEq, Repr

structure Procedure where
  name : String
  fails : String
  takes : List Column
  /-- which of the file's tables it reads -/
  table : Nat
  /-- which input is the id of the row it reads -/
  id : Nat
  /-- `only: edits … where { id }`: by which input the row is named that it may change -/
  only : Option Nat
  pick : List Nat
  steps : Steps
  deriving DecidableEq, Repr

/-- `names` are all tables of the program, and `people` the fields of each that hold a person. Those that no procedure reads have no more than that here. -/
structure File where
  names : List String
  people : List (List String)
  tables : List Table
  procedures : List Procedure
  /-- procedures that touch no table, each with the text of `fails`, and the functions that are called -/
  calculations : List (String × Reckon)
  functions : List Reckon
  deriving Repr

/-! ## As numbers -/

def Kind.words (k : Kind) : List Nat :=
  (if k.optional then 1 else 0) :: match k.of with
    | .text low high => [0, low, high]
    | .row table => [1, table, 0]
def Column.words (c : Column) : List Nat := word c.name ++ c.kind.words
def Fact.words : Fact → List Nat
  | .holds field => 0 :: field :: word ""
  | .through field name => 1 :: field :: word name
  | .role name field => 2 :: field :: word name
def Table.words (t : Table) : List Nat :=
  t.name :: (many Column.words t.fields ++ many Fact.words t.facts ++ many (fun r => [r]) t.read ++ many (fun r => [r]) t.edit)

def Answer.words : Answer → List Nat
  | .notFound => [0]
  | .pick row fields => 1 :: row :: many (fun f => [f]) fields
def Steps.words : Steps → List Nat
  | .guard rest => 0 :: rest.words
  | .change row sets rest => 1 :: row :: (many (fun s => [s.1, s.2]) sets ++ rest.words)
  | .save row answer => 2 :: row :: answer.words
  | .ret answer => 3 :: answer.words

/-! ### The code for the engine

The names are gone in it. Each field behind `pick` became its rights, and each row what was set in it so far. -/

/-- For each row what was set in it, the newest first. -/
abbrev Rows := List (List (Nat × Nat))

def right (rights : List Nat) (field : Nat) : Nat := rights.getD field 0

/-- Where a field of a row comes from: 0 is the database, and from 1 on it is an input. -/
def origin (sets : List (Nat × Nat)) (field : Nat) : Nat :=
  match sets.lookup field with
  | some input => input + 1
  | none => 0

def Answer.code (rows : Rows) : Answer → List Nat
  | .notFound => [0]
  | .pick row fields => 3 :: many (fun f => [f, origin (rows.getD row []) f]) fields

def Steps.code (t : Table) (rows : Rows) : Steps → List Nat
  | .guard rest => 1 :: rest.code t rows
  | .change row sets rest => rest.code t (rows ++ [sets ++ rows.getD row []])
  | .save row answer => 2 :: (many (fun s => [right t.edit s.1, s.1, s.2]) (rows.getD row []) ++ answer.code rows)
  | .ret answer => answer.code rows

def Procedure.code (p : Procedure) (t : Table) : List Nat :=
  many (fun f => [right t.read f]) p.pick ++ p.steps.code t [[]]

def Procedure.words (p : Procedure) (tables : List Table) : List Nat :=
  word p.name ++ word p.fails ++ many Column.words p.takes ++
  p.table :: p.id :: (match p.only with | none => 0 | some input => input + 1) ::
  (many (fun f => [f]) p.pick ++ p.steps.words ++
    match tables[p.table]? with
    | some t => p.code t
    | none => [])

/-- The number a file begins with. It changes with each change of this layout. -/
def version : Nat := 2

def File.front (f : File) : List Nat :=
  version :: (many word f.names ++ many (many word) f.people ++ many Table.words f.tables ++ many (·.words f.tables) f.procedures)
def File.words (f : File) : List Nat := f.front ++ reckoned f.calculations f.functions f.front.length

/-! ## What is checked -/

/-- No two are the same. -/
def distinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: more => !more.contains x && distinct more

/-- Every value of `b` is one of `a`. -/
def Kind.takes (a b : Kind) : Bool :=
  (a.optional || !b.optional) && match a.of, b.of with
    | .text low high, .text low' high' => low ≤ low' && high' ≤ high
    | .row t, .row u => t == u
    | _, _ => false

def Kind.fits (names : List String) (k : Kind) : Bool :=
  match k.of with
  | .text low high => low ≤ high
  | .row t => t < names.length

def Fact.field : Fact → Nat
  | .holds f | .through f _ | .role _ f => f

/-- What is known of all tables: their names, and the fields of each that hold a person. -/
structure Outline where
  names : List String
  people : List (List String)

/-- The glue finds these two roles by itself, in the table `TeamMember`. How a role is found in general isn't in the file yet. -/
def roles : List String := ["reader", "editor"]

def Fact.fits (all : Outline) (t : Table) (fact : Fact) : Bool :=
  match t.fields[fact.field]? with
  | some { kind := { of := .row to, .. }, .. } => match fact with
    | .holds _ => all.names[to]? == some "User"
    | .through _ name => (all.people.getD to []).contains name && name != "" && !name.contains '.'
    | .role name _ => roles.contains name && all.names[to]? == some "Team" &&
        (all.people.getD (all.names.findIdx (· == "TeamMember")) []).contains "user"
  | _ => false

def Table.fits (all : Outline) (t : Table) : Bool :=
  t.name < all.names.length && distinct (t.fields.map (·.name)) &&
  t.fields[0]? == some { name := "id", kind := { optional := false, of := .row t.name } } &&
  t.fields.all (·.kind.fits all.names) && t.facts.all (·.fits all t) && t.facts.length ≤ 32 &&
  t.read.length == t.fields.length && t.edit.length == t.fields.length &&
  (t.read ++ t.edit).all (· < 2 ^ t.facts.length) && right t.edit 0 == 0

def Answer.fits (pick : List Nat) (seen : Bool) (rows : Rows) : Answer → Bool
  | .notFound => true
  | .pick row fields => seen && row < rows.length && !fields.isEmpty && distinct fields &&
      fields.all fun f => pick.contains f || ((rows.getD row []).lookup f).isSome

/-- `seen` says that the row was held against Nothing. A right doesn't rest on a field that is set here, so it is the same before and after. Only texts can be set, since one who points to a row needs the right `attach` there, and no fact in here says who has it. -/
def Steps.fits (t : Table) (p : Procedure) (seen : Bool) (rows : Rows) : Steps → Bool
  | .guard rest => !seen && rest.fits t p true rows
  | .change row sets rest =>
      seen && row < rows.length && !sets.isEmpty && distinct ((sets ++ rows.getD row []).map (·.1)) &&
      sets.all (fun s => s.1 ≠ 0 && !(t.facts.map Fact.field).contains s.1 &&
        match t.fields[s.1]?, p.takes[s.2]? with
        | some { kind := { of := .text low high, optional }, .. }, some input => Kind.takes { optional, of := .text low high } input.kind
        | _, _ => false) &&
      rest.fits t p seen (rows ++ [sets ++ rows.getD row []])
  | .save row answer => seen && row < rows.length && !(rows.getD row []).isEmpty && p.only == some p.id && answer.fits p.pick seen rows
  | .ret answer => answer.fits p.pick seen rows

def Procedure.fits (names : List String) (tables : List Table) (p : Procedure) : Bool :=
  p.name != "" && distinct (p.takes.map (·.name)) && p.takes.all (·.kind.fits names) &&
  (match p.only with | some input => input == p.id | none => true) &&
  match tables[p.table]? with
  | none => false
  | some t =>
    (p.takes[p.id]?.map (·.kind)) == some { optional := false, of := .row t.name } &&
    !p.pick.isEmpty && distinct p.pick && p.pick.all (· < t.fields.length) && p.steps.fits t p false [[]]

/-- The database takes `title` and `Title` for the same name, so no two may differ only in that. -/
def clear (names : List String) : Bool := distinct (names.map String.toLower)

/-- How many fields all `with` set. -/
def Steps.sets : Steps → Nat
  | .guard rest => rest.sets
  | .change _ sets rest => sets.length + rest.sets
  | .save _ _ | .ret _ => 0

/-- A name begins with a letter, and letters and digits follow, as in the language. A statement for the database has room for 64 of them. -/
def spelled (name : String) : Bool :=
  let plain (c : Char) := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
  name.length ≤ 64 && match name.toList with
  | [] => false
  | first :: more => plain first && more.all fun c => plain c || ('0' ≤ c && c ≤ '9')

/-- The names can stand in a database, where `request` is the table of the glue. And where a table is here in full, it has the same fields with a person as the list of all tables says. No table and no save is wider than the database takes. -/
def File.agrees (f : File) : Bool :=
  f.names.all spelled && f.people.all (·.all spelled) && f.tables.all (·.fields.all (spelled ·.name)) &&
  f.tables.all (·.fields.length ≤ 100) && f.procedures.all (fun p => p.pick.length ≤ 32 && p.steps.sets ≤ 32) &&
  f.procedures.all (fun p => spelled p.name && p.takes.all (spelled ·.name)) &&
  clear f.names && !(f.names.map String.toLower).contains "request" &&
  f.tables.all fun t => clear (t.fields.map (·.name)) &&
    f.people[t.name]? == some ((t.fields.tail.filter fun c => match c.kind.of with
      | .row to => f.names[to]? == some "User"
      | _ => false).map (·.name))

/-- How many numbers a file has at most, which makes one megabyte. -/
def largest : Nat := 262144

/-- The whole check: each name is there, each step fits its types, each right is one of the table's, and each number fits into 32 bits. -/
def File.fits (f : File) : Bool :=
  distinct f.names && f.people.length == f.names.length && distinct (f.tables.map (·.name)) && distinct (f.procedures.map (·.name)) &&
  f.words.length ≤ largest &&
  f.tables.all (·.fits { names := f.names, people := f.people }) && f.procedures.all (·.fits f.names f.tables) && f.words.all (· < 2 ^ 32) && f.agrees

/-! ## What it means

Each part becomes one of `Language.lean`, where the promises of the language are proven. -/

/-- The name of a row in a procedure. -/
def rowName (row : Nat) : Name := String.ofList (List.replicate row '\'')

def Table.column (t : Table) (field : Nat) : Field := (t.fields[field]?.map (·.name)).getD ""

def Fact.who (t : Table) : Fact → Who
  | .holds f => .field (t.column f)
  | .through f name => .role ("." ++ name) (t.column f)
  | .role name f => .role name (t.column f)

/-- The rights whose bits are set. -/
def among (t : Table) (rights : Nat) : List Who :=
  (t.facts.zipIdx.filter fun fact => rights.testBit fact.2).map (·.1.who t)

def Table.means (t : Table) : Roleplay.Table where
  fields := t.fields.map (·.name)
  read f := among t (right t.read (t.fields.findIdx (·.name == f)))
  edit f := among t (right t.edit (t.fields.findIdx (·.name == f)))

def Procedure.input (p : Procedure) (i : Nat) : Name := (p.takes[i]?.map (·.name)).getD ""

def Answer.means (t : Table) : Answer → Roleplay.Answer
  | .notFound => .notFound
  | .pick row fields => .pick (rowName row) (fields.map t.column)

/-- `next` is the number of the row that the next `with` makes. -/
def Steps.means (t : Table) (p : Procedure) (next : Nat) : Steps → Proc
  | .guard rest => .ifNothing (rowName 0) (.ret .notFound) (rest.means t p next)
  | .change row sets rest =>
      .change (rowName next) (rowName row) (sets.map fun s => (t.column s.1, .param (p.input s.2))) (rest.means t p (next + 1))
  | .save row answer => .save (rowName row) (answer.means t)
  | .ret answer => .ret (answer.means t)

def Procedure.means (p : Procedure) (t : Table) : Proc :=
  .read (rowName 0) (.param (p.input p.id)) (p.pick.map t.column) (p.steps.means t p 1)

/-- What comes back: a visitor is told to sign in before anything is read, since every right in here needs to know who asks. -/
inductive Outcome where
  | signedOut
  | gives (reply : Reply) (after : World)

def Procedure.serves (p : Procedure) (t : Table) (w : World) (c : Caller) (input : Name → Val) : Option Outcome :=
  if c.id = none then some .signedOut
  else ((p.means t).serve t.means w c input).map fun (reply, after) => .gives reply after

end Roleplay.File
