import Roleplay.Read

/-! A test about every case, as data: what the compiler writes for Lean to prove, and what it says. -/

namespace Roleplay.File

/-- A value in a test, besides the row that `given` names. -/
inductive Value where
  | nothing
  | text (s : String)
  /-- `asker.id` -/
  | asker
  /-- `article.owner`, with the name of the field, or `article.id` -/
  | field (name : Field)
  /-- a value that `given` names, by its place among them -/
  | given (place : Nat)
  deriving DecidableEq, Repr

inductive Holds where
  | equal (a b : Value)
  | not (a : Holds)
  | both (a b : Holds)
  | either (a b : Holds)
  deriving DecidableEq, Repr

inductive Expect where
  /-- `expect answer == { title: newTitle }` -/
  | gives (fields : List (Field × Value))
  | notFound
  | refused
  | worked
  | notWorked
  /-- `expect read Bookmark where { id: article.id } == article with { … }` -/
  | stored (sets : List (Field × Value))
  deriving DecidableEq, Repr

structure Test where
  title : String
  /-- which of the file's procedures is asked -/
  asks : Nat
  /-- what each input gets -/
  inputs : List Value
  /-- each `expect`, behind the conditions of every `if` it stands under -/
  expects : List (List Holds × Expect)
  deriving DecidableEq, Repr

/-- One case: everything a test about every case leaves open. What else is stored, and who has which role, is in the world. -/
structure Case where
  world : World
  asker : Nat
  checks : Name → Bool
  id : Nat
  row : Row
  given : Nat → Val

/-- The row is stored, and holds its own id. -/
def Case.valid (c : Case) : Prop := c.world.rows c.id = some c.row ∧ c.row "id" = .ref c.id

def Value.in_ (c : Case) : Value → Val
  | .nothing => .nothing
  | .text s => .text s
  | .asker => .ref c.asker
  | .field name => c.row name
  | .given place => c.given place

def Holds.in_ (c : Case) : Holds → Prop
  | .equal a b => a.in_ c = b.in_ c
  | .not a => ¬ a.in_ c
  | .both a b => a.in_ c ∧ b.in_ c
  | .either a b => a.in_ c ∨ b.in_ c

def Expect.in_ (c : Case) (t : Table) (reply : Reply) (after : World) : Expect → Prop
  | .gives fields => ∃ values, reply = .fields values ∧ values.length = fields.length ∧ ∀ f ∈ fields, values.lookup f.1 = some (f.2.in_ c)
  | .notFound => reply = .notFound
  | .refused => ∃ text, reply = .refused text
  | .worked => reply = .done ∨ ∃ values, reply = .fields values
  | .notWorked => reply ≠ .done ∧ ∀ values, reply ≠ .fields values
  | .stored sets => ∃ row, after.rows c.id = some row ∧
      ∀ f ∈ t.fields, row f.name = ((sets.lookup f.name).map (·.in_ c)).getD (c.row f.name)

/-- What each input gets, by its name. -/
def Procedure.gets (p : Procedure) (values : List Value) (c : Case) (name : Name) : Val :=
  (values.getD (p.takes.findIdx (·.name == name)) .nothing).in_ c

/-- A test holds in every case: the procedure answers, and each `expect` is true whose conditions are. -/
def Test.holds (test : Test) (p : Procedure) (t : Table) : Prop :=
  ∀ c : Case, c.valid → ∃ reply after,
    p.serves t c.world { id := some c.asker, is := c.checks } (p.gets test.inputs c) = some (.gives reply after) ∧
    ∀ e ∈ test.expects, (∀ q ∈ e.1, q.in_ c) → e.2.in_ c t reply after

/-! ## As numbers

The tests stand in a file of their own beside the one of the program, since the engine has no use for them. It begins with the whole file of that program, so that no test can be held against another one. -/

/-- A test about every case, or why the compiler can't write it down yet. -/
inductive Trial where
  | test (test : Test)
  | beyond (title why : String)
  deriving DecidableEq, Repr

def Value.words : Value → List Nat
  | .nothing => [0]
  | .text s => 1 :: word s
  | .asker => [2]
  | .field name => 3 :: word name
  | .given place => [4, place]

def Holds.words : Holds → List Nat
  | .equal a b => 0 :: (a.words ++ b.words)
  | .not a => 1 :: a.words
  | .both a b => 2 :: (a.words ++ b.words)
  | .either a b => 3 :: (a.words ++ b.words)

def pairs : List (Field × Value) → List Nat := many fun f => word f.1 ++ f.2.words

def Expect.words : Expect → List Nat
  | .gives fields => 0 :: pairs fields
  | .notFound => [1]
  | .refused => [2]
  | .worked => [3]
  | .notWorked => [4]
  | .stored sets => 5 :: pairs sets

def Trial.words : Trial → List Nat
  | .test t => 0 :: (word t.title ++ t.asks :: (many Value.words t.inputs ++ many (fun e => many Holds.words e.1 ++ e.2.words) t.expects))
  | .beyond title why => 1 :: (word title ++ word why)

/-- The number a file of tests begins with. -/
def testsVersion : Nat := 1

def trialWords (program : List Nat) (all : List Trial) : List Nat := testsVersion :: (many (fun n => [n]) program ++ many Trial.words all)

namespace Reader

def value : Reader Value := do
  match ← next with
  | 0 => return .nothing
  | 1 => return .text (← word)
  | 2 => return .asker
  | 3 => return .field (← word)
  | _ => return .given (← next)

/-- `most` is how deep it can go. -/
def holds : Nat → Reader Holds
  | 0 => none
  | most + 1 => do
    match ← next with
    | 0 => return .equal (← value) (← value)
    | 1 => return .not (← holds most)
    | 2 => return .both (← holds most) (← holds most)
    | _ => return .either (← holds most) (← holds most)

def pair : Reader (Field × Value) := return (← word, ← value)

def expect : Reader Expect := do
  match ← next with
  | 0 => return .gives (← many pair)
  | 1 => return .notFound
  | 2 => return .refused
  | 3 => return .worked
  | 4 => return .notWorked
  | _ => return .stored (← many pair)

def trial : Reader Trial := do
  let what ← next
  let title ← word
  if what ≠ 0 then return .beyond title (← word)
  let asks ← next
  let inputs ← many value
  let deep := (← get).length
  return .test { title, asks, inputs, expects := ← many (return (← many (holds deep), ← expect)) }

end Reader

/-- The tests that these numbers are, if they belong to this program. Written down once more, behind the program, they have to be the same numbers again. -/
def readTests (program words : List Nat) : Option (List Trial) := do
  let (all, _) ← (do let _ ← Reader.next; let _ ← Reader.many Reader.next; Reader.many Reader.trial : Reader (List Trial)).run words
  if trialWords program all = words then some all else none

theorem readTests_is {program words : List Nat} {all : List Trial} (h : readTests program words = some all) : trialWords program all = words := by
  unfold readTests at h
  cases r : (do let _ ← Reader.next; let _ ← Reader.many Reader.next; Reader.many Reader.trial : Reader (List Trial)).run words with
  | none => simp [r] at h
  | some found => simp only [r, Option.bind_eq_bind, Option.bind_some] at h; split at h <;> simp_all

/-! ## What is checked

A name that isn't there would say nothing, and a name that stands twice would hide that another one is missing. -/

def Value.fits (t : Table) : Value → Bool
  | .field name => t.fields.any (·.name == name)
  | _ => true

def Holds.fits (t : Table) : Holds → Bool
  | .equal a b => a.fits t && b.fits t
  | .not a => a.fits t
  | .both a b | .either a b => a.fits t && b.fits t

def pairsFit (t : Table) (all : List (Field × Value)) : Bool :=
  distinct (all.map (·.1)) && all.all fun f => t.fields.any (·.name == f.1) && f.2.fits t

def Expect.fits (t : Table) : Expect → Bool
  | .gives all | .stored all => pairsFit t all
  | _ => true

def Test.fits (test : Test) (p : Procedure) (t : Table) : Bool :=
  test.inputs.length == p.takes.length && test.inputs.all (·.fits t) && !test.expects.isEmpty &&
  test.expects.all fun e => e.1.all (·.fits t) && e.2.fits t

end Roleplay.File
