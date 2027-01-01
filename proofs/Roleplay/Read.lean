import Roleplay.File

/-! Reads a file and checks it. How it is read needs no trust: a file counts only when what was read, written down once more, is the same numbers again. -/

namespace Roleplay.File

abbrev Reader (α : Type) := StateT (List Nat) Option α

namespace Reader

def next : Reader Nat := do
  match ← get with
  | n :: more => set more; return n
  | [] => none

def times {α : Type} (one : Reader α) : Nat → Reader (List α)
  | 0 => return []
  | n + 1 => return (← one) :: (← times one n)

/-- No list is longer than what is left, so a wrong number can't keep this busy. -/
def many {α : Type} (one : Reader α) : Reader (List α) := do
  let n ← next
  if n ≤ (← get).length then times one n else none

def word : Reader String := return String.ofList ((← many next).map Char.ofNat)

def kind : Reader Kind := do
  let optional ← next
  let what ← next
  let one ← next
  let two ← next
  return { optional := optional == 1, of := if what == 0 then .text one two else .row one }

def column : Reader Column := return { name := ← word, kind := ← kind }

def fact : Reader Fact := do
  let what ← next
  let field ← next
  let name ← word
  return if what == 0 then .holds field else if what == 1 then .through field name else .role name field

def table : Reader Table :=
  return { name := ← next, fields := ← many column, facts := ← many fact, read := ← many next, edit := ← many next }

def answer : Reader Answer := do
  if (← next) == 0 then return .notFound
  return .pick (← next) (← many next)

/-- `most` is how many lines there can be. -/
def steps : Nat → Reader Steps
  | 0 => none
  | most + 1 => do
    match ← next with
    | 0 => return .guard (← steps most)
    | 1 => return .change (← next) (← many (return (← next, ← next))) (← steps most)
    | 2 => return .save (← next) (← answer)
    | _ => return .ret (← answer)

def procedure (tables : List Table) : Reader Procedure := do
  let name ← word
  let fails ← word
  let takes ← many column
  let table ← next
  let id ← next
  let only ← next
  let pick ← many next
  let steps ← steps (← get).length
  let p : Procedure := { name, fails, takes, table, id, only := if only == 0 then none else some (only - 1), pick, steps }
  if let some t := tables[table]? then modify (·.drop (p.code t).length)
  return p

def wide : Reader Nat := return (← next) + 2 ^ 32 * (← next)

/-- `most` is how deep it can go. -/
def tree : Nat → Reader Tree
  | 0 => none
  | most + 1 => do
    match ← next with
    | 0 => return .fixed (← wide)
    | 1 => return .text (← many next)
    | 2 => return .name (← next)
    | 3 => return .one (← next) (← tree most)
    | 4 => return .two (← next) (← tree most) (← tree most)
    | 12 => return .both (← tree most) (← tree most)
    | 5 => return .part (← next) (← tree most)
    | 6 => return .call (← next) (← many (tree most))
    | 7 => return .list (← many (tree most))
    | 8 => return .bind (← next) (← tree most) (← tree most)
    | 9 => return .keep (← next) (← next) (← next) (← tree most) (← many (tree most)) (← tree most)
    | 10 => return .sum (← next) (← next) (← tree most) (← tree most)
    | _ => return .some (← next) (← next) (← tree most) (← tree most)

def line : Nat → Reader Line
  | 0 => none
  | most + 1 => do
    match ← next with
    | 0 => return .set (← next) (← tree (← get).length)
    | 1 => return .if_ (← tree (← get).length) (← many (line most))
    | _ => return .ret (← tree (← get).length)

def shape : Nat → Reader Shape
  | 0 => none
  | most + 1 => do
    let optional := (← next) == 1
    match ← next with
    | 0 => return .text optional (← next) (← next)
    | 2 => return .number optional (← wide) (← wide)
    | 3 => return .boolean optional
    | 4 => return .choice optional (← many word)
    | 5 => return .list optional (← next) (← next) (← shape most)
    | _ => return .set optional (← many (return (← word, ← shape most)))

/-- Behind it stands where its steps begin. -/
def reckon : Reader Reckon := do
  let name ← word
  let takes ← many (return (← word, ← shape (← get).length))
  let gives ← shape (← get).length
  let names ← next
  let _ ← next
  let cases ← many wide
  let lines ← many (line (← get).length)
  let _ ← next
  return { name, takes, gives, names, cases, lines }

def file : Reader File := do
  let _ ← next
  let names ← many word
  let people ← many (many word)
  let tables ← many table
  let procedures ← many (procedure tables)
  let calculations ← many (return (← word, ← reckon))
  return { names, people, tables, procedures, calculations, functions := ← many reckon }

end Reader

/-- The file that these numbers are, if they are one and it passes the check. -/
def read (words : List Nat) : Option File := do
  let (f, _) ← Reader.file.run words
  if f.words = words ∧ f.fits then some f else none

/-- Whatever was read is exactly what stands there, and has passed the check. -/
theorem read_is {words : List Nat} {f : File} (h : read words = some f) : f.words = words ∧ f.fits = true := by
  unfold read at h
  cases r : Reader.file.run words with
  | none => simp [r] at h
  | some found => simp only [r, Option.bind_eq_bind, Option.bind_some] at h; split at h <;> simp_all

/-- Four bytes are one number, the smallest first. -/
def numbers (bytes : ByteArray) : Option (List Nat) :=
  if bytes.size % 4 ≠ 0 then none else
    let at_ (i : Nat) : Nat := (bytes.get! i).toNat
    some ((List.range (bytes.size / 4)).map fun i => at_ (4 * i) + 256 * (at_ (4 * i + 1) + 256 * (at_ (4 * i + 2) + 256 * at_ (4 * i + 3))))

end Roleplay.File
