import Roleplay.Read

/-! `lean --run Broken.lean <files>` breaks each file in many ways and looks whether the check notices. The first of each list is a mistake the compiler could make: the file is written anew around it, so only a rule can find it. Then each number of the file is changed by itself. Some of those are files of another program that is right, with another name, limit, type or fact, and it counts them. What the engine itself runs stands in the file twice, as lines and as code, so no single number can change that. -/

open Roleplay.File

/-- Changes the first line that this is about. -/
def Roleplay.File.Steps.change? (one : Steps → Option Steps) (s : Steps) : Steps :=
  match one s with
  | some new => new
  | none => match s with
    | .guard rest => .guard (rest.change? one)
    | .change row sets rest => .change row sets (rest.change? one)
    | s => s

def onSteps (one : Steps → Option Steps) (f : File) : File :=
  { f with procedures := f.procedures.map fun p => { p with steps := p.steps.change? one } }
def onProcedure (one : Procedure → Procedure) (f : File) : File := { f with procedures := f.procedures.map one }
def onTable (one : Roleplay.File.Table → Roleplay.File.Table) (f : File) : File := { f with tables := f.tables.map one }

/-- Makes the only table of a file so wide, and lets each procedure pick and set so many of its fields. A number that is reached already changes nothing. -/
def grown (columns picks sets : Nat) (f : File) : File :=
  let had := (f.tables[0]?.map (·.fields.length)).getD 0
  let more := columns - had
  let fresh := (List.range more).map (had + ·)
  { f with
    tables := f.tables.map fun t => { t with
      fields := t.fields ++ fresh.map fun i => { name := s!"more{i}", kind := { optional := false, of := .text 0 1000000 } }
      read := t.read ++ fresh.map fun _ => 1
      edit := t.edit ++ fresh.map fun _ => 1 }
    procedures := f.procedures.map fun p => { p with
      pick := p.pick ++ fresh.take (picks - p.pick.length)
      steps := p.steps.change? fun
        | .change row all rest => some (.change row (all ++ (fresh.take (sets - all.length)).map fun i => (i, 1)) rest)
        | _ => none } }

def called (length : Nat) : File → File :=
  onTable fun t => { t with fields := t.fields.modify (t.fields.length - 1) fun c => { c with name := String.ofList (List.replicate length 'a') } }

/-- The facts behind the first are the same question again, which is needless and right. -/
def facts (count : Nat) : File → File :=
  onTable fun t => { t with facts := t.facts ++ List.replicate (count - t.facts.length) (t.facts.headD (.holds 1)) }

/-- The limits, each at the most that it allows. All of these have to pass, or the mistakes with one more would be refused for another reason. -/
def allowed : List (String × (File → File)) := [
  ("100 fields in a table", grown 100 0 0), ("32 fields are picked", grown 60 32 0), ("32 fields are set", grown 60 0 32), ("a name of 64 letters", called 64), ("32 facts", facts 32)]

def breaks : List (String × (File → File)) := [
  ("a title gets the id", onSteps fun | .change row sets rest => some (.change row (sets.map fun s => (s.1, 0)) rest) | _ => none),
  ("the id is set", onSteps fun | .change row _ rest => some (.change row [(0, 0)] rest) | _ => none),
  ("the owner is set, on which a right rests", onSteps fun | .change row _ rest => some (.change row [(1, 0)] rest) | _ => none),
  ("a field is set that the table doesn't have", onSteps fun | .change row _ rest => some (.change row [(99, 1)] rest) | _ => none),
  ("a field is set twice", onSteps fun | .change row sets rest => some (.change row (sets ++ sets) rest) | _ => none),
  ("nobody looks for Nothing", onSteps fun | .guard rest => some rest | _ => none),
  ("Nothing is looked for twice", onSteps fun | .guard rest => some (.guard (.guard rest)) | _ => none),
  ("a row is saved that isn't there", onSteps fun | .save _ answer => some (.save 9 answer) | _ => none),
  ("the row is saved as it was read", onSteps fun | .save _ answer => some (.save 0 answer) | _ => none),
  ("an answer has a field that wasn't read", onSteps fun | .save row _ => some (.save row (.pick row [1])) | _ => none),
  ("an answer has a row that isn't there", onSteps fun | .save row _ => some (.save row (.pick 9 [0])) | _ => none),
  ("an answer has a field twice", onSteps fun | .save row _ => some (.save row (.pick row [0, 0])) | _ => none),
  ("only is gone", onProcedure fun p => { p with only := none }),
  ("only names another input", onProcedure fun p => { p with only := some 1 }),
  ("the row is found by a text", onProcedure fun p => { p with id := 1, only := some 1 }),
  ("the input may be longer than the field", onProcedure fun p => { p with takes := p.takes.map fun c => { c with kind := match c.kind.of with | .text low high => { c.kind with of := .text low (high + 1) } | _ => c.kind } }),
  ("the input may be Nothing and the field not", onProcedure fun p => { p with takes := p.takes.map fun c => { c with kind := { c.kind with optional := true } } }),
  ("two inputs have one name", onProcedure fun p => { p with takes := p.takes ++ p.takes }),
  ("nothing is asked for", onProcedure fun p => { p with pick := [] }),
  ("a field is asked for that the table doesn't have", onProcedure fun p => { p with pick := p.pick ++ [99] }),
  ("its table isn't there", onProcedure fun p => { p with table := 9 }),
  ("a right rests on a fact that isn't there", onTable fun t => { t with read := t.read.map (· + 2 ^ t.facts.length) }),
  ("there is a right to change the id", onTable fun t => { t with edit := 1 :: t.edit.tail }),
  ("a fact is about a text", onTable fun t => { t with facts := .holds (t.fields.length - 1) :: t.facts.tail }),
  ("a fact is about a row that is no person", onTable fun t => { t with facts := .holds 0 :: t.facts.tail }),
  ("a role has another name", onTable fun t => { t with facts := t.facts.map fun | .role _ f => .role "owner" f | .holds f => .role "reader" f | fact => fact }),
  ("a right goes through a field that isn't there", onTable fun t => { t with facts := t.facts.map fun | .through f _ => .through f "nobody" | .holds f => .through f "owner" | fact => fact }),
  ("no table says which of its fields hold a person", fun f => { f with people := [] }),
  ("a field has no rights", onTable fun t => { t with read := t.read.dropLast }),
  ("two fields have one name", onTable fun t => { t with fields := t.fields.map fun c => { c with name := "id" } }),
  ("the first field isn't the id", onTable fun t => { t with fields := t.fields.reverse }),
  ("two fields differ only in a capital", onTable fun t => { t with fields := t.fields.take 1 ++ (t.fields.drop 1).zipIdx.map fun (c, i) => { c with name := if i = 0 then "same" else if i = 1 then "samE" else c.name } }),
  ("a field has a character in its name that the database can't read", onTable fun t => { t with fields := t.fields.modify 1 fun c => { c with name := c.name.push (Char.ofNat 0) } }),
  ("a table has a quote in its name", fun f => { f with names := f.names ++ ["No\"te"], people := f.people ++ [[]] }),
  ("an input begins with a digit", onProcedure fun p => { p with takes := p.takes ++ [{ name := "1st", kind := { optional := false, of := .text 1 2 } }] }),
  ("101 fields in a table", grown 101 0 0), ("33 fields are picked", grown 60 33 0), ("33 fields are set", grown 60 0 33), ("a name of 65 letters", called 65), ("33 facts", facts 33),
  ("two tables differ only in a capital", fun f => { f with names := f.names ++ ["useR"], people := f.people ++ [[]] }),
  ("a table has the name of the one with the requests", fun f => { f with names := f.names ++ ["Request"], people := f.people ++ [[]] }),
  ("a field holds a person only in one of two places", fun f => { f with people := f.people.map (· ++ ["other"]) }),
  ("two tables have one name", fun f => { f with names := f.names.map fun _ => "User" })]

/-- What the engine runs, and for which table. The names, types and facts are for the glue, and aren't in here. -/
def runs (f : File) : List (Option (Nat × List Nat)) :=
  f.procedures.map fun p => f.tables[p.table]?.map fun t => (t.name, p.code t)

def main (arguments : List String) : IO UInt32 := do
  let mut wrong := false
  for path in arguments do
    let mut noticed := true
    let some words := numbers (← IO.FS.readBinFile path) | throw (.userError s!"{path} isn't made of numbers")
    let some f := read words | throw (.userError s!"{path} doesn't pass as it is")
    for (name, one) in breaks do
      let broken := one f
      if broken.words == f.words then IO.println s!"{path}: this changes nothing: {name}"; noticed := false
      if (read broken.words).isSome then IO.println s!"{path}: not noticed: {name}"; noticed := false
    for (name, one) in allowed do
      let wide := one f
      if wide.words == f.words || (read wide.words).isNone then IO.println s!"{path}: refused, and it is right: {name}"; noticed := false
    let mut tried := 0
    let mut others := 0
    for i in List.range words.length do
      for new in [words[i]! + 1, words[i]! - 1, 0, 2 ^ 32 - 1] do
        if new ≠ words[i]! then
          tried := tried + 1
          if let some g := read (words.set i new) then
            others := others + 1
            if runs g != runs f then IO.println s!"{path}: number {i} can be {new}, and the engine does something else"; noticed := false
    if noticed then IO.println s!"{path}: {breaks.length} mistakes refused. Of {tried} changed numbers, {others} make another program that is right, and none changes the code of the engine"
    else wrong := true
  return if wrong || arguments.isEmpty then 1 else 0
