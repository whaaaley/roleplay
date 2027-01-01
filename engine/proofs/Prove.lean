import Engine.Tests

/-! `lean --run Prove.lean <program> <tests> …` says for each test about every case whether it is proven, for one program or several. It ends with 0 when all files are right, also when a test isn't proven. The proof itself stands in `Engine/Tests.lean`, once for all programs: what this calls proven holds in every case. -/

open Roleplay.File Engine

/-- Gives how many are proven, and of how many. -/
def one (program tests : String) : IO (Nat × Nat) := do
  let some f := (numbers (← IO.FS.readBinFile program)).bind read | throw (.userError s!"{program}: this is no file of a checked program")
  let some all := (numbers (← IO.FS.readBinFile tests)).bind readTests | throw (.userError s!"{tests}: this is no file of tests")
  IO.println tests
  let mut done := 0
  for trial in all do
    match trial with
    | .beyond title why => IO.println s!"  {title}: tried with 500 cases, since {why}"
    | .test test => match Engine.Test.said f test with
      | .proven => IO.println s!"  {test.title}: proven for every case"; done := done + 1
      | .unsure expect => IO.println s!"  {test.title}: tried with 500 cases, since no proof is found for its expect number {expect}"
      | .manyFacts => IO.println s!"  {test.title}: tried with 500 cases, since its table asks for more than {most} facts"
      | .wrong => throw (.userError s!"{tests}: {test.title} isn't about this program")
  return (done, all.length)

def main (arguments : List String) : IO UInt32 := do
  let mut left := arguments
  let mut done := 0
  let mut count := 0
  repeat
    match left with
    | program :: tests :: more =>
      let (proven, all) ← one program tests
      done := done + proven
      count := count + all
      left := more
    | _ => break
  if count = 0 || !left.isEmpty then throw (.userError "name a program and its tests, which have to be about every case")
  IO.println s!"{done} of {count} tests about every case are proven, and {count - done} need help"
  return 0
