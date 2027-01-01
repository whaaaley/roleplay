import Engine.Tests

/-! `lean --run Prove.lean <program> <tests> …` says for each test about every case whether Lean proves it, for one program or several. It ends with 0 when all files are right, also when a test isn't proven. The proof itself stands in `Engine/Tests.lean`, once for all programs.

What is proven is that each `expect` comes out wherever the conditions of its `if` are true. Whether they ever are, Lean doesn't say, and it runs no cases. So this is only half of the answer, and it says so. `scripts/proven` puts it together with what `roleplay test` found. -/

open Roleplay.File Engine

def one (program tests : String) : IO Unit := do
  let some words := numbers (← IO.FS.readBinFile program) | throw (.userError s!"{program} isn't made of numbers")
  let some f := read words | throw (.userError s!"{program}: this is no file of a checked program")
  let some all := (numbers (← IO.FS.readBinFile tests)).bind (readTests words) | throw (.userError s!"{tests}: these are no tests of {program}")
  IO.println s!"{program} with {tests}"
  for trial in all do
    match trial with
    | .beyond title why => IO.println s!"  {title}: not proven, since {why}"
    | .test test => match Engine.Test.said f test with
      | .proven => IO.println s!"  {test.title}: proven wherever its conditions hold"
      | .unsure expect => IO.println s!"  {test.title}: not proven, since its expect number {expect} doesn't follow"
      | .manyFacts => IO.println s!"  {test.title}: not proven, since its table asks for more than {Engine.most} facts"
      | .wrong => throw (.userError s!"{tests}: {test.title} isn't about this program")

def main (arguments : List String) : IO UInt32 := do
  let mut left := arguments
  repeat
    match left with
    | program :: tests :: more => one program tests; left := more
    | _ => break
  if arguments.isEmpty || !left.isEmpty then throw (.userError "name a program and its tests")
  return 0
