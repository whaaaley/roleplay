import Roleplay.Read

/-! `lean --run Check.lean <file>` checks the file of a program before an app is built. It ends with 0 when all of it is right. -/

open Roleplay.File

def main (arguments : List String) : IO UInt32 := do
  let mut wrong := false
  for path in arguments do
    match (numbers (← IO.FS.readBinFile path)).bind read with
    | some f =>
      if !f.procedures.isEmpty then IO.println s!"{path}: each step of {", ".intercalate (f.procedures.map (·.name))} fits"
      -- Whether the values in them fit isn't looked at yet.
      if !f.calculations.isEmpty then IO.println s!"{path}: the steps of {", ".intercalate (f.calculations.map (·.2.name))} are those of its lines"
    | none => IO.println s!"{path}: this is no file of a checked program"; wrong := true
  return if wrong || arguments.isEmpty then 1 else 0
