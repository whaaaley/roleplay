import Interpreter.Wasm.SmallStep
import Interpreter.Wasm.Decoder.ProofEval

/-! The instructions of `engine/engine.wat`. `engine_is_source` proves that Talos's decoder reads exactly these from the file, so a change of the file breaks the proofs. -/

kernel_decoder

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Engine
open Wasm

def source : String := include_str "../../engine.wat"

def only (code : UInt32) : Program := [.const code, .const 0, .ret]

/-- `at` goes on by so many bytes. -/
def onward (bytes : UInt32) : Program := [.localGet 0, .const bytes, .add, .localSet 0]
def oneLess : Program := [.localGet 3, .const 1, .sub, .localSet 3]

/-- One of the rights that stand at `at` is among the facts, or this is done. -/
def withoutRight (what : Program) : Program := [.localGet 0, .load32 0, .localGet 2, .and, .eqz, .iff 0 0 what [] [] []]

/-- Locals: 0 at, 1 there, 2 facts, 3 left, 4 list. -/
def picksBody : Program := [.localGet 3, .iff 0 0 (withoutRight [.const 0, .localSet 1] ++ onward 4 ++ oneLess ++ [.br 1]) [] [] []]
def stepsBody : Program := [
  .localGet 0, .load32 0, .const 1, .eq,
  .iff 0 0 ([.localGet 1, .eqz, .iff 0 0 (only 0) [] [] []] ++ onward 4 ++ [.br 1]) [] [] []]
def setsBody : Program := [.localGet 3, .iff 0 0 (withoutRight (only 1) ++ onward 12 ++ oneLess ++ [.br 1]) [] [] []]

def afterSets : Program := [.const 2, .localGet 4]
def afterSteps : Program := [
  .localGet 0, .load32 0, .eqz, .iff 0 0 (only 0) [] [] [],
  .localGet 0, .load32 0, .const 3, .eq, .iff 0 0 [.const 3, .localGet 0, .const 4, .add, .ret] [] [] [],
  .localGet 0, .const 4, .add, .localSet 4,
  .localGet 4, .load32 0, .localSet 3] ++ onward 8 ++ [.loop 0 0 setsBody [] []] ++ afterSets
def afterPicks : Program := [.loop 0 0 stepsBody [] []] ++ afterSteps

def beginFunction : Function :=
  { params := [.i64], locals := [], body := [.localGet 0, .constI64 0, .neI64], results := [.i32] }

def foundFunction : Function :=
  { params := [.i32, .i32, .i32], locals := [.i32, .i32],
    body := [.localGet 0, .load32 0, .localSet 3] ++ onward 4 ++ [.loop 0 0 picksBody [] []] ++ afterPicks,
    results := [.i32, .i32] }

/-- Parameters: 0 outcome, 1 tries. -/
def savedFunction : Function :=
  { params := [.i32, .i32], locals := [],
    body := [
      .localGet 0, .eqz, .iff 0 0 [.const 0, .ret] [] [] [],
      .localGet 0, .const 1, .eq, .localGet 1, .const 3, .ltU, .and, .iff 0 0 [.const 1, .ret] [] [] [],
      .localGet 0, .const 1, .eq, .iff 0 0 [.const 2, .ret] [] [] [],
      .const 3],
    results := [.i32] }

def engine : Module :=
  { funcs := [beginFunction, foundFunction, savedFunction]
    memory := some { pagesMin := 1, pagesMax := none, data := [], is64 := false }
    memoryExports := [("memory", 0)]
    exports := [{ name := "begin", funcIdx := 0 }, { name := "found", funcIdx := 1 }, { name := "saved", funcIdx := 2 }] }

theorem engine_is_source : Decoder.Wat.decode source = .ok engine := by
  cbv

/-- It has no import, no global and no table: it reaches nothing outside. That it leaves its memory as it was stands with each call below. -/
theorem reaches_nothing : engine.imports = [] ∧ engine.globals = [] ∧ engine.tables = [] := by
  decide

end Engine
