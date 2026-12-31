import Interpreter.Wasm.SmallStep
import Interpreter.Wasm.Decoder.ProofEval

/-! The instructions of `core/updateBookmark.wat`. `program_is_source` proves that Talos's decoder reads exactly these from the file, so a change of the file breaks the proofs. -/

kernel_decoder

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Core
open Wasm

def source : String := include_str "../../updateBookmark.wat"

/-- NotFound and Refused give no row, no title and no url. -/
def nothingBut (code : UInt32) : Program := [.const code, .constI64 0, .const 0, .const 0]

/-- Parameters: 0 me, 1 id, 2 newTitle, 3 there, 4 owner, 5 teamOwner, 6 role, 7 url. -/
def foundFunction : Function :=
  { params := [.i64, .i64, .i32, .i32, .i64, .i64, .i32, .i32], locals := [],
    body := [
      .localGet 0, .eqzI64, .localGet 3, .eqz, .or, .iff 0 0 (nothingBut 0 ++ [.ret]) [] [] [],
      .localGet 4, .localGet 0, .eqI64, .localGet 6, .const 2, .eq, .or,
      .iff 0 0 [.const 2, .localGet 1, .localGet 2, .localGet 7, .ret] [] [] [],
      .localGet 5, .localGet 0, .eqI64, .localGet 6, .const 1, .eq, .or, .iff 0 0 (nothingBut 1 ++ [.ret]) [] [] []]
      ++ nothingBut 0,
    results := [.i32, .i64, .i32, .i32] }

/-- Parameters: 0 outcome, 1 tries. -/
def savedFunction : Function :=
  { params := [.i32, .i32], locals := [],
    body := [
      .localGet 0, .eqz, .iff 0 0 [.const 0, .ret] [] [] [],
      .localGet 0, .const 1, .eq, .localGet 1, .const 3, .ltU, .and, .iff 0 0 [.const 1, .ret] [] [] [],
      .localGet 0, .const 1, .eq, .iff 0 0 [.const 2, .ret] [] [] [],
      .const 3],
    results := [.i32] }

def program : Module :=
  { funcs := [foundFunction, savedFunction]
    exports := [{ name := "found", funcIdx := 0 }, { name := "saved", funcIdx := 1 }] }

theorem program_is_source : Decoder.Wat.decode source = .ok program := by
  cbv

/-- It has no import, no memory, no global and no table: it reaches nothing outside, and has no place to keep anything between two calls. -/
theorem keeps_nothing : program.imports = [] ∧ program.memory = none ∧ program.globals = [] ∧ program.tables = [] := by
  decide

end Core
