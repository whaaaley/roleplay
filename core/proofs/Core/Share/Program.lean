import Core.Program

/-! The instructions of `core/sendShare.wat`. `program_is_source` proves that Talos's decoder reads exactly these from the file. -/

kernel_decoder

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Core.Share
open Wasm

def source : String := include_str "../../../sendShare.wat"

/-- Every other answer gives no title and no url. -/
def only (code : UInt32) : Program := [.const code, .const 0, .const 0, .ret]

/-- Locals: 0 me, 1 member, 2 id, 3 message, 4 there, 5 owner, 6 title, 7 url, 8 count, 9 at, 10 end, 11 out. -/
def everyBody : Program := [
  .localGet 9, .localGet 10, .ltU,
  .iff 0 0 [.localGet 9, .load32 8, .eqz, .iff 0 0 (only 1) [] [] [], .localGet 9, .const 16, .add, .localSet 9, .br 1] [] [] []]

def forBody : Program := [
  .localGet 9, .localGet 10, .ltU,
  .iff 0 0 [
    .localGet 11, .localGet 2, .store64 0,
    .localGet 11, .localGet 0, .store64 8,
    .localGet 11, .localGet 9, .load64 0, .store64 16,
    .localGet 11, .localGet 3, .store32 24,
    .localGet 9, .const 16, .add, .localSet 9,
    .localGet 11, .const 32, .add, .localSet 11, .br 1] [] [] []]

def ending : Program := [.const 3, .localGet 6, .localGet 7]

def afterEvery : Program := [
  .localGet 1, .eqz, .iff 0 0 (only 2) [] [] [],
  .const 0, .localSet 9, .const 1024, .localSet 11,
  .loop 0 0 forBody [] []] ++ ending

def foundFunction : Function :=
  { params := [.i64, .i32, .i64, .i32, .i32, .i64, .i32, .i32, .i32], locals := [.i32, .i32, .i32],
    body := [
      .localGet 0, .eqzI64, .localGet 4, .eqz, .or, .localGet 5, .localGet 0, .neI64, .or, .iff 0 0 (only 0) [] [] [],
      .localGet 8, .const 4, .shl, .localSet 10,
      .loop 0 0 everyBody [] []] ++ afterEvery,
    results := [.i32, .i32, .i32] }

def program : Module :=
  { funcs := [foundFunction, savedFunction]
    exports := [{ name := "found", funcIdx := 0 }, { name := "saved", funcIdx := 1 }]
    memory := some { pagesMin := 1, pagesMax := none, data := [], is64 := false }
    memoryExports := [("memory", 0)] }

theorem program_is_source : Decoder.Wat.decode source = .ok program := by
  cbv

/-- It has no import, no global and no table, and one memory: it reaches nothing outside, and keeps nothing but what stands in that memory. -/
theorem reaches_nothing : program.imports = [] ∧ program.globals = [] ∧ program.tables = [] := by
  decide

end Core.Share
