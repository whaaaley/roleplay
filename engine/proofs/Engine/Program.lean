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

/-! ### `work`

Parameters: 0 at, 1 frame, 2 heap, 3 left. Locals: 4 top, 5 op, 6 n, 7 from, 8 to, 9 a, 10 b. -/

/-- What is done when the number of the step is `how`. -/
def step (how : UInt32) (does : Program) : Program :=
  .localGet 5 :: (if how = 0 then [.eqz] else [.const how, .eq]) ++ [.iff 0 0 does [] [] []]

def fixedStep : Program := [
  .localGet 4, .localGet 0, .load64 0, .store64 0, .localGet 0, .const 8, .add, .localSet 0, .localGet 4, .const 8, .add, .localSet 4, .br 1]

def nameStep : Program := [
  .localGet 4, .localGet 1, .localGet 0, .load32 0, .const 3, .shl, .add, .load64 0, .store64 0, .localGet 0, .const 4, .add, .localSet 0, .localGet 4, .const 8, .add,
  .localSet 4, .br 1]

def setStep : Program := [
  .localGet 4, .const 8, .sub, .localSet 4, .localGet 1, .localGet 0, .load32 0, .const 3, .shl, .add, .localGet 4, .load64 0, .store64 0, .localGet 0, .const 4, .add,
  .localSet 0, .br 1]

def jumpStep : Program := [
  .localGet 0, .const 4, .add, .localGet 0, .load32 0, .add, .localSet 0, .br 1]

def unlessStep : Program := [
  .localGet 4, .const 8, .sub, .localSet 4, .localGet 0, .load32 0, .localSet 6, .localGet 0, .const 4, .add, .localSet 0, .localGet 4, .load64 0, .eqzI64,
  .iff 0 0 [.localGet 0, .localGet 6, .add, .localSet 0] [] [] [], .br 1]

def textStep : Program := [
  .localGet 0, .load32 0, .localSet 6, .localGet 0, .const 4, .add, .localSet 0, .localGet 4, .localGet 6, .extendUI32, .constI64 32, .shlI64, .localGet 0, .extendUI32,
  .orI64, .store64 0, .localGet 0, .localGet 6, .const 2, .shl, .add, .localSet 0, .localGet 4, .const 8, .add, .localSet 4, .br 1]

def callStep : Program := [
  .localGet 0, .load32 0, .localSet 6, .localGet 1, .extendUI32, .constI64 32, .shlI64, .localGet 0, .const 4, .add, .extendUI32, .orI64, .localSet 9, .localGet 4,
  .localGet 6, .load32 0, .const 3, .shl, .sub, .localSet 1, .localGet 1, .localGet 6, .load32 4, .const 3, .shl, .add, .localSet 4, .localGet 4, .const 8, .add,
  .localGet 2, .gtU, .iff 0 0 [.const 0, .constI64 0, .ret] [] [] [], .localGet 4, .localGet 9, .store64 0, .localGet 4, .const 8, .add, .localSet 4, .localGet 6,
  .const 8, .add, .localSet 0, .br 1]

def backStep : Program := [
  .localGet 4, .const 8, .sub, .load64 0, .localSet 10, .localGet 1, .localGet 0, .load32 0, .const 3, .shl, .add, .load64 0, .localSet 9, .localGet 9, .eqzI64,
  .iff 0 0 [.const 1, .localGet 10, .ret] [] [] [], .localGet 1, .localGet 10, .store64 0, .localGet 1, .const 8, .add, .localSet 4, .localGet 9, .wrapI64, .localSet 0,
  .localGet 9, .constI64 32, .shrUI64, .wrapI64, .localSet 1, .br 1]

def listStep : Program := [
  .localGet 4, .const 8, .sub, .localSet 4, .localGet 4, .load64 0, .wrapI64, .localSet 6, .localGet 4, .load64 0, .constI64 32, .shlI64, .localSet 9, .localGet 4,
  .localGet 6, .const 3, .shl, .add, .localGet 2, .gtU, .iff 0 0 [.const 0, .constI64 0, .ret] [] [] [],
  .loop 0 0 [.localGet 6, .iff 0 0 [.localGet 6, .const 1, .sub, .localSet 6, .localGet 4, .const 8, .sub, .localSet 4, .localGet 2, .const 8, .sub, .localSet 2, .localGet 2, .localGet 4, .load64 0, .store64 0, .br 1] [] [] []] [] [],
  .localGet 4, .localGet 9, .localGet 2, .extendUI32, .orI64, .store64 0, .localGet 4, .const 8, .add, .localSet 4, .br 1]

def notStep : Program := [
  .localGet 4, .const 8, .sub, .localGet 9, .eqzI64, .extendUI32, .store64 0, .br 1]

def longStep : Program := [
  .localGet 4, .const 8, .sub, .localGet 9, .constI64 32, .shrUI64, .store64 0, .br 1]

def partStep : Program := [
  .localGet 4, .const 8, .sub, .localGet 9, .wrapI64, .localGet 0, .load32 0, .const 3, .shl, .add, .load64 0, .store64 0, .localGet 0, .const 4, .add, .localSet 0, .br 1]

def restStep : Program := [
  .localGet 4, .const 8, .sub, .localGet 9, .constI64 4294967288, .subI64, .store64 0, .br 1]

def digitsStep : Program := [
  .localGet 4, .const 84, .add, .localGet 2, .gtU, .iff 0 0 [.const 0, .constI64 0, .ret] [] [] [], .localGet 9, .localSet 10, .localGet 10, .constI64 0, .ltSI64,
  .iff 0 0 [.constI64 0, .localGet 10, .subI64, .localSet 10] [] [] [], .const 0, .localSet 6,
  .loop 0 0 [.localGet 2, .const 4, .sub, .localSet 2, .localGet 6, .const 1, .add, .localSet 6, .localGet 2, .const 48, .localGet 10, .constI64 10, .remUI64, .wrapI64, .add, .store32 0, .localGet 10, .constI64 10, .divUI64, .localSet 10, .localGet 10, .eqzI64, .eqz, .br_if 0] [] [],
  .localGet 9, .constI64 0, .ltSI64,
  .iff 0 0 [.localGet 2, .const 4, .sub, .localSet 2, .localGet 6, .const 1, .add, .localSet 6, .localGet 2, .const 45, .store32 0] [] [] [], .localGet 4, .const 8,
  .sub, .localGet 6, .extendUI32, .constI64 32, .shlI64, .localGet 2, .extendUI32, .orI64, .store64 0, .localGet 2, .const 4294967288, .and, .localSet 2, .br 1]

def addStep : Program := [
  .localGet 4, .const 8, .sub, .localGet 9, .localGet 10, .addI64, .store64 0, .br 1]

def subStep : Program := [
  .localGet 4, .const 8, .sub, .localGet 9, .localGet 10, .subI64, .store64 0, .br 1]

def mulStep : Program := [
  .localGet 4, .const 8, .sub, .localGet 9, .localGet 10, .mulI64, .store64 0, .br 1]

def divStep : Program := [
  .localGet 10, .eqzI64, .iff 0 0 [.const 0, .constI64 0, .ret] [] [] [], .localGet 4, .const 8, .sub, .localGet 9, .localGet 10, .divSI64, .store64 0, .br 1]

def modStep : Program := [
  .localGet 10, .eqzI64, .iff 0 0 [.const 0, .constI64 0, .ret] [] [] [], .localGet 4, .const 8, .sub, .localGet 9, .localGet 10, .remSI64, .store64 0, .br 1]

def equalStep : Program := [
  .localGet 4, .const 8, .sub, .localGet 9, .localGet 10, .eqI64, .extendUI32, .store64 0, .br 1]

def lessStep : Program := [
  .localGet 4, .const 8, .sub, .localGet 9, .localGet 10, .ltSI64, .extendUI32, .store64 0, .br 1]

def firstStep : Program := [
  .localGet 10, .localGet 9, .constI64 32, .shrUI64, .ltSI64,
  .iff 0 0 [.localGet 4, .const 8, .sub, .localGet 10, .constI64 32, .shlI64, .localGet 9, .wrapI64, .extendUI32, .orI64, .store64 0] [] [] [], .br 1]

def sameStep : Program := [
  .localGet 9, .constI64 32, .shrUI64, .wrapI64, .localSet 6, .localGet 9, .wrapI64, .localSet 7, .localGet 10, .wrapI64, .localSet 8, .localGet 4, .const 8, .sub,
  .constI64 1, .store64 0, .localGet 9, .localGet 10, .eqI64, .br_if 1, .localGet 4, .const 8, .sub, .constI64 0, .store64 0, .localGet 6, .localGet 10, .constI64 32,
  .shrUI64, .wrapI64, .ne, .br_if 1, .localGet 3, .localGet 6, .leU, .iff 0 0 [.const 0, .constI64 0, .ret] [] [] [], .localGet 3, .localGet 6, .sub, .localSet 3,
  .loop 0 0 [.localGet 6, .iff 0 0 [.localGet 7, .load32 0, .localGet 8, .load32 0, .ne, .br_if 3, .localGet 6, .const 1, .sub, .localSet 6, .localGet 7, .const 4, .add, .localSet 7, .localGet 8, .const 4, .add, .localSet 8, .br 1] [] [] []] [] [],
  .localGet 4, .const 8, .sub, .constI64 1, .store64 0, .br 1]

def joinStep : Program := [
  .localGet 0, .load32 0, .localSet 5, .localGet 0, .const 4, .add, .localSet 0, .localGet 5, .localGet 9, .constI64 32, .shrUI64, .wrapI64, .mul, .localSet 6,
  .localGet 5, .localGet 10, .constI64 32, .shrUI64, .wrapI64, .mul, .localSet 5, .localGet 6, .extendUI32, .localGet 5, .extendUI32, .addI64, .constI64 2, .shlI64,
  .localGet 4, .const 8, .add, .extendUI32, .addI64, .localGet 2, .extendUI32, .gtUI64, .iff 0 0 [.const 0, .constI64 0, .ret] [] [] [], .localGet 2, .localGet 6,
  .localGet 5, .add, .const 2, .shl, .sub, .const 4294967288, .and, .localSet 2, .localGet 2, .localSet 8, .localGet 9, .wrapI64, .localSet 7,
  .loop 0 0 [.localGet 6, .iff 0 0 [.localGet 8, .localGet 7, .load32 0, .store32 0, .localGet 6, .const 1, .sub, .localSet 6, .localGet 7, .const 4, .add, .localSet 7, .localGet 8, .const 4, .add, .localSet 8, .br 1] [] [] []] [] [],
  .localGet 10, .wrapI64, .localSet 7,
  .loop 0 0 [.localGet 5, .iff 0 0 [.localGet 8, .localGet 7, .load32 0, .store32 0, .localGet 5, .const 1, .sub, .localSet 5, .localGet 7, .const 4, .add, .localSet 7, .localGet 8, .const 4, .add, .localSet 8, .br 1] [] [] []] [] [],
  .localGet 4, .const 8, .sub, .localGet 9, .constI64 32, .shrUI64, .localGet 10, .constI64 32, .shrUI64, .addI64, .constI64 32, .shlI64, .localGet 2, .extendUI32,
  .orI64, .store64 0, .br 1]

def ready : Program := [
  .localGet 3, .eqz, .localGet 4, .const 8, .add, .localGet 2, .gtU, .or, .iff 0 0 [.const 0, .constI64 0, .ret] [] [] [], .localGet 3, .const 1, .sub, .localSet 3,
  .localGet 0, .load32 0, .localSet 5, .localGet 0, .const 4, .add, .localSet 0]

def takesOne : Program := [
  .localGet 4, .const 8, .sub, .load64 0, .localSet 9]

def takesTwo : Program := [
  .localGet 4, .const 8, .sub, .localSet 4, .localGet 9, .localSet 10, .localGet 4, .const 8, .sub, .load64 0, .localSet 9]

def workBody : Program :=
  ready ++ step 0 fixedStep ++ step 1 nameStep ++ step 2 setStep ++ step 3 jumpStep ++ step 4 unlessStep ++ step 5 textStep ++ step 6 callStep ++
  step 7 backStep ++ step 8 listStep ++ takesOne ++ step 9 notStep ++ step 10 longStep ++ step 11 partStep ++ step 12 restStep ++ step 13 digitsStep ++
  takesTwo ++ step 14 addStep ++ step 15 subStep ++ step 16 mulStep ++ step 17 divStep ++ step 18 modStep ++ step 19 equalStep ++ step 20 lessStep ++
  step 21 firstStep ++ step 22 sameStep ++
  step 23 joinStep

def workBefore : Program := [
  .localGet 1, .localGet 0, .load32 4, .const 3, .shl, .add, .localSet 4, .localGet 4, .const 8, .add, .localGet 2, .gtU,
  .iff 0 0 [.const 0, .constI64 0, .ret] [] [] [], .localGet 4, .constI64 0, .store64 0, .localGet 4, .const 8, .add, .localSet 4, .localGet 0, .const 8, .add,
  .localSet 0]

def workFunction : Function :=
  { params := [.i32, .i32, .i32, .i32], locals := [.i32, .i32, .i32, .i32, .i32, .i64, .i64],
    body := workBefore ++ [.loop 0 0 workBody [] []] ++ [.const 0, .constI64 0],
    results := [.i32, .i64] }

def engine : Module :=
  { funcs := [beginFunction, foundFunction, savedFunction, workFunction]
    memory := some { pagesMin := 1, pagesMax := none, data := [], is64 := false }
    memoryExports := [("memory", 0)]
    exports := [{ name := "begin", funcIdx := 0 }, { name := "found", funcIdx := 1 }, { name := "saved", funcIdx := 2 }, { name := "work", funcIdx := 3 }] }

theorem engine_is_source : Decoder.Wat.decode source = .ok engine := by
  cbv

/-- It has no import, no global and no table: it reaches nothing outside. What each call does to the memory stands below. -/
theorem reaches_nothing : engine.imports = [] ∧ engine.globals = [] ∧ engine.tables = [] := by
  decide

end Engine
