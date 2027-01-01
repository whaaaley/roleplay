import Roleplay.Reckon

/-! What a calculation comes to. Nothing here knows of a memory or of steps: that the engine gives the same stands in engine/proofs. -/

namespace Roleplay.File

/-- A value while it is worked with. A number stands as its 64 bits, a letter as its number, and a set as the list of its fields. -/
inductive Worth where
  | number (bits : UInt64)
  | text (letters : List UInt32)
  | list (items : List Worth)

def truth (b : Bool) : Worth := .number (if b then 1 else 0)

/-- `Nothing` is the smallest number there is. -/
def nothing : UInt64 := 0x8000000000000000

/-- The names of a function or a procedure. A name that has no value yet is `none`. -/
abbrev Places := List (Option Worth)

def Places.worth (p : Places) (place : Nat) : Option Worth := p[place]?.join

/-- A place outside makes the whole calculation mean nothing. -/
def Places.put (p : Places) (place : Nat) (w : Worth) : Option Places := if place < p.length then some (p.set place (some w)) else none

/-- The next round of a loop: the first item of `left` becomes `item`, and `left` keeps those behind it. `some none` is a loop with no item left. Both have to be places of their own. -/
def Places.round (p : Places) (left item : Nat) : Option (Option Places) := do
  match ← p.worth left with
  | .list [] => some none
  | .list (x :: more) => if left = item then none else some (some (← (← p.put item x).put left (.list more)))
  | _ => none

/-- The digits of a number, as letters. 48 is the letter 0. -/
def digits (n : Nat) : List Nat := if n < 10 then [48 + n] else digits (n / 10) ++ [48 + n % 10]

/-- A number as it is written, with 45, the minus, before one below zero. -/
def written (a : UInt64) : List Nat := if a.toInt64 < 0 then 45 :: digits (0 - a).toNat else digits a.toNat

/-- 9 is `!`, 10 `length`, 12 `rest` and 13 `asText`. -/
def one : Nat → Worth → Option Worth
  | 9, .number a => some (truth (a = 0))
  | 10, .text l => some (.number (.ofNat l.length))
  | 10, .list l => some (.number (.ofNat l.length))
  | 12, .list (_ :: more) => some (.list more)
  | 13, .number a => some (.text ((written a).map .ofNat))
  | _, _ => none

/-- 14 to 18 are `+ - * / %`, 19 and 22 `==`, 20 is `<`, 21 takes the first ones, and 23 and 24 put two together. Dividing goes toward zero, and dividing by zero means nothing. -/
def two : Nat → Worth → Worth → Option Worth
  | 14, .number a, .number b => some (.number (a + b))
  | 15, .number a, .number b => some (.number (a - b))
  | 16, .number a, .number b => some (.number (a * b))
  | 17, .number a, .number b =>
      if b = 0 ∨ (b = 0xFFFFFFFFFFFFFFFF ∧ a = nothing) then none else some (.number (Int64.ofInt (a.toInt64.toInt.tdiv b.toInt64.toInt)).toUInt64)
  | 18, .number a, .number b => if b = 0 then none else some (.number (Int64.ofInt (a.toInt64.toInt.tmod b.toInt64.toInt)).toUInt64)
  | 19, .number a, .number b => some (truth (a = b))
  | 19, .list _, .number b => if b = nothing then some (truth false) else none
  | 19, .number a, .list _ => if a = nothing then some (truth false) else none
  | 20, .number a, .number b => some (truth (a.toInt64 < b.toInt64))
  | 21, .text l, .number k => if k.toInt64 < 0 then none else some (.text (l.take k.toNat))
  | 21, .list l, .number k => if k.toInt64 < 0 then none else some (.list (l.take k.toNat))
  | 22, .text l, .text r => some (truth (l = r))
  | 22, .number a, .number b => if a = nothing ∧ b = nothing then some (truth true) else none
  | 22, .text _, .number b => if b = nothing then some (truth false) else none
  | 22, .number a, .text _ => if a = nothing then some (truth false) else none
  | 23, .text l, .text r => some (.text (l ++ r))
  | 24, .list l, .list r => some (.list (l ++ r))
  | _, _, _ => none

/-- Whether lines went on to the next one or gave their answer. -/
inductive Went where
  | on (places : Places)
  | answer (is : Worth)

section
variable (functions : List Reckon)

/- Each of these takes how deep it may go, since a function can call itself. `none` is a calculation that isn't through by then, or one that means nothing. -/
mutual
def Tree.worth : Nat → Places → Tree → Option (Worth × Places)
  | 0, _, _ => none
  | _ + 1, p, .fixed bits => some (.number (.ofNat bits), p)
  | _ + 1, p, .text letters => some (.text (letters.map .ofNat), p)
  | _ + 1, p, .name place => do some (← p.worth place, p)
  | n + 1, p, .one how of => do
      let (a, p) ← Tree.worth n p of
      some (← File.one how a, p)
  | n + 1, p, .two how left right => do
      let (a, p) ← Tree.worth n p left
      let (b, p) ← Tree.worth n p right
      some (← File.two how a b, p)
  | n + 1, p, .both left right => do
      match ← Tree.worth n p left with
      | (.number a, p) => if a = 0 then some (truth false, p) else Tree.worth n p right
      | _ => none
  | n + 1, p, .part place of => do
      match ← Tree.worth n p of with
      | (.list items, p) => some (← items[place]?, p)
      | _ => none
  | n + 1, p, .call function inputs => do
      let (given, p) ← Tree.worths n p inputs
      some (← Reckon.worth n (← functions[function]?) given, p)
  | n + 1, p, .list items => do
      let (items, p) ← Tree.worths n p items
      some (.list items, p)
  | n + 1, p, .bind place is then_ => do
      let (a, p) ← Tree.worth n p is
      Tree.worth n (← p.put place a) then_
  | n + 1, p, .keep left item count of only is => do
      let (a, p) ← Tree.worth n p of
      keeps n (← (← p.put left a).put count (.number 0)) left item count only is []
  | n + 1, p, .sum left item of is => do
      let (a, p) ← Tree.worth n p of
      sums n (← p.put left a) left item is 0
  | n + 1, p, .some left item of is => do
      let (a, p) ← Tree.worth n p of
      somes n (← p.put left a) left item is
def Tree.worths : Nat → Places → List Tree → Option (List Worth × Places)
  | 0, _, _ => none
  | _ + 1, p, [] => some ([], p)
  | n + 1, p, t :: more => do
      let (a, p) ← Tree.worth n p t
      let (b, p) ← Tree.worths n p more
      some (a :: b, p)
/-- What a function or a procedure gives for these inputs. Every other name begins without a value. -/
def Reckon.worth : Nat → Reckon → List Worth → Option Worth
  | 0, _, _ => none
  | n + 1, r, given => do
      if given.length = r.takes.length ∧ r.takes.length ≤ r.names then
        match ← Line.worths n (given.map some ++ List.replicate (r.names - given.length) none) r.lines with
        | .answer is => some is
        | .on _ => none
      else none
/-- `kept` is what came of the items before. `count` holds how many that are. -/
def keeps : Nat → Places → Nat → Nat → Nat → List Tree → Tree → List Worth → Option (Worth × Places)
  | 0, _, _, _, _, _, _, _ => none
  | n + 1, p, left, item, count, only, is, kept => do
      match ← p.round left item with
      | none =>
          match ← p.worth count with
          | .number c => if c = .ofNat kept.length then some (.list kept, p) else none
          | _ => none
      | some p =>
          match ← alls n p only with
          | (false, p) => keeps n p left item count only is kept
          | (true, p) =>
              let (a, p) ← Tree.worth n p is
              match ← p.worth count with
              | .number c => keeps n (← p.put count (.number (c + 1))) left item count only is (kept ++ [a])
              | _ => none
/-- Whether all of them hold. Behind the first one that doesn't, none is asked. -/
def alls : Nat → Places → List Tree → Option (Bool × Places)
  | 0, _, _ => none
  | _ + 1, p, [] => some (true, p)
  | n + 1, p, t :: more => do
      match ← Tree.worth n p t with
      | (.number a, p) => if a = 0 then some (false, p) else alls n p more
      | _ => none
def sums : Nat → Places → Nat → Nat → Tree → UInt64 → Option (Worth × Places)
  | 0, _, _, _, _, _ => none
  | n + 1, p, left, item, is, so => do
      match ← p.round left item with
      | none => some (.number so, p)
      | some p =>
          match ← Tree.worth n p is with
          | (.number a, p) => sums n p left item is (so + a)
          | _ => none
def somes : Nat → Places → Nat → Nat → Tree → Option (Worth × Places)
  | 0, _, _, _, _ => none
  | n + 1, p, left, item, is => do
      match ← p.round left item with
      | none => some (truth false, p)
      | some p =>
          match ← Tree.worth n p is with
          | (.number a, p) => if a = 0 then somes n p left item is else some (truth true, p)
          | _ => none
def Line.worth : Nat → Places → Line → Option Went
  | 0, _, _ => none
  | n + 1, p, .set place is => do
      let (a, p) ← Tree.worth n p is
      some (.on (← p.put place a))
  | n + 1, p, .if_ holds lines => do
      match ← Tree.worth n p holds with
      | (.number a, p) => if a = 0 then some (.on p) else Line.worths n p lines
      | _ => none
  | n + 1, p, .ret is => do
      let (a, _) ← Tree.worth n p is
      some (.answer a)
def Line.worths : Nat → Places → List Line → Option Went
  | 0, _, _ => none
  | _ + 1, p, [] => some (.on p)
  | n + 1, p, l :: more => do
      match ← Line.worth n p l with
      | .on p => Line.worths n p more
      | .answer is => some (.answer is)
end

end

end Roleplay.File
