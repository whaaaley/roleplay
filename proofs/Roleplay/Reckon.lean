/-! A calculation: what it is, how it is written as numbers, and the steps it comes to. docs/file.md says the same in words, and src/packed/tree.go writes it. -/

namespace Roleplay.File

/-- One part of a calculation. A name is a place that gets a value. -/
inductive Tree where
  /-- a number of 64 bits, which is also `true`, `false`, `Nothing` or the value of an `enum` -/
  | fixed (bits : Nat)
  | text (letters : List Nat)
  | name (place : Nat)
  /-- `!`, `length`, `rest` or `asText`, by the number of its step -/
  | one (how : Nat) (of : Tree)
  | two (how : Nat) (left right : Tree)
  /-- `&&`: the right one is worked out only where the left one is true -/
  | both (left right : Tree)
  /-- one item of a list or one field of a set -/
  | part (place : Nat) (of : Tree)
  | call (function : Nat) (inputs : List Tree)
  | list (items : List Tree)
  /-- a name that only what stands behind it uses -/
  | bind (place : Nat) (is then_ : Tree)
  /-- each item for which all of `only` hold becomes `is` -/
  | keep (left item count : Nat) (of : Tree) (only : List Tree) (is : Tree)
  | sum (left item : Nat) (of is : Tree)
  /-- whether `is` holds for one item at least -/
  | some (left item : Nat) (of is : Tree)
  deriving Repr

inductive Line where
  | set (place : Nat) (is : Tree)
  | if_ (holds : Tree) (lines : List Line)
  | ret (is : Tree)
  deriving Repr

/-- What a value is that goes in or out, with its limits. A number of 64 bits stands here as its bits. -/
inductive Shape where
  | text (optional : Bool) (low high : Nat)
  | number (optional : Bool) (low high : Nat)
  | boolean (optional : Bool)
  | choice (optional : Bool) (names : List String)
  | list (optional : Bool) (low high : Nat) (item : Shape)
  | set (optional : Bool) (fields : List (String × Shape))
  deriving Repr

/-- A function, or the part of a procedure without a table that works something out. -/
structure Reckon where
  name : String
  takes : List (String × Shape)
  gives : Shape
  /-- how many places it has, with those of what goes in -/
  names : Nat
  /-- what it gives for each number that can go in, from the smallest on, when a test about every case says so -/
  cases : List Nat := []
  lines : List Line
  deriving Repr

/-! ## As numbers -/

def many {α : Type} (one : α → List Nat) (all : List α) : List Nat := all.length :: all.flatMap one
def word (s : String) : List Nat := many (fun c => [c.toNat]) s.toList

/-- A number of 64 bits, the lower half first. -/
def wide (bits : Nat) : List Nat := [bits % 2 ^ 32, bits / 2 ^ 32]

mutual
def Tree.words : Tree → List Nat
  | .fixed bits => 0 :: wide bits
  | .text letters => 1 :: letters.length :: letters
  | .name place => [2, place]
  | .one how of => 3 :: how :: of.words
  | .two how left right => 4 :: how :: (left.words ++ right.words)
  | .both left right => 12 :: (left.words ++ right.words)
  | .part place of => 5 :: place :: of.words
  | .call function inputs => 6 :: function :: inputs.length :: Tree.allWords inputs
  | .list items => 7 :: items.length :: Tree.allWords items
  | .bind place is then_ => 8 :: place :: (is.words ++ then_.words)
  | .keep left item count of only is => 9 :: left :: item :: count :: (of.words ++ only.length :: (Tree.allWords only ++ is.words))
  | .sum left item of is => 10 :: left :: item :: (of.words ++ is.words)
  | .some left item of is => 11 :: left :: item :: (of.words ++ is.words)
def Tree.allWords : List Tree → List Nat
  | [] => []
  | t :: more => t.words ++ Tree.allWords more
end

mutual
def Line.words : Line → List Nat
  | .set place is => 0 :: place :: is.words
  | .if_ holds lines => 1 :: (holds.words ++ lines.length :: Line.allWords lines)
  | .ret is => 2 :: is.words
def Line.allWords : List Line → List Nat
  | [] => []
  | l :: more => l.words ++ Line.allWords more
end

def flag (optional : Bool) : Nat := if optional then 1 else 0

mutual
def Shape.words : Shape → List Nat
  | .text optional low high => [flag optional, 0, low, high]
  | .number optional low high => flag optional :: 2 :: (wide low ++ wide high)
  | .boolean optional => [flag optional, 3]
  | .choice optional names => flag optional :: 4 :: many word names
  | .list optional low high item => flag optional :: 5 :: low :: high :: item.words
  | .set optional fields => flag optional :: 6 :: fields.length :: Shape.allWords fields
def Shape.allWords : List (String × Shape) → List Nat
  | [] => []
  | (name, shape) :: more => word name ++ shape.words ++ Shape.allWords more
end

def Reckon.words (r : Reckon) : List Nat :=
  let lines := many wide r.cases ++ r.lines.length :: Line.allWords r.lines
  word r.name ++ r.takes.length :: (Shape.allWords r.takes ++ r.gives.words ++ r.names :: lines.length :: lines)

/-! ## The steps

`begins` says for each function at which byte its steps begin. How far a jump goes is counted in bytes, from behind it. -/

/-- So many numbers back. -/
def back (numbers : Nat) : Nat := 2 ^ 32 - 4 * numbers

/-- Goes through the list at `left`. What is done with each item begins `loopHead` numbers behind the place where the next one begins. -/
def loopHead : Nat := 16
def loop (left item : Nat) (does : List Nat) : List Nat :=
  [1, left, 10, 4, 4 * (11 + does.length), 1, left, 11, 0, 2, item, 1, left, 12, 2, left] ++ does

mutual
def Tree.code (begins : List Nat) : Tree → List Nat
  | .fixed bits => 0 :: wide bits
  | .text letters => 5 :: letters.length :: letters
  | .name place => [1, place]
  | .one how of => of.code begins ++ [how]
  -- Two texts and two lists are put together by the same step, with what one item takes behind it.
  | .two how left right => left.code begins ++ right.code begins ++ if how = 23 ∨ how = 24 then [23, how - 22] else [how]
  -- Behind the right one it goes on past the `false` that stands there for the left one.
  | .both left right =>
      let right := right.code begins
      left.code begins ++ ([4, 4 * (right.length + 2)] ++ (right ++ [3, 12, 0, 0, 0]))
  | .part place of => of.code begins ++ [11, place]
  | .call function inputs => Tree.allCode begins inputs ++ [6, begins.getD function 0]
  | .list items => Tree.allCode begins items ++ 0 :: (wide items.length ++ [8])
  | .bind place is then_ => is.code begins ++ 2 :: place :: then_.code begins
  | .keep left item count of only is =>
      let only := Tree.onlyCode begins loopHead only
      let is := is.code begins
      of.code begins ++ [2, left, 0, 0, 0, 2, count] ++
        loop left item (only ++ is ++ [1, count, 0, 1, 0, 14, 2, count, 3, back (loopHead + only.length + is.length + 10)]) ++ [1, count, 8]
  | .sum left item of is =>
      let is := is.code begins
      of.code begins ++ [2, left, 0, 0, 0] ++ loop left item (is ++ [14, 3, back (loopHead + is.length + 3)])
  | .some left item of is =>
      let is := is.code begins
      of.code begins ++ [2, left] ++ loop left item (is ++ [4, back (loopHead + is.length + 2), 0, 1, 0, 3, 12]) ++ [0, 0, 0]
def Tree.allCode (begins : List Nat) : List Tree → List Nat
  | [] => []
  | t :: more => t.code begins ++ Tree.allCode begins more
/-- Goes on with the next item when one of these doesn't hold. `from_` is how far behind the place of the next one this begins. -/
def Tree.onlyCode (begins : List Nat) (from_ : Nat) : List Tree → List Nat
  | [] => []
  | t :: more =>
      let code := t.code begins
      code ++ 4 :: back (from_ + code.length + 2) :: Tree.onlyCode begins (from_ + code.length + 2) more
end

mutual
def Line.code (begins : List Nat) (names : Nat) : Line → List Nat
  | .set place is => is.code begins ++ [2, place]
  | .if_ holds lines =>
      let lines := Line.allCode begins names lines
      holds.code begins ++ 4 :: 4 * lines.length :: lines
  | .ret is => is.code begins ++ [7, names]
def Line.allCode (begins : List Nat) (names : Nat) : List Line → List Nat
  | [] => []
  | l :: more => l.code begins names ++ Line.allCode begins names more
end

def Reckon.code (r : Reckon) (begins : List Nat) : List Nat := r.takes.length :: r.names :: Line.allCode begins r.names r.lines

/-- At which byte each part begins, when the first one begins at this number. How long a code is doesn't depend on where it stands. -/
def placed : Nat → List Reckon → List Nat
  | _, [] => []
  | at_, r :: more => 4 * at_ :: placed (at_ + (r.code []).length) more

/-- The calculations, each with the text of `fails`, the functions, and the steps of all. `before` is how many numbers stand in front. -/
def reckoned (calculations : List (String × Reckon)) (functions : List Reckon) (before : Nat) : List Nat :=
  let heads := calculations.map (fun (fails, r) => word fails ++ r.words)
  let others := functions.map Reckon.words
  let begins := placed (before + 3 + ((heads ++ others).map (·.length + 1)).sum) (calculations.map (·.2) ++ functions)
  let called := begins.drop calculations.length
  let steps := (calculations.map (·.2) ++ functions).flatMap (·.code called)
  calculations.length :: ((heads.zip begins).flatMap (fun (head, at_) => head ++ [at_])) ++
    functions.length :: ((others.zip called).flatMap (fun (head, at_) => head ++ [at_])) ++ steps.length :: steps

end Roleplay.File
