import Roleplay.Worth

/-! Whether the values of a calculation fit: which limits each value has, whether what is done with it always works, and whether a function that calls itself gets to an end. It does the same as src/checker, on what stands in the file. `Accepts.lean` proves what this is good for. -/

namespace Roleplay.File

/-- The largest number of the language, and how far below zero one can go. -/
def most : Nat := 9007199254740991
def longest : Nat := 1000000

/-- No two are the same. -/
def distinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: more => !more.contains x && distinct more

/-- A name begins with a letter, and letters and digits follow, as in the language. A statement for the database has room for 64 of them. -/
def spelled (name : String) : Bool :=
  let plain (c : Char) := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
  name.length ≤ 64 && match name.toList with
  | [] => false
  | first :: more => plain first && more.all fun c => plain c || ('0' ≤ c && c ≤ '9')

/-- The whole number that 64 bits stand for. -/
def int (bits : UInt64) : Int := bits.toInt64.toInt

/-- What is known of a value. `maybe` says that it could be `Nothing`. A number with `high` below `low` is only that, or nobody ever gets there. -/
inductive Fit where
  /-- a place that a loop keeps for itself -/
  | any
  | number (maybe : Bool) (low high : Int) (notZero : Bool)
  | text (maybe : Bool) (low high : Nat)
  | list (maybe : Bool) (low high : Nat) (of : Fit)
  | set (maybe : Bool) (fields : List Fit)

def Fit.never : Fit := .number false 1 0 false
def Fit.missing : Fit := .number true 1 0 false
def Fit.yes : Fit := .number false 0 1 false

def Fit.maybe : Fit → Bool
  | .any => true
  | .number m .. | .text m .. | .list m .. | .set m _ => m

/-- The same, and maybe `Nothing` as well. -/
def Fit.or (also : Bool) : Fit → Fit
  | .any => .any
  | .number m l h z => .number (m || also) l h z
  | .text m l h => .text (m || also) l h
  | .list m l h of => .list (m || also) l h of
  | .set m fs => .set (m || also) fs

/-- The same where it isn't `Nothing`. -/
def Fit.sure : Fit → Fit
  | .any => .any
  | .number _ l h z => .number false l h z
  | .text _ l h => .text false l h
  | .list _ l h of => .list false l h of
  | .set _ fs => .set false fs

/-- It can only be `Nothing`. -/
def Fit.only : Fit → Bool
  | .number _ l h _ => h < l
  | _ => false

/-- Whether each value of the first is one of the second. The number says how deep it looks. -/
def Fit.into : Nat → Fit → Fit → Bool
  | 0, _, _ => false
  | _ + 1, _, .any => true
  | _ + 1, .number m l h z, .number m' l' h' z' => (!m || m') && (h < l || (l' ≤ l && h ≤ h' && (!z' || z || 0 < l || h < 0)))
  | _ + 1, .number m l h _, b => h < l && (!m || b.maybe)
  | _ + 1, .text m l h, .text m' l' h' => (!m || m') && l' ≤ l && h ≤ h'
  | n + 1, .list m l h of, .list m' l' h' of' => (!m || m') && l' ≤ l && h ≤ h' && (h == 0 || Fit.into n of of')
  | n + 1, .set m fs, .set m' fs' => (!m || m') && fs.length == fs'.length && (fs.zip fs').all fun (a, b) => Fit.into n a b
  | n + 1, .set m fs, .list m' l' h' of' => (!m || m') && l' ≤ fs.length && fs.length ≤ h' && fs.all fun a => Fit.into n a of'
  | _, _, _ => false

mutual
/-- One that has room for the values of both. -/
def Fit.join : Nat → Fit → Fit → Option Fit
  | 0, _, _ => none
  | _ + 1, .number m l h z, .number m' l' h' z' =>
      some (if h < l then .number (m || m') l' h' z' else if h' < l' then .number (m || m') l h z else .number (m || m') (min l l') (max h h') (z && z'))
  | _ + 1, .number m l h _, b => if h < l then some (b.or m) else none
  | _ + 1, a, .number m l h _ => if h < l then some (a.or m) else none
  | _ + 1, .text m l h, .text m' l' h' => some (.text (m || m') (min l l') (max h h'))
  | n + 1, .list m l h of, .list m' l' h' of' => do some (.list (m || m') (min l l') (max h h') (← Fit.join n of of'))
  | n + 1, .list m l h of, .set m' fs => do some (.list (m || m') (min l fs.length) (max h fs.length) (← Fit.join n of (← Fit.all n fs)))
  | n + 1, .set m' fs, .list m l h of => do some (.list (m' || m) (min fs.length l) (max fs.length h) (← Fit.join n (← Fit.all n fs) of))
  | n + 1, .set m fs, .set m' fs' =>
      if fs.length = fs'.length then do some (.set (m || m') (← Fit.each n fs fs'))
      else do some (.list (m || m') (min fs.length fs'.length) (max fs.length fs'.length) (← Fit.join n (← Fit.all n fs) (← Fit.all n fs')))
  | _, _, _ => none
/-- One for all items of a list. -/
def Fit.all : Nat → List Fit → Option Fit
  | 0, _ => none
  | _ + 1, [] => some .never
  | n + 1, a :: more => do Fit.join n a (← Fit.all n more)
def Fit.each : Nat → List Fit → List Fit → Option (List Fit)
  | 0, _, _ => none
  | n + 1, a :: as, b :: bs => do some ((← Fit.join n a b) :: (← Fit.each n as bs))
  | _, _, _ => some []
end

/-- How deep a shape can go, and how many items stand in one list that the program writes out. -/
def deep : Nat := 2000

/-- What a list has, when it is one: the fewest and the most items, and what each of them is. A list that the program writes out is known item by item, like a set. -/
def Fit.items : Fit → Option (Nat × Nat × Fit)
  | .list false l h of => some (l, h, of)
  | .set false fs => do some (fs.length, fs.length, ← Fit.all deep fs)
  | _ => none

mutual
def Shape.fit : Shape → Fit
  | .text o low high => .text o low high
  | .number o low high => .number o (int (.ofNat low)) (int (.ofNat high)) false
  | .boolean o => .number o 0 1 false
  | .choice o names => .number o 0 (names.length - 1) false
  | .list o low high item => .list o low high item.fit
  | .set o fields => .set o (Shape.fits fields)
def Shape.fits : List (String × Shape) → List Fit
  | [] => []
  | (_, shape) :: more => shape.fit :: Shape.fits more
end

/-- What is known of a value in a function. `below` says which of the things that went in it came from: it is no larger or longer than that one, and with `true` smaller or shorter. -/
structure Known where
  fit : Fit
  below : Option (Nat × Bool) := none

/-- What is known of each name. `none` is one that has no value yet. -/
abbrev Names := List (Option Known)

def Names.known (env : Names) (place : Nat) : Option Known := env[place]?.join

/-- A name gets its value only once. -/
def Names.put (env : Names) (place : Nat) (is : Known) : Option Names :=
  match env[place]? with
  | some none => some (env.set place (some is))
  | _ => none

/-! ## Numbers -/

/-- Limits that a number of the language can have. -/
def within (low high : Int) : Bool := -(most : Int) ≤ low && high ≤ most

/-- The smallest and the largest of some. -/
def least (a : Int) (all : List Int) : Int := all.foldl min a
def greatest (a : Int) (all : List Int) : Int := all.foldl max a

def corners (low high : Int) (all : List Int) : Option Fit :=
  let (low, high) := (least low all, greatest high all)
  if within low high then some (.number false low high false) else none

/-- By which numbers of the lower and the upper half something gets smallest or largest. -/
def ends (low high : Int) : List Int := [low, -1, 1, high].filter fun y => y ≠ 0 ∧ low ≤ y ∧ y ≤ high

/-- How many digits a number has, with its minus. -/
def width (n : Int) : Nat := (if n < 0 then 1 else 0) + (digits n.natAbs).length

/-- What comes of one value, by the number of its step. -/
def Fit.one (how : Nat) (of : Fit) : Option Fit :=
  match how, of with
  | 9, .number false _ _ _ => some .yes
  | 10, .text false l h => if h ≤ most then some (.number false l h false) else none
  | 10, of => do
      let (l, h, _) ← of.items
      if h ≤ most then some (.number false l h false) else none
  | 12, of => do
      let (l, h, item) ← of.items
      if 0 < l then some (.list false (l - 1) (h - 1) item) else none
  | 13, .number false l h _ =>
      if within l h then some (.text false (if l ≤ 0 ∧ 0 ≤ h then 1 else min (width l) (width h)) (max (width l) (width h))) else none
  | _, _ => none

/-- 14 to 18 are `+ - * / %`. Two that are held against each other have to be of one kind, or one of them is `Nothing`. -/
def Fit.two (how : Nat) (a b : Fit) : Option Fit :=
  match how, a, b with
  | 14, .number false l h _, .number false l' h' _ => corners (l + l') (h + h') []
  | 15, .number false l h _, .number false l' h' _ => corners (l - h') (h - l') []
  | 16, .number false l h _, .number false l' h' _ => corners (l * l') (l * l') [l * h', h * l', h * h']
  | 17, .number false l h _, .number false l' h' z =>
      if within l h && (z || 0 < l' || h' < 0) then
        match ends l' h' with
        | [] => some .never
        | y :: more => corners (l.tdiv y) (l.tdiv y) (h.tdiv y :: more.flatMap fun y => [l.tdiv y, h.tdiv y])
      else none
  | 18, .number false l h _, .number false l' h' z =>
      if within l h && (z || 0 < l' || h' < 0) then
        let most := max h' (-l') - 1
        some (.number false (max (min l 0) (-most)) (min (max h 0) most) false)
      else none
  | 19, .number .., .number .. => some .yes
  | 19, .list .., b | 19, .set .., b => if b.only then some .yes else none
  | 19, a, .list .. | 19, a, .set .. => if a.only then some .yes else none
  | 20, .number false _ _ _, .number false _ _ _ => some .yes
  | 21, .text false l h, .number false k k' _ => if 0 ≤ k then some (.text false (min l k.toNat) (min h k'.toNat)) else none
  | 21, a, .number false k k' _ => do
      let (l, h, item) ← a.items
      if 0 ≤ k then some (.list false (min l k.toNat) (min h k'.toNat) item) else none
  | 22, .text .., .text .. => some .yes
  | 22, .text .., b => if b.only then some .yes else none
  | 22, a, .text .. => if a.only then some .yes else none
  | 22, a, b => if a.only && b.only then some .yes else none
  | 23, .text false l h, .text false l' h' => if h + h' ≤ longest then some (.text false (l + l') (h + h')) else none
  | 24, a, b => do
      let (l, h, item) ← a.items
      let (l', h', item') ← b.items
      some (.list false (l + l') (h + h') (← Fit.join deep item item'))
  | _, _, _ => none

/-- What is smaller than something that goes in: what is left behind the first item, and less by at least 1. -/
def Known.less (how : Nat) (a : Known) (b : Fit) : Option (Nat × Bool) :=
  match how, a.fit, b with
  | 15, .number false _ _ _, .number false l _ _ => if 0 < l then a.below.map fun (i, _) => (i, true) else if l = 0 then a.below else none
  | _, _, _ => none

/-- What a call of a function gives, when that is known for what goes in. -/
abbrev Calls := Nat → List Known → Option Fit

section
variable (calls : Calls)

mutual
/-- What is known of a value, and `none` when something in it doesn't fit. -/
def Tree.known (env : Names) : Tree → Option Known
  | .fixed bits =>
      let bits := UInt64.ofNat bits
      if bits = nothing then .some { fit := .missing } else .some { fit := .number false (int bits) (int bits) false }
  | .text letters => if letters.length ≤ longest then .some { fit := .text false letters.length letters.length } else none
  | .name place => env.known place
  | .one how of => do
      let a ← of.known env
      .some { fit := ← a.fit.one how, below := if how = 12 then a.below.map fun (i, _) => (i, true) else none }
  | .two how left right => do
      let a ← left.known env
      let b ← right.known env
      .some { fit := ← Fit.two how a.fit b.fit, below := a.less how b.fit }
  | .both left right => do
      match (← left.known env).fit, (← right.known env).fit with
      | .number .., .number false low high _ => .some { fit := .number false (min 0 low) (max 0 high) false }
      | _, _ => none
  | .part place of => do
      match (← of.known env).fit with
      | .set false fields => .some { fit := ← fields[place]? }
      | .list false low _ item => if place < low then .some { fit := item } else none
      | _ => none
  | .call function inputs => do .some { fit := ← calls function (← Tree.allKnown env inputs) }
  | .list items => do .some { fit := .set false ((← Tree.allKnown env items).map (·.fit)) }
  | .bind place is then_ => do then_.known (← env.put place (← is.known env))
  | .keep left item count of only is => do
      let (l, h, inside) ← (← of.known env).fit.items
      let env ← (← (← env.put left { fit := .any }).put count { fit := .any }).put item { fit := inside }
      let _ ← Tree.truths env only
      .some { fit := .list false (if only.isEmpty then l else 0) h (← is.known env).fit }
  | .sum left item of is => do
      let (l, h, inside) ← (← of.known env).fit.items
      let env ← (← env.put left { fit := .any }).put item { fit := inside }
      match (← is.known env).fit with
      | .number false low high _ =>
          if within (min 0 (h * low)) (max 0 (h * high)) then .some { fit := .number false (min (l * low) (h * low)) (max (l * high) (h * high)) false } else none
      | _ => none
  | .some left item of is => do
      let (_, _, inside) ← (← of.known env).fit.items
      let env ← (← env.put left { fit := .any }).put item { fit := inside }
      match (← is.known env).fit with
      | .number .. => .some { fit := .yes }
      | _ => none
def Tree.allKnown (env : Names) : List Tree → Option (List Known)
  | [] => .some []
  | t :: more => do .some ((← t.known env) :: (← Tree.allKnown env more))
/-- Each of them is true or false. -/
def Tree.truths (env : Names) : List Tree → Option Unit
  | [] => .some ()
  | t :: more => do
      match (← t.known env).fit with
      | .number .. => Tree.truths env more
      | _ => none
end

/-! ## What an `if` rules out -/

/-- Zero at one end is ruled out like every other number there. -/
def Fit.closer (maybe : Bool) (low high : Int) (notZero : Bool) : Fit :=
  .number maybe (if notZero ∧ low = 0 then 1 else low) (if notZero ∧ high = 0 then -1 else high) notZero

/-- What is known of the first when both are the same. -/
def Fit.equal (a b : Fit) : Fit :=
  match a, b with
  | .number m l h z, .number m' l' h' z' => Fit.closer (m && m') (max l l') (min h h') (z || z')
  | .text m l h, .text m' l' h' => if max l l' ≤ min h h' then .text (m && m') (max l l') (min h h') else a
  | a, b => if b.only then .missing else a

/-- What is known of the first when they aren't. -/
def Fit.other (a b : Fit) : Fit :=
  if b.only then (if b.maybe then a.sure else a) else
  match a, b with
  | .number m l h z, .number false l' h' _ =>
      if l' = h' then Fit.closer m (if l = l' then l + 1 else l) (if h = l' then h - 1 else h) (z || l' = 0) else a
  | .text m l h, .text false _ 0 => if max l 1 ≤ h then .text m (max l 1) h else a
  | a, _ => a

/-- What is known of a list or a text once one knows whether it is empty. -/
def Fit.filled (a : Fit) (holds : Bool) : Fit :=
  match a, holds with
  | .list false l h of, true => if max l 1 ≤ h then .list false (max l 1) h of else a
  | .list false l h of, false => if l = 0 then .list false 0 0 of else .list false l h of
  | .text false l h, true => if max l 1 ≤ h then .text false (max l 1) h else a
  | .text false l _, false => if l = 0 then .text false 0 0 else a
  | a, _ => a

/-- A name, or a field reached from one, is known better from here on. -/
def Names.refine (env : Names) : Tree → (Fit → Fit) → Names
  | .name place, better => match env.known place with
    | some k => env.set place (some { k with fit := better k.fit })
    | none => env
  | .part field of, better => env.refine of fun
    | .set false fields => .set false (fields.modify field better)
    | fit => fit
  | _, _ => env

/-- What is known where this condition holds, or where it doesn't. Where `&&` doesn't hold, nobody knows which side it was. -/
def Names.narrow (env : Names) : Tree → Bool → Names
  | .one 9 of, holds => env.narrow of !holds
  | .one 10 of, holds => env.refine of (·.filled holds)
  | .both left right, true => (env.narrow left true).narrow right true
  | .two 20 left right, holds => match left.known calls env, right.known calls env with
    | some { fit := .number false l h z, .. }, some { fit := .number false l' h' z', .. } =>
        if holds then (env.refine left fun a => a.equal (.number false l (min h (h' - 1)) z)).refine right fun b => b.equal (.number false (max l' (l + 1)) h' z')
        else (env.refine left fun a => a.equal (.number false (max l l') h z)).refine right fun b => b.equal (.number false l' (min h h') z')
    | _, _ => env
  | .two how left right, holds => if how = 19 ∨ how = 22 then
      match left.known calls env, right.known calls env with
      | some a, some b => if holds then (env.refine left (·.equal b.fit)).refine right (·.equal a.fit)
          else (env.refine left (·.other b.fit)).refine right (·.other a.fit)
      | _, _ => env
    else env
  | _, _ => env

mutual
/-- No value is within these limits. -/
def Fit.empty : Fit → Bool
  | .number false low high _ => high < low
  | .set false fields => Fit.oneEmpty fields
  | _ => false
def Fit.oneEmpty : List Fit → Bool
  | [] => false
  | f :: more => f.empty || Fit.oneEmpty more
end

/-- Something known of a name can't be, so nobody gets there. -/
def Names.dead (env : Names) : Bool := env.any fun
  | some k => k.fit.empty
  | none => false

mutual
/-- Each way through these lines ends in a `return` with a value that fits. -/
def Line.right (env : Names) (gives : Fit) : List Line → Bool
  | [] => false
  | .set place is :: more => match (is.known calls env).bind (env.put place) with
    | some env => Line.right env gives more
    | none => false
  | .if_ holds lines :: more => match holds.known calls env with
    | some { fit := .number .., .. } => ((env.narrow calls holds true).dead || Line.right (env.narrow calls holds true) gives lines) && ((env.narrow calls holds false).dead || Line.right (env.narrow calls holds false) gives more)
    | _ => false
  | .ret is :: _ => match is.known calls env with
    | some k => k.fit.into deep gives
    | none => false
end

end

/-! ## Functions -/

/-- How a function can be called, and what it gives then. -/
structure Sign where
  takes : List Fit
  gives : Fit

def Reckon.sign (r : Reckon) : Sign := { takes := Shape.fits r.takes, gives := r.gives.fit }

/-- What is known when it begins. -/
def Sign.env (s : Sign) (names : Nat) : Names :=
  s.takes.zipIdx.map (fun (fit, i) => some { fit, below := some (i, false) }) ++ List.replicate (names - s.takes.length) none

def Sign.takesThese (s : Sign) (those : List Known) : Bool :=
  s.takes.length == those.length && (those.zip s.takes).all fun (k, fit) => k.fit.into deep fit

/-- A function calls those in front of it, and itself when what goes in at `by_` got smaller or shorter. -/
def allowed (functions : List Reckon) (itself : Nat) (signs : List Sign) (by_ : Nat) : Calls := fun function those =>
  if function < itself then do
    let s := (← functions[function]?).sign
    if s.takesThese those then some s.gives else none
  else if function = itself ∧ itself < functions.length ∧ (those[by_]?.bind (·.below)) = some (by_, true) then (signs.find? (·.takesThese those)).map (·.gives)
  else none

/-- What a function with a test about every case gives in each of them, one after the other from the smallest number on. -/
def Reckon.signs (r : Reckon) : List Sign :=
  match r.cases, r.sign.takes with
  | [], _ => [r.sign]
  | cases, [.number false low _ _] => cases.zipIdx.map fun (is, i) =>
      { takes := [.number false (low + i) (low + i) false], gives := .number false (int (.ofNat is)) (int (.ofNat is)) false }
  | _, _ => []

/-- The cases are all there are. -/
def Reckon.complete (r : Reckon) : Bool :=
  r.cases.isEmpty || match r.sign.takes with
    | [.number false low high _] => low + r.cases.length == high + 1 && r.signs.all fun s => s.gives.into deep r.sign.gives
    | _ => false

mutual
/-- Limits that a value of the language can have. -/
def Shape.right : Shape → Bool
  | .text _ low high => low ≤ high && high ≤ longest
  | .number _ low high => let (low, high) := (int (.ofNat low), int (.ofNat high)); low ≤ high && within low high
  | .boolean _ => true
  | .choice _ names => !names.isEmpty && distinct names && names.all spelled
  | .list _ low high item => low ≤ high && high ≤ most && item.right
  | .set _ fields => distinct (fields.map (·.1)) && Shape.allRight fields
def Shape.allRight : List (String × Shape) → Bool
  | [] => true
  | (name, shape) :: more => spelled name && shape.right && Shape.allRight more
end

/-- It stands at this place among the functions. A calculation stands behind all of them, so it can't call itself. -/
def Reckon.fits (functions : List Reckon) (itself : Nat) (r : Reckon) : Bool :=
  spelled r.name && distinct (r.takes.map (·.1)) && Shape.allRight r.takes && r.gives.right && r.takes.length ≤ r.names && r.names ≤ 2 ^ 20 && r.complete &&
  (List.range (r.takes.length + 1)).any fun by_ => r.signs.all fun s => Line.right (allowed functions itself r.signs by_) (s.env r.names) s.gives r.lines

end Roleplay.File
