import Roleplay.Read

/-! `lean --run Refused.lean <file>` writes functions that the checker refuses into the file of a program all the same, and looks whether Lean refuses them too. They are the examples of src/repl/testdata/functions.txt and lists.txt. Each stands beside one that differs in as little as possible and is right, so that none is refused for another reason. What isn't in the tree can't be told apart here, such as a number where `true` or `false` belongs: both are numbers there. -/

open Roleplay.File

abbrev T := Roleplay.File.Tree

def bits (n : Int) : Nat := (UInt64.ofInt n).toNat
def num (low high : Int) : Shape := .number false (bits low) (bits high)
def txt (low high : Nat) : Shape := .text false low high
def nums (low high : Nat) (from_ to_ : Int) : Shape := .list false low high (num from_ to_)
def i (n : Int) : T := .fixed (bits n)
def s (letters : String) : T := .text (letters.toList.map (·.toNat))
def n : T := .name 0
def m : T := .name 1
def no : T → T := .one 9
def len : T → T := .one 10
def rest : T → T := .one 12
def first : T → T := .part 0
def and_ : T → T → T := .both
def or_ (a b : T) : T := no (and_ (no a) (no b))
def same : T → T → T := .two 19
def below_ : T → T → T := .two 20
def missing : T := .fixed nothing.toNat

instance : Add T := ⟨.two 14⟩
instance : Sub T := ⟨.two 15⟩
instance : Mul T := ⟨.two 16⟩
instance : Div T := ⟨.two 17⟩

/-- A function with so many names, those of what goes in among them. -/
def fn (name : String) (takes : List Shape) (gives : Shape) (names : Nat) (lines : List Line) : Reckon :=
  { name, takes := takes.zipIdx.map fun (shape, at_) => (s!"in{at_}", shape), gives, names, lines }

def greeting : Reckon := fn "greeting" [txt 1 200] (txt 8 207) 1 [.ret (.two 23 (.two 23 (s "Hello ") n) (s "!"))]
def lone (takes : List Shape) (gives : Shape) (lines : List Line) : List Reckon := [fn "lone" takes gives 6 lines]
def greets (gives : Shape) (is : T) : List Reckon := [greeting, fn "asks" [] gives 0 [.ret is]]
def numbers : Shape := nums 0 50 0 100
def zero (is : T) : Line := .if_ (same is (i 0)) [.ret (i 0)]
/-- A list is empty when its length isn't anything but 0. -/
def empty (is : T) : Line := .if_ (no (len is)) [.ret (i 0)]

/-- What is wrong, a file with it, and one without. -/
def examples : List (String × List Reckon × List Reckon) := [
  ("a text is too short for what it goes into", greets (txt 0 207) (.call 0 [s ""]), greets (txt 0 207) (.call 0 [s "a"])),
  ("a number goes in where a text belongs", greets (txt 0 207) (.call 0 [i 3]), greets (txt 0 207) (.call 0 [s "3"])),
  ("two values go in where one belongs", greets (txt 0 207) (.call 0 [s "a", s "b"]), greets (txt 0 207) (.call 0 [s "a"])),
  ("a text may be too long for what it goes into", [greeting, fn "asks" [txt 1 200] (txt 0 300) 1 [.ret (.call 0 [.call 0 [n]])]], [greeting, fn "asks" [txt 1 200] (txt 0 300) 1 [.ret (.call 0 [n])]]),
  ("no function stands there", greets (txt 0 207) (.call 7 [s "a"]), greets (txt 0 207) (.call 0 [s "a"])),
  ("it calls itself with the same number", lone [num 0 9] (num 0 9) [zero n, .ret (.call 0 [n])], lone [num 0 9] (num 0 9) [zero n, .ret (.call 0 [n - i 1])]),
  ("it calls itself with the same number under another name", lone [num 0 9] (num 0 9) [zero n, .set 1 (n - i 0), .ret (.call 0 [m])], lone [num 0 9] (num 0 9) [zero n, .set 1 (n - i 1), .ret (.call 0 [m])]),
  ("it calls itself with a number below the smallest", lone [num 0 9] (num 0 9) [.ret (.call 0 [n - i 1])], lone [num 0 9] (num 0 9) [zero n, .ret (.call 0 [n - i 1])]),
  ("a smaller number goes in at another place", lone [num 0 9, num 0 9] (num 0 9) [zero n, zero m, .ret (.call 0 [m, n - i 1])], lone [num 0 9, num 0 9] (num 0 9) [zero n, zero m, .ret (.call 0 [n - i 1, m])]),
  ("once the first number gets smaller and once the second", lone [num 0 3, num 0 9] (num 0 9) [zero n, zero m, .if_ (below_ (i 5) m) [.ret (.call 0 [n - i 1, m])], .ret (.call 0 [n, m - i 1])],
    lone [num 0 3, num 0 9] (num 0 9) [zero n, zero m, .if_ (below_ (i 5) m) [.ret (.call 0 [n, m - i 1])], .ret (.call 0 [n, m - i 1])]),
  ("a product gets too large", lone [num 0 18] (num 1 6402373705728000) [.if_ (same n (i 0)) [.ret (i 1)], .ret (n * .call 0 [n - i 1])], lone [num 0 18] (num 1 6402373705728000) [.if_ (same n (i 0)) [.ret (i 1)], .ret (.call 0 [n - i 1])]),
  ("twice a number gets too large", lone [num 0 9000000000000000] (num 0 9007199254740991) [.ret (n * i 2)], lone [num 0 4500000000000000] (num 0 9007199254740991) [.ret (n * i 2)]),
  ("it may divide by zero", lone [num 0 100, num (-5) 5] (num (-100) 100) [.ret (n / m)], lone [num 0 100, num (-5) 5] (num (-100) 100) [zero m, .ret (n / m)]),
  ("more comes out than it says", lone [num 0 100, num (-5) 5] (num (-50) 50) [zero m, .ret (n / m)], lone [num 0 50, num (-5) 5] (num (-50) 50) [zero m, .ret (n / m)]),
  ("a text may be Nothing and is put behind another", lone [.text true 1 9] (txt 2 12) [.ret (.two 23 (s "Hi ") n)], lone [.text true 1 9] (txt 2 12) [.if_ (.two 22 n missing) [.ret (s "Hi")], .ret (.two 23 (s "Hi ") n)]),
  ("once a text comes out and once a number", lone [num 0 9] (num 0 9) [.if_ (same n (i 0)) [.ret (s "none")], .ret n], lone [num 0 9] (num 0 9) [.if_ (same n (i 0)) [.ret (i 1)], .ret n]),
  ("Nothing comes out, and it doesn't say so", lone [num 0 9] (num 0 9) [.if_ (below_ (i 5) n) [.ret missing], .ret n], lone [num 0 9] (.number true 0 9) [.if_ (below_ (i 5) n) [.ret missing], .ret n]),
  ("the first letters of a text, fewer than none", lone [] (txt 0 3) [.ret (.two 21 (s "Ana") (i 0 - i 1))], lone [] (txt 0 3) [.ret (.two 21 (s "Ana") (i 1 - i 1))]),
  ("the length of a number", lone [] (num 0 9) [.ret (len (i 3))], lone [] (num 0 9) [.ret (len (s "Ana"))]),
  ("nothing comes back at the end", lone [num 0 9] (num 0 9) [.if_ (same n (i 0)) [.ret (i 1)]], lone [num 0 9] (num 0 9) [.if_ (same n (i 0)) [.ret (i 1)], .ret n]),
  ("two of what goes in have one name", [{ name := "lone", takes := [("n", num 0 9), ("n", num 0 9)], gives := num 0 9, names := 2, lines := [.ret n] }], [{ name := "lone", takes := [("n", num 0 9), ("m", num 0 9)], gives := num 0 9, names := 2, lines := [.ret n] }]),
  ("a name has no value yet", lone [num 0 9] (num 0 9) [.ret m], lone [num 0 9] (num 0 9) [.set 1 n, .ret m]),
  ("a name gets a second value", lone [num 0 9] (num 0 9) [.set 1 n, .set 1 n, .ret m], lone [num 0 9] (num 0 9) [.set 1 n, .set 2 n, .ret m]),
  ("a list has a number and a text", lone [] (nums 0 2 0 9) [.ret (.list [i 1, s "a"])], lone [] (nums 0 2 0 9) [.ret (.list [i 1, i 2])]),
  ("an item is larger than what it goes into", [fn "largest" [numbers] (num 0 100) 1 [empty n, .ret (first n)], fn "asks" [] (num 0 100) 0 [.ret (.call 0 [.list [i 3, i 101]])]], [fn "largest" [numbers] (num 0 100) 1 [empty n, .ret (first n)], fn "asks" [] (num 0 100) 0 [.ret (.call 0 [.list [i 3, i 100]])]]),
  ("a list is shorter than what it goes into", [fn "second" [nums 2 50 0 100] (num 0 100) 1 [.ret (first (rest n))], fn "asks" [] (num 0 100) 0 [.ret (.call 0 [.list [i 7]])]], [fn "second" [nums 2 50 0 100] (num 0 100) 1 [.ret (first (rest n))], fn "asks" [] (num 0 100) 0 [.ret (.call 0 [.list [i 7, i 8]])]]),
  ("the first of a list that may be empty", lone [numbers] (num 0 100) [.ret (first n)], lone [numbers] (num 0 100) [empty n, .ret (first n)]),
  ("the rest of a list that may be empty", lone [numbers] numbers [.ret (rest n)], lone [numbers] numbers [.if_ (no (len n)) [.ret n], .ret (rest n)]),
  ("the rest of a rest that may be empty", lone [nums 1 50 0 100] numbers [.ret (rest (rest n))], lone [nums 2 50 0 100] numbers [.ret (rest (rest n))]),
  ("only one of two lists isn't empty", lone [numbers, numbers] (num 0 100) [.if_ (and_ (no (len n)) (no (len m))) [.ret (i 0)], .ret (first n)], lone [numbers, numbers] (num 0 100) [.if_ (or_ (no (len n)) (no (len m))) [.ret (i 0)], .ret (first n)]),
  ("it calls itself with the same list", lone [numbers] (num 0 100) [empty n, .ret (.call 0 [n])], lone [numbers] (num 0 100) [empty n, .ret (.call 0 [rest n])]),
  ("it calls itself with the first items of the list", lone [numbers] (num 0 100) [empty n, .ret (.call 0 [.two 21 n (i 3)])], lone [numbers] (num 0 100) [empty n, .ret (.call 0 [rest n])]),
  ("two lists are compared", lone [numbers, numbers] (.boolean false) [.ret (same n m)], lone [numbers, numbers] (.boolean false) [.ret (same (len n) (len m))]),
  ("a sum gets too large", lone [nums 0 2 0 9000000000000000] (num 0 9007199254740991) [.ret (.sum 1 2 n (.name 2))], lone [nums 0 2 0 4500000000000000] (num 0 9007199254740991) [.ret (.sum 1 2 n (.name 2))]),
  ("a sum gets too small", lone [nums 0 2 (-9000000000000000) 0] (num (-9007199254740991) 0) [.ret (.sum 1 2 n (.name 2))], lone [nums 0 2 (-4500000000000000) 0] (num (-9007199254740991) 0) [.ret (.sum 1 2 n (.name 2))]),
  ("a sum is smaller than it says", lone [nums 2 4 (-5) 9] (num (-19) 36) [.ret (.sum 1 2 n (.name 2))], lone [nums 2 4 (-5) 9] (num (-20) 36) [.ret (.sum 1 2 n (.name 2))]),
  ("texts are added up", lone [numbers] (num 0 100) [.ret (.sum 1 2 n (s "a"))], lone [numbers] (num 0 100) [.ret (.sum 1 2 n (i 1))]),
  ("a list goes together with a number", lone [numbers] (nums 0 60 0 100) [.ret (.two 24 n (i 3))], lone [numbers] (nums 0 60 0 100) [.ret (.two 24 n (.list [i 3]))]),
  ("a list goes together with one of texts", lone [numbers] (nums 0 60 0 100) [.ret (.two 24 n (.list [s "a"]))], lone [numbers] (nums 0 60 0 100) [.ret (.two 24 n (.list [i 3]))]),
  ("a loop goes over a number", lone [num 0 9] (nums 0 9 0 9) [.ret (.keep 1 2 3 n [] (.name 2))], lone [nums 0 9 0 9] (nums 0 9 0 9) [.ret (.keep 1 2 3 n [] (.name 2))]),
  ("a list is asked whether it is smaller than another", lone [numbers] (.boolean false) [.ret (below_ n (.list [i 1]))], lone [numbers] (.boolean false) [.ret (below_ (len n) (i 1))]),
  ("a list stands behind &&", lone [num 0 9, numbers] (.boolean false) [.ret (and_ (below_ n (i 5)) m)], lone [num 0 9, numbers] (.boolean false) [.ret (and_ (below_ n (i 5)) (below_ (len m) (i 5)))]),
  ("a field isn't there", lone [.set false [("price", num 0 9)]] (num 0 9) [.ret (.part 1 n)], lone [.set false [("price", num 0 9)]] (num 0 9) [.ret (.part 0 n)]),
  ("a field is missing in what goes in", [fn "price" [.set false [("amount", num 1 9), ("price", num 0 9)]] (num 0 9) 1 [.ret (.part 1 n)], fn "asks" [] (num 0 9) 0 [.ret (.call 0 [.list [i 2]])]], [fn "price" [.set false [("amount", num 1 9), ("price", num 0 9)]] (num 0 9) 1 [.ret (.part 1 n)], fn "asks" [] (num 0 9) 0 [.ret (.call 0 [.list [i 2, i 2]])]]),
  ("the most items are fewer than the fewest", lone [nums 3 1 0 9] (num 1 1) [.ret (i 1)], lone [nums 1 3 0 9] (num 1 1) [.ret (i 1)]),
  ("two fields have one name", lone [.set false [("a", num 0 9), ("a", .boolean false)]] (num 1 1) [.ret (i 1)], lone [.set false [("a", num 0 9), ("b", .boolean false)]] (num 1 1) [.ret (i 1)]),
  ("the cases of a test are not all there are", [{ fn "product" [num 0 2] (num 1 2) 1 [.if_ (same n (i 0)) [.ret (i 1)], .ret (n * .call 0 [n - i 1])] with cases := [1, 1] }], [{ fn "product" [num 0 2] (num 1 2) 1 [.if_ (same n (i 0)) [.ret (i 1)], .ret (n * .call 0 [n - i 1])] with cases := [1, 1, 2] }]),
  ("a case of a test is wrong", [{ fn "product" [num 0 2] (num 1 2) 1 [.if_ (same n (i 0)) [.ret (i 1)], .ret (n * .call 0 [n - i 1])] with cases := [1, 2, 2] }], [{ fn "product" [num 0 2] (num 1 2) 1 [.if_ (same n (i 0)) [.ret (i 1)], .ret (n * .call 0 [n - i 1])] with cases := [1, 1, 2] }])]

def main (arguments : List String) : IO UInt32 := do
  let [path] := arguments | throw (.userError "it takes the file of one program with a calculation")
  let some f := (numbers (← IO.FS.readBinFile path)).bind read | throw (.userError s!"{path} doesn't pass as it is")
  let passes (functions : List Reckon) : Bool := (read { f with calculations := [], functions }.words).isSome
  let mut wrong := false
  for (name, refused, right) in examples do
    if passes refused then IO.println s!"not noticed: {name}"; wrong := true
    if !passes right then IO.println s!"refused, and it is right: the one beside '{name}'"; wrong := true
  -- Each number of the file by itself. Some of these files are right, with another name or limit, but the engine does the same with all of them.
  let some words := numbers (← IO.FS.readBinFile path) | throw (.userError "it isn't made of numbers")
  let steps (f : File) := (f.calculations.map (·.2) ++ f.functions).map (·.code [])
  let has := steps f
  let all := (List.range words.length).flatMap fun at_ => [(at_, words[at_]! + 1), (at_, 0)].filter fun (_, new) => new ≠ words[at_]!
  -- A few at once, since each of them is read from the beginning.
  let parts := 8
  let tasks := (List.range parts).map fun part => Task.spawn fun _ =>
    all.zipIdx.filterMap fun ((at_, new), i) => if i % parts ≠ part then none else (read (words.set at_ new)).map fun g => (at_, new, steps g == has)
  let others := tasks.flatMap Task.get
  for (at_, new, still) in others do
    if !still then IO.println s!"number {at_} can be {new}, and the engine does something else"; wrong := true
  if !wrong then IO.println s!"Of {all.length} changed numbers, {others.length} make another program that is right, and none changes what the engine does"
  if !wrong then IO.println s!"{examples.length} functions that the checker refuses are refused here too"
  return if wrong then 1 else 0
