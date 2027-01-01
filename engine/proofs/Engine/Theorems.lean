import Engine.Means

/-! What is proven about the engine. These statements are the ones to read. They are about every file that passes the check, not about one program. -/

namespace Engine
open Wasm Wasm.SmallStep Roleplay.File
open Roleplay (World Caller Name Field Val Row Reply Proc)

/-! ## What the tools do with a decision -/

/-- A list as it stands in the file: how many there are, and then two numbers for each. -/
def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | n :: more => go n more
where go : Nat → List Nat → List (Nat × Nat)
  | n + 1, a :: b :: more => (a, b) :: go n more
  | _, _ => []

/-- The fields a save sets, and what stands behind them. Of the three numbers for each, the first is about rights and is only for the engine. -/
def setsAt : List Nat → List (Nat × Nat) × List Nat
  | [] => ([], [])
  | n :: more => go n more
where go : Nat → List Nat → List (Nat × Nat) × List Nat
  | n + 1, _ :: a :: b :: more => let rest := go n more; ((a, b) :: rest.1, rest.2)
  | _, more => ([], more)

/-- The answer that stands behind a save. -/
def behind (p : Procedure) (t : Table) (input : Name → Val) (row : Row) : List Nat → Reply
  | 3 :: more => .fields ((pairs more).map (value p input row t))
  | _ => .notFound

/-- What the glue does with a decision `d`. `words` is the file, `n` the id of the row, and `row` what was read of it. -/
def carryOut (words : List Nat) (p : Procedure) (t : Table) (w : World) (input : Name → Val) (n : Nat) (row : Row) (d : UInt32 × UInt32) : Reply × World :=
  let here := words.drop (d.2.toNat / 4)
  if d.1 = 0 then (.notFound, w)
  else if d.1 = 1 then (.refused "You may not do this.", w)
  else if d.1 = 3 then (.fields ((pairs here).map (value p input row t)), w)
  else (behind p t input row (setsAt here).2, w.apply { id := n, sets := (setsAt here).1.map (put p input t) })

/-- The promise of the tools for the `read`: whether the row is there, and which facts hold for who asks. -/
def Brings (t : Table) (w : World) (c : Caller) (n : Nat) (there facts : UInt32) : Prop :=
  match w.rows n with
  | none => there = 0
  | some row => there ≠ 0 ∧ Told t w c row facts

/-- What was read, or anything where no row is. -/
def rowOf (w : World) (n : Nat) : Row := (w.rows n).getD fun _ => .nothing

/-! ## From the file to what the proofs about the machine need -/

theorem sound {f : File} (ok : f.fits = true) {p : Procedure} (member : p ∈ f.procedures) {t : Table} (reads : f.tables[p.table]? = some t) :
    Sound t p ∧ (∀ fact ∈ t.facts, fact.field < t.fields.length) ∧ (∀ n ∈ f.words, n < 2 ^ 32) := by
  simp only [File.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_, tables⟩, procedures⟩, small⟩, _⟩ := ok
  have table := tables t (List.mem_of_getElem? reads)
  have procedure := procedures p member
  simp only [Table.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at table
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, apart⟩, _⟩, _⟩, facts⟩, few⟩, _⟩, _⟩, low⟩, _⟩ := table
  simp only [Procedure.fits, reads, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at procedure
  obtain ⟨_, ⟨⟨⟨⟨_, some_⟩, _⟩, picked⟩, steps⟩⟩ := procedure
  have bits (l : List Nat) (all : ∀ x ∈ l, x < 2 ^ t.facts.length) (f : Nat) : right l f < 2 ^ t.facts.length := by
    unfold right
    by_cases h : f < l.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact all _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.two_pow_pos _
  refine ⟨⟨distinct_nodup.mp apart, few, bits _ fun x h => low x (List.mem_append_left _ h), bits _ fun x h => low x (List.mem_append_right _ h), some_, picked, steps⟩, fun fact h => ?_, small⟩
  have := facts fact h
  unfold Fact.fits at this
  by_contra far
  rw [List.getElem?_eq_none (by omega)] at this
  simp at this

/-- The code of a procedure, as the proof about the machine sees it. -/
def codeOf (t : Table) (p : Procedure) : Code where
  picks := numbers (p.pick.map (right t.read))
  guards := match p.steps with | .guard _ => 1 | _ => 0
  ends := (whole p.steps).ends t

theorem code_words {t : Table} {p : Procedure} (ok : Sound t p) :
    p.code t = p.pick.length :: (p.pick.map (right t.read) ++ (List.replicate (codeOf t p).guards 1 ++ (whole p.steps).code t)) := by
  have fits := ok.steps
  simp only [Procedure.code, many, List.cons_append, List.cons.injEq, true_and, codeOf]
  congr 1
  · induction p.pick with
    | nil => rfl
    | cons f more ih => simp [ih]
  · cases s : p.steps with
    | guard rest =>
      simp only [s, Steps.fits, Bool.not_false, Bool.true_and] at fits
      simp [Steps.code, steps_code fits, whole]
    | change _ _ _ => simp [s, Steps.fits] at fits
    | save _ _ => simp [s, Steps.fits] at fits
    | ret a => simp [Steps.code, whole, out, Out.code, answer_code]

theorem codeOf_words {t : Table} {p : Procedure} (ok : Sound t p) : (codeOf t p).words = numbers (p.code t) := by
  rw [code_words ok]
  simp [Code.words, codeOf, numbers, ends_words]

theorem pairs_are (all : List (Nat × Nat)) (rest : List Nat) : pairs (many pairWords all ++ rest) = all := by
  simp only [many, List.cons_append, pairs]
  induction all with
  | nil => simp [pairs.go]
  | cons x more ih => simpa [pairs.go, pairWords] using ih

theorem setsAt_read {t : Table} (all : List (Nat × Nat)) (rest : List Nat) : setsAt (many (setWords t) all ++ rest) = (all, rest) := by
  simp only [many, List.cons_append, setsAt]
  induction all with
  | nil => cases rest <;> simp [setsAt.go]
  | cons x more ih => simp only [List.flatMap_cons, setWords, List.cons_append, List.nil_append, List.length_cons, setsAt.go]; rw [show setsAt.go more.length _ = _ from ih]

/-! ## What it decides, for a procedure of a checked file -/

section
variable {t : Table} {p : Procedure} (ok : Sound t p) {w : World} {c : Caller} {row : Row} {facts : UInt32} (told : Told t w c row facts)
include ok

include told in
theorem picks_read : (codeOf t p).picks.all (holds facts) = true ↔ readable t p w c row := by
  simp only [codeOf, numbers, List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, readable]
  refine forall₂_congr fun f h => ?_
  rw [holds_is told ok.few (ok.reads f), mayRead_is w c row ok (ok.picked f h)]

theorem decides_none {a : Nat} {there : UInt32} (gone : (if (codeOf t p).picks.all (holds facts) then there else 0) = 0) :
    (codeOf t p).decides a there facts = (0, 0) := by
  have fits := ok.steps
  simp only [Code.decides, gone, true_and]
  cases s : p.steps with
  | guard rest => simp [codeOf, s]
  | change _ _ _ => simp [s, Steps.fits] at fits
  | save _ _ => simp [s, Steps.fits] at fits
  | ret a => cases a <;> simp [s, Steps.fits, Answer.fits] at fits; simp [codeOf, s, whole, out, fin, Out.ends, End.decides]

/-- Where the list stands that the engine points to. -/
def listAt (before : List Nat) (t : Table) (p : Procedure) : Nat :=
  4 * before.length + 4 + 4 * (codeOf t p).picks.length + 4 * (codeOf t p).guards + 4

omit ok in
theorem decides_some {a : Nat} {there : UInt32} (is : there ≠ 0) (may : (codeOf t p).picks.all (holds facts) = true) :
    (codeOf t p).decides a there facts =
      ((whole p.steps).ends t).decides facts (.ofNat (a + 4 + 4 * (codeOf t p).picks.length + 4 * (codeOf t p).guards + 4)) := by
  simp only [Code.decides, may, ite_true, is, false_and, ite_false]; rfl

include told in
theorem save_decides {list : UInt32} {all : List (Nat × Nat)} {f : Fin_} (free : Free t all) :
    ((Out.save all f).ends t).decides facts list = if all.all (fun s => t.means.mayEdit w c row (t.column s.1)) then (2, list) else (1, 0) := by
  have same : (all.map (asSet t)).all (holds facts ·.1) = all.all fun s => t.means.mayEdit w c row (t.column s.1) := by
    rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall₂_congr fun s h => ?_
    simp only [Function.comp, asSet, holds_is told ok.few (ok.edits s.1), mayEdit_is w c row ok (free s h).1]
  simp only [Out.ends, End.decides, same]

/-- The list the engine points to is the one of this procedure. `first` is the number in front of it, which says what to do. -/
theorem list_is {m : Mem} {words before after here : List Nat} {first : Nat} (stands : words = before ++ p.code t ++ after) (has : Has m 0 (numbers words))
    (code : (whole p.steps).code t = first :: here) : words.drop ((UInt32.ofNat (listAt before t p)).toNat / 4) = here ++ after := by
  have parts : words = (before ++ p.pick.length :: (p.pick.map (right t.read) ++ List.replicate (codeOf t p).guards 1)) ++ (first :: (here ++ after)) := by
    rw [stands, code_words ok, code]; simp
  have long : (before ++ p.pick.length :: (p.pick.map (right t.read) ++ List.replicate (codeOf t p).guards 1)).length =
      before.length + 1 + (codeOf t p).picks.length + (codeOf t p).guards := by simp [codeOf, numbers]; omega
  have small : listAt before t p < 2 ^ 32 := by
    rw [parts, numbers, List.map_append] at has
    have := (Has.append.mp has).2.1
    rw [List.length_map, long] at this
    unfold listAt; omega
  rw [toNat_small small, show listAt before t p / 4 = before.length + 1 + (codeOf t p).picks.length + (codeOf t p).guards + 1 by unfold listAt; omega, parts,
    ← long, ← List.drop_drop, List.drop_left]
  rfl

end

/-- The lists of a procedure are as short as their lengths say. -/
theorem lists_small {t : Table} {p : Procedure} (ok : Sound t p) {words before after : List Nat} (stands : words = before ++ p.code t ++ after)
    (small : ∀ n ∈ words, n < 2 ^ 32) : (codeOf t p).picks.length < 2 ^ 32 ∧ (codeOf t p).ends.small := by
  have inside : ∀ n ∈ p.code t, n < 2 ^ 32 := fun n h => small n (by rw [stands]; simp [h])
  rw [code_words ok] at inside
  refine ⟨by simpa [codeOf, numbers] using inside _ (.head _), ?_⟩
  show ((whole p.steps).ends t).small
  cases s : whole p.steps with
  | done f => cases f <;> trivial
  | save all f =>
    rw [s] at inside
    simpa [Out.ends, End.small] using inside all.length (by simp [Out.code, many])

/-- What the glue carries out is what the program does, for a row that is there and that who asks may read. -/
theorem carried {t : Table} {p : Procedure} (ok : Sound t p) (inside : ∀ fact ∈ t.facts, fact.field < t.fields.length)
    {w : World} {c : Caller} {input : Name → Val} {n : Nat} {row : Row} {facts : UInt32} {m : Mem} {words before after : List Nat}
    (stands : words = before ++ p.code t ++ after) (has : Has m 0 (numbers words)) (which : input (p.input p.id) = .ref n)
    (stored : w.rows n = some row) (told : Told t w c row facts) (may : readable t p w c row) :
    (p.means t).serve t.means w c input =
      some (carryOut words p t w input n row (((whole p.steps).ends t).decides facts (.ofNat (listAt before t p)))) := by
  have run := whole_run w c input n row ok stored may which
  unfold Roleplay.Proc.serve
  rw [run]
  cases s : whole p.steps with
  | done f => cases f with
    | notFound => simp [Out.gives, Out.ends, End.decides, carryOut, Fin_.reply]
    | pick all =>
      have here := list_is ok stands has (here := many pairWords all) (by rw [s]; rfl)
      simp only [Out.gives, Out.ends, End.decides, carryOut, here, pairs_are, Fin_.reply]
      rfl
  | save all f =>
    have free := whole_free ok s
    have here := list_is ok stands has (here := many (setWords t) all ++ f.code) (by rw [s]; rfl)
    rw [save_decides ok told free]
    simp only [Out.gives, allows_is w c input n row ok inside stored free]
    by_cases edits : all.all (fun s => t.means.mayEdit w c row (t.column s.1)) = true
    · simp only [edits, ite_true, carryOut, here, List.append_assoc, setsAt_read]
      cases f with
      | notFound => simp [behind, Fin_.code, Fin_.reply]
      | pick fields =>
        simp only [Fin_.code, List.cons_append, behind, pairs_are, Fin_.reply]
        rfl
    · simp [edits, carryOut]

/-! ## The theorems -/

variable {α : Type} {m : Module} {instance_ : ModuleInstance α}

/-- **The engine does what the program says, for every program.** `f` is any file that passes the check, `p` any of its procedures, and the numbers of the file stand in the memory. Then a call of `found` ends, never traps and leaves the memory as it was. What the glue carries out after it gives the same answer as the program and leaves the same behind, for everything stored, everyone who is signed in and every input. `w` is one moment, at which all that was read is true. For a save that comes later, `a_save_is_what_the_program_says_then` says the rest. -/
theorem does_what_the_program_says (hm : Decoder.Wat.decode source = .ok m) (h : instance_.module = m) (store : Store α)
    {f : File} (ok : f.fits = true) {p : Procedure} (member : p ∈ f.procedures) {t : Table} (reads : f.tables[p.table]? = some t)
    {before after : List Nat} (stands : f.words = before ++ p.code t ++ after) (loaded : Has store.mem 0 (numbers f.words))
    (w : World) (c : Caller) (who : c.id ≠ none) (input : Name → Val) (n : Nat) (which : input (p.input p.id) = .ref n)
    (there facts : UInt32) (promise : Brings t w c n there facts) :
    ∃ d, Runs instance_ 1 store [.i32 facts, .i32 there, .i32 (.ofNat (4 * before.length))] (results d) ∧
      p.serves t w c input = some (.gives (carryOut f.words p t w input n (rowOf w n) d).1 (carryOut f.words p t w input n (rowOf w n) d).2) := by
  obtain rfl : m = engine := Except.ok.inj (hm.symm.trans engine_is_source)
  obtain ⟨good, inside, small⟩ := sound ok member reads
  obtain ⟨few, short⟩ := lists_small good stands small
  have code : Has store.mem (4 * before.length) (codeOf t p).words := by
    rw [codeOf_words good]
    rw [stands, numbers, List.map_append, List.map_append] at loaded
    have := (Has.append.mp (Has.append.mp loaded).1).2
    simpa [numbers] using this
  refine ⟨_, found_runs h store (codeOf t p) _ there facts few short code, ?_⟩
  simp only [Procedure.serves, who, ite_false]
  unfold Brings at promise
  cases stored : w.rows n with
  | none =>
    simp only [stored] at promise
    rw [decides_none good (by simp [promise]), serves_none w c input n good which (by simp [stored])]
    simp [carryOut]
  | some row =>
    simp only [stored] at promise
    obtain ⟨is, told⟩ := promise
    by_cases may : readable t p w c row
    · rw [decides_some is ((picks_read good told).mpr may), carried good inside stands loaded which stored told may]
      simp [rowOf, stored, listAt]
    · have gone : ¬ (codeOf t p).picks.all (holds facts) = true := fun all => may ((picks_read good told).mp all)
      rw [decides_none good (by simp [gone]), serves_none w c input n good which (by simpa [stored] using may)]
      simp [carryOut]

/-- The code of each procedure stands in the file, so the theorem is about every procedure of every file. That the glue finds the right place is tested, not proven. -/
theorem code_stands {f : File} {p : Procedure} (member : p ∈ f.procedures) {t : Table} (reads : f.tables[p.table]? = some t) :
    ∃ before after, f.words = before ++ p.code t ++ after := by
  obtain ⟨one, two, split⟩ := List.append_of_mem member
  have own : ∃ lines, p.words f.tables = lines ++ p.code t := ⟨_, by simp only [Procedure.words, reads, ← List.append_assoc, ← List.cons_append]; rfl⟩
  obtain ⟨lines, own⟩ := own
  have all : f.procedures.flatMap (·.words f.tables) = one.flatMap (·.words f.tables) ++ (lines ++ p.code t) ++ two.flatMap (·.words f.tables) := by
    rw [split, List.flatMap_append, List.flatMap_cons, own]; simp only [List.append_assoc]
  refine ⟨version :: (many word f.names ++ many (many word) f.people ++ many Table.words f.tables ++ f.procedures.length :: (one.flatMap (·.words f.tables) ++ lines)), two.flatMap (·.words f.tables) ++ reckoned f.calculations f.functions f.front.length, ?_⟩
  conv => lhs; unfold File.words
  conv => lhs; arg 1; unfold File.front
  simp only [many, all, List.append_assoc, List.cons_append]

/-! ### A save that comes later -/

/-- Each value that an answer takes from the database is one that was asked for behind `pick`. -/
def Fin_.asked (p : Procedure) : Fin_ → Prop
  | .notFound => True
  | .pick all => ∀ x ∈ all, x.2 = 0 → x.1 ∈ p.pick

theorem out_asked {t : Table} {p : Procedure} {s : Steps} : ∀ {rows : Rows}, s.fits t p true rows = true →
    ∀ all f, out rows s = .save all f → f.asked p := by
  induction s with
  | guard rest => intro rows h; simp [Steps.fits] at h
  | ret a => intro rows _ all f h; simp [out] at h
  | change i sets rest ih => intro rows fits; simp only [Steps.fits, Bool.and_eq_true] at fits; exact ih fits.2
  | save i a =>
    intro rows fits all f h
    simp only [out, Out.save.injEq] at h
    rw [← h.2]
    cases a with
    | notFound => trivial
    | pick j fields =>
      simp only [Steps.fits, Answer.fits, Bool.true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at fits
      intro x member zero
      obtain ⟨g, inside, rfl⟩ := List.mem_map.mp member
      rcases fits.2.2 g inside with h | h
      · simpa using h
      · obtain ⟨v, is⟩ := Option.isSome_iff_exists.mp h
        simp only [origin, is] at zero; omega

theorem reply_same {t : Table} {p : Procedure} {input : Name → Val} {row later : Row} {f : Fin_} (asked : f.asked p)
    (same : ∀ g ∈ p.pick, later (t.column g) = row (t.column g)) : f.reply p input later t = f.reply p input row t := by
  cases f with
  | notFound => rfl
  | pick all =>
    simp only [Fin_.reply, Reply.fields.injEq]
    refine List.map_congr_left fun x member => ?_
    simp only [value]
    by_cases zero : x.2 = 0
    · simp [zero, same x.1 (asked x member zero)]
    · simp [zero]

/-- The promise of the tools for a save, about what is stored at the moment it writes. Each value that was asked for is still what was read, and who asks may still read them and change each field that this save sets. It says nothing about why they may: the reason can be another one than before. -/
structure StillSo (words : List Nat) (p : Procedure) (t : Table) (w : World) (c : Caller) (n : Nat) (read : Row) (d : UInt32 × UInt32) (now : Row) : Prop where
  stored : w.rows n = some now
  same : ∀ f ∈ p.pick, now (t.column f) = read (t.column f)
  reads : ∀ f ∈ p.pick, t.means.mayRead w c now (t.column f) = true
  edits : ∀ s ∈ (setsAt (words.drop (d.2.toNat / 4))).1, t.means.mayEdit w c now (t.column s.1) = true

/-- **When the engine says to save, and all of this is still so, then the program itself, run at that very moment, gives the same answer and leaves the same behind.** `w` is the moment of the save, and `read` what was read before. What else happened in between doesn't matter. -/
theorem a_save_is_what_the_program_says_then
    {f : File} (ok : f.fits = true) {p : Procedure} (member : p ∈ f.procedures) {t : Table} (reads : f.tables[p.table]? = some t)
    {before after : List Nat} (stands : f.words = before ++ p.code t ++ after) {memory : Mem} (loaded : Has memory 0 (numbers f.words))
    {w : World} {c : Caller} (who : c.id ≠ none) {input : Name → Val} {n : Nat} (which : input (p.input p.id) = .ref n)
    {there facts : UInt32} (saves : ((codeOf t p).decides (4 * before.length) there facts).1 = 2) {read now : Row}
    (still : StillSo f.words p t w c n read ((codeOf t p).decides (4 * before.length) there facts) now) :
    p.serves t w c input = some (.gives (carryOut f.words p t w input n read ((codeOf t p).decides (4 * before.length) there facts)).1
      (carryOut f.words p t w input n read ((codeOf t p).decides (4 * before.length) there facts)).2) := by
  obtain ⟨good, inside, _⟩ := sound ok member reads
  have may : (codeOf t p).picks.all (holds facts) = true := by
    by_contra no_
    rw [decides_none good (by simp [no_])] at saves; simp at saves
  have is : there ≠ 0 := by
    intro zero
    rw [decides_none good (by simp [zero])] at saves; simp at saves
  have decided := decides_some (a := 4 * before.length) is may
  obtain ⟨all, fi, s⟩ : ∃ all fi, whole p.steps = .save all fi := by
    cases s : whole p.steps with
    | save all fi => exact ⟨all, fi, rfl⟩
    | done fi => rw [decided, s] at saves; cases fi <;> simp [Out.ends, End.decides] at saves
  have two : (codeOf t p).decides (4 * before.length) there facts = (2, .ofNat (listAt before t p)) := by
    rw [decided, s] at saves ⊢
    simp only [Out.ends, End.decides] at saves ⊢
    split at saves
    · rw [ite_eq_left (by assumption)]; rfl
    · simp at saves
  rw [two] at still ⊢
  have here := list_is good stands loaded (here := many (setWords t) all ++ fi.code) (by rw [s]; rfl)
  have edits := still.edits
  simp only [here, List.append_assoc, setsAt_read] at edits
  have free := whole_free good s
  have asked : fi.asked p := by
    have fits := good.steps
    cases steps : p.steps with
    | guard rest =>
      simp only [steps, Steps.fits, Bool.not_false, Bool.true_and] at fits
      rw [steps] at s
      exact out_asked fits all fi s
    | change _ _ _ => simp [steps, Steps.fits] at fits
    | save _ _ => simp [steps, Steps.fits] at fits
    | ret a => rw [steps] at s; simp [whole, out] at s
  have run := whole_run w c input n now good still.stored still.reads which
  have allowed := allows_is w c input n now good inside still.stored free
  rw [List.all_eq_true.mpr edits] at allowed
  simp only [Procedure.serves, who, ite_false, Roleplay.Proc.serve, run, s, Out.gives, allowed, ite_true, Option.map_some]
  simp only [carryOut, here, List.append_assoc, setsAt_read, reply_same asked still.same]
  cases fi with
  | notFound => simp [behind, Fin_.code, Fin_.reply]
  | pick fields =>
    simp only [Fin_.code, List.cons_append, behind, pairs_are, Fin_.reply]
    rfl

/-- Who isn't signed in is told so before anything is read, and everybody else goes on. 0 stands for nobody. -/
theorem visitors_sign_in (hm : Decoder.Wat.decode source = .ok m) (h : instance_.module = m) (store : Store α) (me : UInt64) :
    Runs instance_ 0 store [.i64 me] [.i32 (if me = 0 then 0 else 1)] ∧
      ∀ (p : Procedure) (t : Table) (w : World) (input : Name → Val) (c : Caller), (c.id = none ↔ me = 0) →
        (p.serves t w c input = some .signedOut ↔ me = 0) := by
  obtain rfl : m = engine := Except.ok.inj (hm.symm.trans engine_is_source)
  refine ⟨begin_runs h store me, fun p t w input c who => ?_⟩
  unfold Procedure.serves
  by_cases z : c.id = none
  · simp [z, who.mp z]
  · have : me ≠ 0 := fun e => z (who.mpr e)
    simp only [z, ite_false, this, iff_false]
    cases (p.means t).serve t.means w c input <;> simp

/-- After a `save`: answer when it is stored, start again when something had changed, fail when that was the third time, and say that it isn't known otherwise. This is about one call. That the glue counts right is tested, not proven. -/
theorem starts_again_or_ends (hm : Decoder.Wat.decode source = .ok m) (h : instance_.module = m) (store : Store α) (outcome tries : UInt32) :
    Runs instance_ 2 store [.i32 tries, .i32 outcome]
      [.i32 (if outcome = 0 then 0 else if outcome = 1 ∧ tries < 3 then 1 else if outcome = 1 then 2 else 3)] := by
  obtain rfl : m = engine := Except.ok.inj (hm.symm.trans engine_is_source)
  exact saved_runs h store outcome tries

/-! ### What `only` promises -/

theorem steps_within {t : Table} {p : Procedure} {limit : List Roleplay.Expr} (may : p.only = some p.id → .param (p.input p.id) ∈ limit) {s : Steps} :
    ∀ {seen : Bool} {rows : Rows} {origins : Roleplay.Origins},
      (∀ i, i < rows.length → origins (rowName i) = some (.param (p.input p.id))) → s.fits t p seen rows = true →
      (s.means t p rows.length).within limit origins = true := by
  induction s with
  | guard rest ih =>
    intro seen rows origins each fits
    simp only [Steps.fits, Bool.and_eq_true] at fits
    simp [Steps.means, Proc.within, ih each fits.2]
  | change i sets rest ih =>
    intro seen rows origins each fits
    simp only [Steps.fits, Bool.and_eq_true, decide_eq_true_eq] at fits
    simp only [Steps.means, Proc.within]
    have := ih (origins := origins.set (rowName rows.length) (origins (rowName i))) (fun j h => ?_) fits.2
    · simpa using this
    · unfold Roleplay.Origins.set
      by_cases last : j = rows.length
      · subst last; simp [each i fits.1.1.1.1.2]
      · have other : rowName j ≠ rowName rows.length := fun h => last (rowName_inj h)
        simp only [other, ite_false]
        exact each j (by simp at h; omega)
  | save i a =>
    intro seen rows origins each fits
    simp only [Steps.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at fits
    simp [Steps.means, Proc.within, each i fits.1.1.1.2, may fits.1.2]
  | ret a => intros; rfl

/-- A program of a checked file changes at most the one row that its `only` line names, and without that line none. -/
theorem changes_only_what_it_says {f : File} (ok : f.fits = true) {p : Procedure} (member : p ∈ f.procedures) {t : Table} (reads : f.tables[p.table]? = some t)
    {w after : World} {c : Caller} {input : Name → Val} {reply : Reply} (served : p.serves t w c input = some (.gives reply after)) {n : Nat}
    (outside : p.only = some p.id → input (p.input p.id) ≠ .ref n) : after.rows n = w.rows n := by
  obtain ⟨good, _, _⟩ := sound ok member reads
  unfold Procedure.serves at served
  split at served
  · simp at served
  obtain ⟨⟨_, _⟩, ran, same⟩ := Option.map_eq_some_iff.mp served
  simp only [Outcome.gives.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  refine Roleplay.only_holds (limit := if p.only = some p.id then [.param (p.input p.id)] else []) ?_ ran ?_
  · unfold Procedure.means
    simp only [Proc.within]
    refine steps_within (rows := [[]]) (fun is => by simp [is]) (fun i h => ?_) good.steps
    obtain rfl : i = 0 := by simpa using h
    simp [Roleplay.Origins.set, Roleplay.Expr.steady]
  · intro e inside
    split at inside
    · obtain rfl := List.mem_singleton.mp inside
      simpa [Roleplay.Expr.eval] using outside (by assumption)
    · simp at inside

end Engine
