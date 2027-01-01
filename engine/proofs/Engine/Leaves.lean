import Engine.Both

/-! The steps that read and write names, go elsewhere, and make lists; and what one or two values come to, as the calculation says it. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places truth nothing)

variable {α : Type} (base : MachineStore α)

theorem Fine.topSmall {g : Ground} {s : Now} (f : Fine g s) : s.top ≤ 2 ^ 31 := by
  have := f.small; have := f.fits; have := f.heap; omega

/-- A value is put on the stack. -/
theorem pushes {g : Ground} {s : Now} (f : Fine g s) {next left : Nat} (v : UInt64) (l : left < 2 ^ 32) (fits : s.top + 8 ≤ s.heap) :
    Did g 0 s.top s { s with next := next, left := left, top := s.top + 8, mem := s.mem.write64 (.ofNat s.top) v } ∧
    at64 (s.mem.write64 (.ofNat s.top) v) s.top = v :=
  puts (t := { s with next := next, left := left, top := s.top + 8, mem := s.mem.write64 (.ofNat s.top) v }) f (m := s.mem) (place := s.top) (v := v) l rfl
    rfl (le_refl _) rfl rfl f.low fits f.even.2 (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem low_word {i : Nat} (v : BitVec 64) (h : i < 64) : (v % 4294967296#64)[i] = (decide (i < 32) && v[i]) := by
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_umod, show (4294967296#64).toNat = 2 ^ 32 from rfl, Nat.testBit_mod_two_pow]

theorem two_halves (m : Mem) {a : Nat} (small : a + 4 < 2 ^ 32) : at64 m a = (at32 m (a + 4)).toUInt64 <<< ((32 : UInt64) % 64) ||| (at32 m a).toUInt64 := by
  unfold at64 at32 Mem.read64 Mem.read32
  rw [small32 (by omega), small32 (by omega)]
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp only [Nat.add_assoc, Nat.reduceAdd]
  simp
  interval_cases i <;> simp [low_word]

/-- The lower half stands first. -/
theorem halves (m : Mem) {a bits : Nat} (small : a + 4 < 2 ^ 32) (one : at32 m a = .ofNat (bits % 2 ^ 32)) (two : at32 m (a + 4) = .ofNat (bits / 2 ^ 32)) : at64 m a = .ofNat bits := by
  rw [two_halves m small, one, two, show UInt32.ofNat (bits / 2 ^ 32) = .ofNat (bits / 2 ^ 32 % 2 ^ 32) from by apply UInt32.toNat_inj.mp; rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat']; omega,
    slice_is (by omega) (by omega), slice]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']; omega

theorem fixed_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) {bits : Nat} (code : At g s.next (0 :: Roleplay.File.wide bits)) :
    Ends base (head base s j) (Gives g 0 s (s.next + 12) s.top (.number (.ofNat bits))) := by
  have left := f.left; have small := f.topSmall
  refine starts base f code fun good => ?_
  have more := code.behind
  have r := fixed_step base { s with next := s.next + 4, left := s.left - 1 } j good (f.code more)
  have := (f.code more).1
  obtain ⟨did, put⟩ := pushes f (next := s.next + 12) (left := s.left - 1) (at64 s.mem (s.next + 4)) (by omega) good.fits
  refine .now base r ⟨rfl, rfl, did, ?_⟩
  rw [Stands]
  exact put.trans (halves s.mem (by simp [Roleplay.File.wide] at this; omega) (more.word f) (more.behind.word f))

theorem name_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) {p : Places} {i : Nat} {w : Worth} (code : At g s.next [1, i]) (room : s.frame + 8 * p.length ≤ s.top)
    (held : Held s.mem (g.area s) s.frame p) (is : p.worth i = some w) : Ends base (head base s j) (Gives g 0 s (s.next + 8) s.top w) := by
  have left := f.left; have small := f.topSmall
  have near := worth_within is
  refine starts base f code fun good => ?_
  have more := code.behind
  have r := name_step base { s with next := s.next + 4, left := s.left - 1 } j good (f.code more) (i := i) (show at32 s.mem (s.next + 4) = .ofNat i from more.word f) (show s.frame + 8 * i + 8 ≤ s.top by omega)
  obtain ⟨did, put⟩ := pushes f (next := s.next + 8) (left := s.left - 1) (at64 s.mem (s.frame + 8 * i)) (by omega) good.fits
  exact .now base r ⟨rfl, rfl, did, put.symm ▸ (held i w is).still (did.still f)⟩

theorem text_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) {letters : List Nat} (code : At g s.next (5 :: letters.length :: letters)) :
    Ends base (head base s j) (Gives g 0 s (s.next + 8 + 4 * letters.length) s.top (.text (letters.map .ofNat))) := by
  have left := f.left; have small := f.topSmall
  refine starts base f code fun good => ?_
  have more := code.behind
  have fits := more.fits
  rw [List.length_cons] at fits
  have small_ := f.code more
  rw [List.length_cons] at small_
  obtain ⟨j', r⟩ := text_step base { s with next := s.next + 4, left := s.left - 1 } j good (n := letters.length) (by rw [show 4 + 4 * letters.length = 4 * (letters.length + 1) by omega]; exact small_) (show at32 s.mem (s.next + 4) = .ofNat letters.length from more.word f)
  obtain ⟨did, put⟩ := pushes f (next := s.next + 8 + 4 * letters.length) (left := s.left - 1) (slice letters.length (s.next + 8)) (by omega) good.fits
  refine .now base r ⟨rfl, rfl, did, ?_⟩
  have stands : Stands s.mem (g.area s) (.text (letters.map .ofNat)) (slice letters.length (s.next + 8)) := by
    rw [Stands]
    refine ⟨s.next + 8, by rw [List.length_map], .inl (by rw [List.length_map]; have := f.file; dsimp only [Ground.area]; omega), fun i h => ?_⟩
    rw [List.length_map] at h
    rw [List.getElem_map]
    have from_ : At g (s.next + 8 + 4 * i) (letters.drop i) := by
      have := more.behind
      rw [show letters = letters.take i ++ letters.drop i from (List.take_append_drop i letters).symm] at this
      have := this.append.2
      rw [List.length_take, Nat.min_eq_left (by omega)] at this
      exact this
    rw [List.drop_eq_getElem_cons h] at from_
    exact from_.word f
  exact put.symm ▸ stands.still (did.still f)

/-- A name gets the value on top of the stack. -/
theorem set_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) {p p' : Places} {i : Nat} {w : Worth} (code : At g s.next [2, i]) (room : s.frame + 8 * p.length + 8 ≤ s.top)
    (held : Held s.mem (g.area s) s.frame p) (stands : Stands s.mem (g.area s) w (at64 s.mem (s.top - 8))) (did : p.put i w = some p') (level : Nat) (less : level ≤ s.top) :
    Ends base (head base s j) (fun t => t.next = s.next + 8 ∧ t.top = s.top - 8 ∧ Did g p.length level s t ∧ Held t.mem (g.area t) t.frame p') := by
  have left := f.left; have small := f.topSmall; have even := f.even; have low := f.low; have fits := f.fits; have front := f.front; have heap := f.heap
  have near := (put_is did).1
  refine starts base f code fun good => ?_
  have more := code.behind
  have r := set_step base { s with next := s.next + 4, left := s.left - 1 } j good (f.code more) (i := i) (show at32 s.mem (s.next + 4) = .ofNat i from more.word f)
    (show s.frame + 8 * i + 8 ≤ s.top - 8 by omega) (show s.frame + 8 ≤ s.top by omega)
  have same : ∀ {low high}, high ≤ s.frame + 8 * i ∨ s.frame + 8 * i + 8 ≤ low → Same s.mem (s.mem.write64 (.ofNat (s.frame + 8 * i)) (at64 s.mem (s.top - 8))) low high :=
    fun h => write64_same _ (by omega) _ h
  have does : Did g p.length level s { s with next := s.next + 8, left := s.left - 1, top := s.top - 8, mem := s.mem.write64 (.ofNat (s.frame + 8 * i)) (at64 s.mem (s.top - 8)) } :=
    ⟨⟨show s.frame ≤ s.top - 8 by omega, show s.top - 8 ≤ s.heap by omega, show s.left - 1 < 2 ^ 32 by omega, front, f.file, heap, f.inside, f.small, ⟨even.1, show (s.top - 8) % 8 = 0 by omega⟩,
        f.file_holds rfl (same (.inl (by omega)))⟩, rfl, le_refl _, same (.inl (by omega)), same (.inr (by omega)), same (.inr (by omega))⟩
  refine .now base r ⟨rfl, rfl, does, ?_⟩
  refine held.put (does.still f) (show s.frame + 8 * p.length < 2 ^ 32 by omega) (same (.inl (le_refl _))) (same (.inr (le_refl _))) ?_ did
  dsimp only
  rw [at64_write64]
  exact stands.still (does.still f)

/-- Goes to another step. What was there stays. -/
theorem jump_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) {by_ goal : Nat} (code : At g s.next [3, by_]) (is : UInt32.ofNat by_ + .ofNat (s.next + 8) = .ofNat goal) (level : Nat) :
    Ends base (head base s j) (fun t => t.next = goal ∧ t.top = s.top ∧ Did g 0 level s t) := by
  have left := f.left
  refine starts base f code fun good => ?_
  have more := code.behind
  have r := jump_step base { s with next := s.next + 4, left := s.left - 1 } j (f.code more) (goal := goal) (by rw [show at32 s.mem (s.next + 4) = .ofNat by_ from more.word f]; exact is)
  exact .now base r ⟨rfl, rfl, drops f level (show s.left - 1 < 2 ^ 32 by omega) rfl rfl rfl f.low (le_refl _) f.even.2⟩

/-- Goes to another step when the value on top is zero. -/
theorem unless_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 8 ≤ s.top) {by_ goal : Nat} (code : At g s.next [4, by_]) (is : UInt32.ofNat by_ + .ofNat (s.next + 8) = .ofNat goal) {a : UInt64}
    (stands : at64 s.mem (s.top - 8) = a) (level : Nat) :
    Ends base (head base s j) (fun t => t.next = (if a = 0 then goal else s.next + 8) ∧ t.top = s.top - 8 ∧ Did g 0 level s t) := by
  have left := f.left; have even := f.even
  refine starts base f code fun good => ?_
  have more := code.behind
  obtain ⟨j', r⟩ := unless_step base { s with next := s.next + 4, left := s.left - 1 } j good (f.code more) some_ (goal := goal) (by rw [show at32 s.mem (s.next + 4) = .ofNat by_ from more.word f]; exact is)
  subst stands
  exact .now base r ⟨rfl, rfl, drops f level (show s.left - 1 < 2 ^ 32 by omega) rfl rfl rfl (show s.frame ≤ s.top - 8 by omega) (show s.top - 8 ≤ s.top by omega) (show (s.top - 8) % 8 = 0 by omega)⟩

/-- One item of a list. -/
theorem part_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 8 ≤ s.top) {place : Nat} (code : At g s.next [11, place]) {items : List Worth} {w : Worth} (is : items[place]? = some w)
    (stands : Stands s.mem (g.area s) (.list items) (at64 s.mem (s.top - 8))) : Ends base (head base s j) (Gives g 0 s (s.next + 8) (s.top - 8) w) := by
  have left := f.left; have small := f.topSmall; have even := f.even; have fits := f.fits
  obtain ⟨near, got⟩ := List.getElem?_eq_some_iff.mp is
  rw [Stands] at stands
  obtain ⟨p, at_, lies, all⟩ := stands
  have lie := f.lies lies
  refine starts base f code fun good => ?_
  have more := code.behind
  obtain ⟨j', r⟩ := part_step base { s with next := s.next + 4, left := s.left - 1 } j good (show 8 ≤ s.top by omega) (f.code more) (i := place) (place := p)
    (show at32 s.mem (s.next + 4) = .ofNat place from more.word f) (show (at64 s.mem (s.top - 8)).toUInt32 = _ by rw [at_]; exact slice_low (by omega) (by omega)) (show _ ≤ s.mem.pages * 65536 by omega) (by omega)
  obtain ⟨did, put⟩ := puts (t := { swap { s with next := s.next + 4, left := s.left - 1 } (at64 s.mem (p + 8 * place)) with next := s.next + 8 }) f (m := s.mem) (place := s.top - 8) (v := at64 s.mem (p + 8 * place))
    (show s.left - 1 < 2 ^ 32 by omega) rfl (show s.top = _ by omega) (le_refl _) rfl rfl (by omega) (show s.top - 8 + 8 ≤ s.heap by omega) (by omega) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  refine .now base r ⟨rfl, show s.top = _ by omega, did, ?_⟩
  rw [put]
  exact got ▸ (allStand_iff.mp all place near).still (did.still f)

end Engine
