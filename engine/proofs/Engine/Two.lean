import Engine.Both

/-! What two values come to is what the calculation says, whatever they are. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places truth nothing)

variable {α : Type} (base : MachineStore α)

theorem truth_if (b : Prop) [Decidable b] : truth (decide b) = .number (if b then 1 else 0) := truth_is b

/-- The code of a step that works on two values. -/
def twoCode (how : Nat) : List Nat := if how = 23 ∨ how = 24 then [23, how - 22] else [how]

theorem spells {m : Mem} {r : Area} {l : List UInt32} {v : UInt64} (h : Stands m r (.text l) v) :
    ∃ p, Spells m r v l.length p ∧ r.has p (p + 4 * l.length) ∧ ∀ i (k : i < l.length), at32 m (p + 4 * i) = l[i] := by
  rw [Stands] at h
  obtain ⟨p, is, lies, letters⟩ := h
  exact ⟨p, ⟨is, .inr lies⟩, lies, letters⟩

theorem spells_nothing {m : Mem} {r : Area} {v : UInt64} (h : v = nothing) : Spells m r v (2 ^ 31) 0 := ⟨h.trans nothing_is, .inl ⟨rfl, rfl⟩⟩

theorem take_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [21]) {k : UInt64} {b : Worth} (up : ¬ k.toInt64 < 0)
    (sb : at64 s.mem (s.top - 8) = k) {n p : Nat} (sa : at64 s.mem (s.top - 16) = slice n p) (sn : n < 2 ^ 31) (sp : p < 2 ^ 32)
    (is : Stands s.mem (g.area s) b (slice (min k.toNat n) p)) : Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) b) := by
  refine (first_goes base f some_ code sa sb up sn sp).weaken base fun t => ?_
  rintro ⟨next, top, did, put⟩
  exact ⟨next, top, did, put.symm ▸ is.still (did.still f)⟩

theorem texts_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [22]) {l r : List UInt32}
    (sa : Stands s.mem (g.area s) (.text l) (at64 s.mem (s.top - 16))) (sb : Stands s.mem (g.area s) (.text r) (at64 s.mem (s.top - 8))) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (truth (l = r))) := by
  rw [truth_is]
  obtain ⟨x, a, lx, ax⟩ := spells sa
  obtain ⟨y, b, ly, bx⟩ := spells sb
  have hx := f.lies lx; have hy := f.lies ly
  have alike : l.length = r.length ∧ Alike s.mem l.length x y ↔ l = r := by
    constructor
    · rintro ⟨long, same⟩
      refine List.ext_getElem long fun i h k => ?_
      rw [← ax i h, ← bx i k]; exact same i h
    · rintro rfl
      exact ⟨rfl, fun i h => (ax i h).trans (bx i h).symm⟩
  exact same_goes base f some_ code a b (by omega) _ (fun h => ite_eq_left (alike.mp h)) (fun h => ite_eq_right (fun e => h (alike.mpr e)))

theorem text_nothing_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [22]) {l : List UInt32}
    (s' : Stands s.mem (g.area s) (.text l) (at64 s.mem (s.top - 16)) ∧ at64 s.mem (s.top - 8) = nothing ∨ at64 s.mem (s.top - 16) = nothing ∧ Stands s.mem (g.area s) (.text l) (at64 s.mem (s.top - 8))) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (truth false)) := by
  rcases s' with ⟨sa, sb⟩ | ⟨sa, sb⟩
  · obtain ⟨x, a, lx, _⟩ := spells sa
    have := f.lies lx
    exact same_goes base f some_ code a (spells_nothing sb) (by omega) 0 (fun h => by omega) (fun _ => rfl)
  · obtain ⟨x, a, lx, _⟩ := spells sb
    have := f.lies lx
    exact same_goes base f some_ code (spells_nothing sa) a (by omega) 0 (fun h => by omega) (fun _ => rfl)

theorem nothings_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [22]) (sa : at64 s.mem (s.top - 16) = nothing) (sb : at64 s.mem (s.top - 8) = nothing) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 16) (truth true)) := by
  have left := f.left; have small := f.small; have low := f.low; have heap := f.heap
  refine starts base f code fun good => ?_
  have fits : s.top + 8 ≤ s.heap := good.fits
  have begins : ∃ r, Reaches (within base { s with next := s.next + 4, left := s.left - 1 } { j with op := 22 } dispatch)
      (within base { s with next := s.next + 4, left := s.left - 1, top := s.top - 8 } { j with op := 22, a := at64 s.mem (s.top - 16), b := at64 s.mem (s.top - 8) } sameStep [] [blockControl sameStep r]) := by
    refine ⟨step 23 joinStep, ?_⟩
    unfold dispatch
    finds2 good (show 16 ≤ s.top by omega)
    exact ⟨_, .refl _⟩
  obtain ⟨r, begins⟩ := begins
  refine .now base (begins.trans (?_ : Reaches _ (head base { s with next := s.next + 4, left := s.left - 1, top := s.top - 8, mem := s.mem.write64 (.ofNat (s.top - 16)) 1 }
    { j with op := 22, n := (nothing >>> ((32 : UInt64) % 64)).toUInt32, source := nothing.toUInt32, target := nothing.toUInt32, a := nothing, b := nothing }))) (folds f some_ 1 (show s.left - 1 < 2 ^ 32 by omega) fits)
  have inside := f.inside
  rw [sa, sb]
  unfold within sameStep
  dsimp only
  walks
  rw [eight_off (by omega)]
  stores64 (by omega) (show _ ≤ s.mem.pages * 65536 by omega)
  walks
  rw [ite_eq_left rfl]
  exact Reaches.head (Step.brIf (by decide) rfl) (Reaches.of_eq rfl)

theorem strings_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [23, 1]) {l r : List UInt32}
    (sa : Stands s.mem (g.area s) (.text l) (at64 s.mem (s.top - 16))) (sb : Stands s.mem (g.area s) (.text r) (at64 s.mem (s.top - 8))) :
    Ends base (head base s j) (Gives g 0 s (s.next + 8) (s.top - 16) (.text (l ++ r))) := by
  obtain ⟨x, a, lx, ax⟩ := spells sa
  obtain ⟨y, b, ly, bx⟩ := spells sb
  have hx := f.lies lx; have hy := f.lies ly
  refine (join_goes base f some_ code a.1 b.1 (by omega) (by omega) (by rwa [Nat.one_mul]) (by rwa [Nat.one_mul])).weaken base fun t => ?_
  rintro ⟨next, top, did, p, put, small, lies, one, two⟩
  rw [Nat.one_mul, Nat.one_mul] at *
  refine ⟨next, top, did, ?_⟩
  rw [put, Stands]
  refine ⟨p, by rw [List.length_append], by rw [List.length_append]; rwa [Nat.mul_add, ← Nat.add_assoc], fun i h => ?_⟩
  rw [List.length_append] at h
  by_cases early : i < l.length
  · rw [List.getElem_append_left early, ← ax i early]
    exact (one.part (4 * i) 4 (by omega)).at32 (by omega) (by omega)
  · rw [List.getElem_append_right (by omega), ← bx (i - l.length) (by omega)]
    have := (two.part (4 * (i - l.length)) 4 (by omega)).at32 (by omega) (by omega)
    rwa [show p + 4 * l.length + 4 * (i - l.length) = p + 4 * i by omega] at this

theorem chains_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) (code : At g s.next [23, 2]) {l r : List Worth}
    (sa : Stands s.mem (g.area s) (.list l) (at64 s.mem (s.top - 16))) (sb : Stands s.mem (g.area s) (.list r) (at64 s.mem (s.top - 8))) :
    Ends base (head base s j) (Gives g 0 s (s.next + 8) (s.top - 16) (.list (l ++ r))) := by
  rw [Stands] at sa sb
  obtain ⟨x, a, lx, ax⟩ := sa
  obtain ⟨y, b, ly, bx⟩ := sb
  have hx := f.lies lx; have hy := f.lies ly
  have twice : ∀ n, 4 * (2 * n) = 8 * n := fun n => by omega
  refine (join_goes base f some_ code a b (by omega) (by omega) (by rwa [twice]) (by rwa [twice])).weaken base fun t => ?_
  rintro ⟨next, top, did, p, put, small, lies, one, two⟩
  rw [twice, twice] at small lies
  rw [twice] at one
  rw [twice, twice] at two
  refine ⟨next, top, did, ?_⟩
  rw [put, Stands]
  refine ⟨p, by rw [List.length_append], by rw [List.length_append]; rwa [Nat.mul_add, ← Nat.add_assoc], ?_⟩
  exact (ax.moved (did.still f) (by omega) (by omega) one).append (bx.moved (did.still f) (by omega) (by omega) two)

theorem stands_number {m : Mem} {r : Area} {b x : UInt64} (h : Stands m r (.number b) x) : x = b := by rw [Stands] at h; exact h

theorem stands_list {m : Mem} {r : Area} {l : List Worth} {x : UInt64} (h : Stands m r (.list l) x) : ∃ p, x = slice l.length p ∧ r.has p (p + 8 * l.length) ∧ AllStand m r l p := by
  rw [Stands] at h; exact h

/-- Whatever they are. -/
theorem two_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 16 ≤ s.top) {how : Nat} {a b c : Worth} (is : Roleplay.File.two how a b = some c)
    (code : At g s.next (twoCode how)) (sa : Stands s.mem (g.area s) a (at64 s.mem (s.top - 16))) (sb : Stands s.mem (g.area s) b (at64 s.mem (s.top - 8))) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4 * (twoCode how).length) (s.top - 16) c) := by
  have unequal : ∀ {l : List Worth} {v : UInt64}, Stands s.mem (g.area s) (.list l) v → v ≠ nothing := fun h => by
    rw [Stands] at h
    obtain ⟨p, at_, lies, _⟩ := h
    have := f.lies lies
    rw [at_]; exact slice_some (by omega) (by omega)
  unfold Roleplay.File.two at is
  split at is
  · rw [Stands] at sa sb; exact Option.some.inj is ▸ add_goes base f some_ code sa sb
  · rw [Stands] at sa sb; exact Option.some.inj is ▸ sub_goes base f some_ code sa sb
  · rw [Stands] at sa sb; exact Option.some.inj is ▸ mul_goes base f some_ code sa sb
  · rw [Stands] at sa sb
    split at is
    · cases is
    · rename_i fine; exact Option.some.inj is ▸ div_goes base f some_ code sa sb fine
  · rw [Stands] at sa sb
    split at is
    · cases is
    · rename_i fine; exact Option.some.inj is ▸ mod_goes base f some_ code sa sb fine
  · rw [Stands] at sa sb; rw [truth_is] at is; exact Option.some.inj is ▸ equal_goes base f some_ code sa sb
  · split at is
    · rename_i none_
      have := unequal sa
      have sb : at64 s.mem (s.top - 8) = nothing := by rw [Stands] at sb; exact sb.trans none_
      have r := equal_goes base (j := j) f some_ code rfl rfl
      rw [sb, ite_eq_right this] at r
      exact Option.some.inj is ▸ r
    · cases is
  · split at is
    · rename_i none_
      have := unequal sb
      have sa : at64 s.mem (s.top - 16) = nothing := by rw [Stands] at sa; exact sa.trans none_
      have r := equal_goes base (j := j) f some_ code rfl rfl
      rw [sa, ite_eq_right (Ne.symm this)] at r
      exact Option.some.inj is ▸ r
    · cases is
  · rw [Stands] at sa sb; rw [truth_is] at is; exact Option.some.inj is ▸ less_goes base f some_ code sa sb
  · split at is
    · cases is
    · rename_i l k up
      rw [Stands] at sb
      obtain ⟨p, at_, lies, letters⟩ := spells sa
      have := f.lies lies
      refine Option.some.inj is ▸ take_goes base f some_ code up sb at_.1 (by omega) (by omega) ?_
      rw [Stands]
      refine ⟨p, by rw [List.length_take], by rw [List.length_take]; unfold Area.has at *; omega, fun i h => ?_⟩
      rw [List.getElem_take]; exact letters i (by rw [List.length_take] at h; omega)
  · split at is
    · cases is
    · rename_i l k up
      have sb := stands_number sb
      obtain ⟨p, at_, lies, items⟩ := stands_list sa
      have := f.lies lies
      refine Option.some.inj is ▸ take_goes base f some_ code up sb at_ (by omega) (by omega) ?_
      rw [Stands]
      exact ⟨p, by rw [List.length_take], by rw [List.length_take]; unfold Area.has at *; omega, items.take _⟩
  · exact Option.some.inj is ▸ texts_goes base f some_ code sa sb
  · rw [Stands] at sa sb
    split at is
    · rename_i both; exact Option.some.inj is ▸ nothings_goes base f some_ code (sa.trans both.1) (sb.trans both.2)
    · cases is
  · split at is
    · rename_i none_; exact Option.some.inj is ▸ text_nothing_goes base f some_ code (.inl ⟨sa, by rw [Stands] at sb; exact sb.trans none_⟩)
    · cases is
  · split at is
    · rename_i none_; exact Option.some.inj is ▸ text_nothing_goes base f some_ code (.inr ⟨by rw [Stands] at sa; exact sa.trans none_, sb⟩)
    · cases is
  · exact Option.some.inj is ▸ strings_goes base f some_ code sa sb
  · exact Option.some.inj is ▸ chains_goes base f some_ code sa sb
  · cases is

end Engine
