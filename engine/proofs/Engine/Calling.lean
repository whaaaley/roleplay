import Engine.Leaves
import Engine.Two

/-! Making a list of values, and calling a function, give what the calculation says they do. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places truth nothing)

variable {α : Type} (base : MachineStore α)

theorem list_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (code : At g s.next [8]) {items : List Worth} (room : s.frame + 8 * items.length + 8 ≤ s.top)
    (many : at64 s.mem (s.top - 8) = .ofNat items.length) (all : AllStand s.mem (g.area s) items (s.top - 8 - 8 * items.length)) :
    Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 8 - 8 * items.length) (.list items)) := by
  have left := f.left; have small := f.topSmall; have even := f.even; have heap := f.heap; have end_ := f.small; have front := f.front
  generalize hn : items.length = n at *
  refine starts base f code fun good => ?_
  have fits : s.top + 8 ≤ s.heap := good.fits
  obtain ⟨j', r⟩ := list_step base { s with next := s.next + 4, left := s.left - 1 } j good (n := n) (by omega) many (show 8 + 8 * n ≤ s.top by omega) (show s.top + 8 * n < 2 ^ 32 by omega)
  by_cases full : s.heap < s.top - 8 + 8 * n
  · exact .stop base (r.trans (Reaches.of_eq (ite_eq_left full)))
  · have r := r.trans (Reaches.of_eq (ite_eq_right full))
    obtain ⟨did, put⟩ := puts (t := lists { s with next := s.next + 4, left := s.left - 1 } n) f (m := copies n s.mem (s.top - 8) s.heap) (place := s.top - 8 - 8 * n) (v := slice n (s.heap - 8 * n))
      (show s.left - 1 < 2 ^ 32 by omega) rfl rfl (show s.heap - 8 * n ≤ s.heap by omega) rfl (copies_pages ..) (by omega) (show s.top - 8 - 8 * n + 8 ≤ s.heap - 8 * n by omega) (by omega)
      (copies_same n _ _ _ _ _ (by omega) (by omega) (.inl (show s.heap - 8 * n ≤ s.heap - 8 * n by omega))) (copies_same n _ _ _ _ _ (by omega) (by omega) (.inr (le_refl _)))
    refine .now base r ⟨rfl, rfl, did, ?_⟩
    rw [put, Stands, hn]
    refine ⟨s.heap - 8 * n, rfl, .inr ⟨le_refl _, show s.heap - 8 * n + 8 * n ≤ g.end_ by omega⟩, all.moved (did.still f) (by omega) (by omega) ?_⟩
    rw [hn]
    intro i l
    have := copies_moved n s.mem (s.top - 8) s.heap (by omega) (by omega) (by omega) (by omega) i l
    rw [← this]
    exact write64_same _ (a := s.top - 8 - 8 * n) (by omega) _ (low := s.heap - 8 * n) (high := s.heap) (.inr (by omega)) _ (by omega) (by omega)

/-- The names a function begins with. -/
def begun (inputs : List Worth) (names : Nat) : Places := inputs.map some ++ List.replicate (names - inputs.length) none

theorem begun_length {inputs : List Worth} {names : Nat} (h : inputs.length ≤ names) : (begun inputs names).length = names := by simp [begun]; omega

theorem begun_worth {inputs : List Worth} {names i : Nat} {w : Worth} (h : (begun inputs names).worth i = some w) : ∃ k : i < inputs.length, inputs[i] = w := by
  unfold begun Places.worth at h
  by_cases near : i < inputs.length
  · refine ⟨near, ?_⟩
    rw [List.getElem?_append_left (by simpa using near)] at h
    simpa [near] using h
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate] at h
    split at h <;> simp at h

/-- `body` is what is known of the function: from its first step on it comes to where it gives its answer. -/
theorem call_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) {goal names : Nat} (code : At g s.next [6, goal]) {inputs : List Worth} {steps : List Nat} (there : At g goal (inputs.length :: names :: steps))
    (few : inputs.length ≤ names) (small_ : names ≤ 2 ^ 20) (room : s.frame + 8 * inputs.length ≤ s.top) (all : AllStand s.mem (g.area s) inputs (s.top - 8 * inputs.length)) {w : Worth}
    (body : ∀ t j, Fine g t → At g t.next steps → t.top = t.frame + 8 * names + 8 → Held t.mem (g.area t) t.frame (begun inputs names) →
      Ends base (head base t j) (fun u => At g u.next [7, names] ∧ u.top = t.top + 8 ∧ Did g names t.top t u ∧ Stands u.mem (g.area u) w (at64 u.mem t.top))) :
    Ends base (head base s j) (Gives g 0 s (s.next + 8) (s.top - 8 * inputs.length) w) := by
  have left := f.left; have small := f.topSmall; have even := f.even; have heap := f.heap; have end_ := f.small; have front := f.front; have low := f.low; have file := f.file
  have more := code.behind
  have goalFits := there.fits
  have nextFits := code.fits
  simp only [List.length_cons, List.length_nil] at goalFits nextFits
  have inside := f.inside; have upper := f.fits
  have called : Ends base (head base s j) (fun t => t = { s with next := goal + 8, left := t.left, frame := s.top - 8 * inputs.length, top := s.top - 8 * inputs.length + 8 * names + 8, mem := s.mem.write64 (.ofNat (s.top - 8 * inputs.length + 8 * names)) (slice s.frame (s.next + 8)) } ∧
      t.left < 2 ^ 32 ∧ s.top - 8 * inputs.length + 8 * names + 8 ≤ s.heap) := by
    refine starts base f code fun good => ?_
    obtain ⟨j', r⟩ := call_step base { s with next := s.next + 4, left := s.left - 1 } j good (f.code more) (goal := goal) (takes := inputs.length) (names := names)
      (show at32 s.mem (s.next + 4) = .ofNat goal from more.word f) ⟨by omega, show goal + 8 ≤ s.mem.pages * 65536 by omega⟩ (show at32 s.mem goal = .ofNat inputs.length from there.word f) (show at32 s.mem (goal + 4) = .ofNat names from there.behind.word f) (show 8 * inputs.length ≤ s.top by omega) (show s.top - 8 * inputs.length + 8 * names + 8 < 2 ^ 32 by omega)
    by_cases full : s.heap < s.top - 8 * inputs.length + 8 * names + 8
    · exact .stop base (r.trans (Reaches.of_eq (ite_eq_left full)))
    · exact .now base (r.trans (Reaches.of_eq (ite_eq_right full))) ⟨rfl, show s.left - 1 < 2 ^ 32 by omega, by omega⟩
  generalize hF : s.top - 8 * inputs.length = F at *
  refine called.then base fun t k is => ?_
  obtain ⟨is, leftT, fitsT⟩ := is
  have same : ∀ {low high}, high ≤ F + 8 * names ∨ F + 8 * names + 8 ≤ low → Same s.mem t.mem low high := fun h => by rw [is]; exact write64_same _ (by omega) _ h
  have fT : Fine g t := by
    have holds := f.file_holds (n := t.mem) (by rw [is]; rfl) (same (.inl (by omega)))
    rw [is]
    rw [is] at holds
    exact ⟨show F ≤ F + 8 * names + 8 by omega, fitsT, leftT, show g.front ≤ F by omega, file, heap, inside, end_, ⟨show F % 8 = 0 by omega, show (F + 8 * names + 8) % 8 = 0 by omega⟩, holds⟩
  have tF : t.frame = F := by rw [is]
  have tTop : t.top = F + 8 * names + 8 := by rw [is]
  have tHeap : t.heap = s.heap := by rw [is]
  have still : Still s.mem t.mem (g.area s) (g.area t) := ⟨rfl, rfl, le_of_eq tHeap, f.small_, same (.inl (show g.front ≤ _ by omega)), same (.inr (show _ ≤ s.heap by omega))⟩
  have held : Held t.mem (g.area t) t.frame (begun inputs names) := by
    intro i v h
    obtain ⟨near, got⟩ := begun_worth h
    rw [tF, (same (low := F + 8 * i) (high := F + 8 * i + 8) (.inl (by omega))).at64 (by omega)]
    exact got ▸ (allStand_iff.mp all i near).still still
  refine (body t k fT (by rw [is]; exact there.behind.behind) (by rw [tTop, tF]) held).then base fun u k' did => ?_
  obtain ⟨at_, uTop, did, stands⟩ := did
  have fU := did.fine
  have uF : u.frame = F := did.frame.trans tF
  have uHeap := did.heap
  have upper' := fU.fits
  have leftU := fU.left
  have moreU := at_.behind
  have behind := did.between
  rw [tF, tTop] at behind
  refine starts base fU at_ fun good => ?_
  have stood : at64 u.mem (u.frame + 8 * names) = slice s.frame (s.next + 8) := by
    rw [uF, (behind.within (low' := F + 8 * names) (high' := F + 8 * names + 8) (le_refl _) (le_refl _)).at64 (by omega), is]
    exact at64_write64 ..
  obtain ⟨j', r⟩ := back_step base { u with next := u.next + 4, left := u.left - 1 } k' good (fU.code moreU) (names := names) (frame := s.frame) (next := s.next + 8)
    (show at32 u.mem (u.next + 4) = .ofNat names from moreU.word fU) (show u.frame + 8 * names + 8 ≤ u.top by omega) stood (by omega) ⟨by omega, by omega⟩
  have value : at64 u.mem (u.top - 8) = at64 u.mem t.top := by rw [uTop, Nat.add_sub_cancel]
  have wrote : ∀ {low high}, high ≤ F ∨ F + 8 ≤ low → Same u.mem (u.mem.write64 (.ofNat F) (at64 u.mem t.top)) low high := fun h => write64_same _ (by omega) _ h
  have before := did.before
  have later := did.behind
  rw [tF] at before
  rw [tHeap] at later
  refine .now base (t := { u with next := s.next + 8, left := u.left - 1, frame := s.frame, top := F + 8, mem := u.mem.write64 (.ofNat F) (at64 u.mem t.top) }) (j := j') (r.trans (Reaches.of_eq (by
    unfold backs; dsimp only; rw [value, uF]))) ?_
  have all_ : ∀ {low high}, high ≤ F → Same s.mem (u.mem.write64 (.ofNat F) (at64 u.mem t.top)) low high := fun h => ((same (.inl (by omega))).trans (before.within (Nat.zero_le _) h)).trans (wrote (.inl h))
  have gives : Did g 0 F s { u with next := s.next + 8, left := u.left - 1, frame := s.frame, top := F + 8, mem := u.mem.write64 (.ofNat F) (at64 u.mem t.top) } :=
    ⟨⟨show s.frame ≤ F + 8 by omega, show F + 8 ≤ u.heap by omega, show u.left - 1 < 2 ^ 32 by omega, front, file, fU.heap, fU.inside, end_, ⟨even.1, show (F + 8) % 8 = 0 by omega⟩,
        fU.file_holds rfl (wrote (.inl (by omega)))⟩, rfl, show u.heap ≤ s.heap by omega, all_ (by omega), all_ (le_refl _),
      ((same (.inr (by omega))).trans later).trans (wrote (.inr (by omega)))⟩
  refine ⟨rfl, rfl, gives, ?_⟩
  dsimp only
  rw [at64_write64]
  exact stands.still ⟨rfl, rfl, le_refl _, fU.small_, wrote (.inl (show g.front ≤ F by omega)), wrote (.inr (show F + 8 ≤ u.heap by omega))⟩

end Engine
