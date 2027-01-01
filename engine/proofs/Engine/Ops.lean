import Engine.Goes

/-! Each step that works something out gives what the calculation says it does. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (Worth Places truth nothing)

variable {α : Type} (base : MachineStore α)

theorem slice_rest {n p : Nat} (h : p + 8 < 2 ^ 32) (k : n + 1 < 2 ^ 32) : slice (n + 1) p - 4294967288 = slice n (p + 8) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, slice_toNat (by omega) k]; show 4294967288 ≤ _; omega), slice_toNat (by omega) k, slice_toNat h (by omega)]
  show _ - 4294967288 = _
  omega

theorem truth_if (b : Prop) [Decidable b] : truth (decide b) = .number (if b then 1 else 0) := by unfold truth; by_cases b <;> simp [*]

theorem Fine.small_ {g : Ground} {s : Now} (f : Fine g s) : (g.area s).front < 2 ^ 32 ∧ (g.area s).end_ < 2 ^ 32 := by
  have := f.small; have := f.front; have := f.low; have := f.fits; have := f.heap
  exact ⟨by dsimp only [Ground.area]; omega, by dsimp only [Ground.area]; omega⟩

theorem Fine.lies {g : Ground} {s : Now} (f : Fine g s) {low high : Nat} (h : (g.area s).has low high) : high ≤ 2 ^ 31 ∧ high ≤ s.mem.pages * 65536 := by
  have := f.small; have := f.front; have := f.low; have := f.fits; have := f.heap; have := f.inside
  unfold Area.has Ground.area at h; dsimp only at h; omega

/-- A number of letters or items is one of 64 bits. -/
theorem one_goes {g : Ground} {s : Now} {j : Junk} (f : Fine g s) (some_ : s.frame + 8 ≤ s.top) {how : Nat} {a b : Worth} (is : Roleplay.File.one how a = some b)
    (code : At g s.next [how]) (stands : Stands s.mem (g.area s) a (at64 s.mem (s.top - 8))) : Ends base (head base s j) (Gives g 0 s (s.next + 4) (s.top - 8) b) := by
  have small := f.small; have low := f.low; have fits := f.fits; have heap := f.heap; have even := f.even; have left := f.left
  refine starts base f code fun good => ?_
  unfold Roleplay.File.one at is
  have simple : ∀ v, b = .number v → Gives g 0 s (s.next + 4) (s.top - 8) b (swap { s with next := s.next + 4, left := s.left - 1 } v) := fun v h => by
    obtain ⟨did, put⟩ := puts (t := swap { s with next := s.next + 4, left := s.left - 1 } v) f (m := s.mem) (place := s.top - 8) (v := v) (show s.left - 1 < 2 ^ 32 by omega) rfl
      (show s.top = _ by omega) (le_refl _) rfl rfl (by omega) (show s.top - 8 + 8 ≤ s.heap by omega) (by omega) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    exact ⟨rfl, show s.top = _ by omega, did, by rw [h, Stands, put]⟩
  split at is
  · rw [Stands] at stands
    obtain ⟨j', r⟩ := not_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega)
    refine .now base r (simple _ ?_)
    rw [← Option.some.inj is, truth_if]
    dsimp only
    rw [stands]
  · rename_i l
    rw [Stands] at stands
    obtain ⟨p, at_, lies, _⟩ := stands
    have := (f.lies lies).1
    obtain ⟨j', r⟩ := long_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega)
    refine .now base r (simple _ ?_)
    dsimp only
    rw [at_, slice_high (by omega) (by omega), ← Option.some.inj is]
  · rename_i l
    rw [Stands] at stands
    obtain ⟨p, at_, lies, _⟩ := stands
    have := (f.lies lies).1
    obtain ⟨j', r⟩ := long_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega)
    refine .now base r (simple _ ?_)
    dsimp only
    rw [at_, slice_high (by omega) (by omega), ← Option.some.inj is]
  · rename_i x more
    have all := stands
    rw [Stands] at stands
    obtain ⟨p, at_, lies, items⟩ := stands
    rw [List.length_cons] at at_ lies
    have := (f.lies lies).1
    obtain ⟨j', r⟩ := rest_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega)
    refine .now base r ?_
    dsimp only
    rw [at_, slice_rest (by omega) (by omega)]
    obtain ⟨did, put⟩ := puts (t := swap { s with next := s.next + 4, left := s.left - 1 } (slice more.length (p + 8))) f (m := s.mem) (place := s.top - 8) (v := slice more.length (p + 8)) (show s.left - 1 < 2 ^ 32 by omega) rfl
      (show s.top = _ by omega) (le_refl _) rfl rfl (by omega) (show s.top - 8 + 8 ≤ s.heap by omega) (by omega) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    refine ⟨rfl, show s.top = _ by omega, did, ?_⟩
    rw [← Option.some.inj is, put]
    have rest : Stands s.mem (g.area s) (.list more) (slice more.length (p + 8)) := by
      rw [Stands]
      rw [AllStand] at items
      exact ⟨p + 8, rfl, by unfold Area.has at *; omega, items.2⟩
    exact rest.still (did.still f)
  · rename_i a
    rw [Stands] at stands
    rcases digits_step base { s with next := s.next + 4, left := s.left - 1 } j good (by dsimp only; omega) (by dsimp only; omega) with r | ⟨j', m, room, pages, before, behind, letters, r⟩
    · exact .stop base r
    · dsimp only at room pages before behind letters r
      rw [stands] at before letters r
      have few := written_few a
      generalize hl : Roleplay.File.written a = l at *
      refine .now base r ?_
      have up : s.top ≤ (s.heap - 4 * l.length) / 8 * 8 := by omega
      obtain ⟨did, put⟩ := puts (t := { s with next := s.next + 4, left := s.left - 1, heap := (s.heap - 4 * l.length) / 8 * 8, mem := m.write64 (.ofNat (s.top - 8)) (slice l.length (s.heap - 4 * l.length)) }) f
        (m := m) (place := s.top - 8) (v := slice l.length (s.heap - 4 * l.length)) (show s.left - 1 < 2 ^ 32 by omega) rfl
        (show s.top = _ by omega) (by dsimp only; omega) rfl pages (by omega) (by dsimp only; omega) (by omega) (before.within (le_refl _) (by dsimp only; omega)) (behind _)
      refine ⟨rfl, show s.top = _ by omega, did, ?_⟩
      rw [← Option.some.inj is, put, Stands]
      refine ⟨s.heap - 4 * l.length, by rw [List.length_map], .inr ⟨by dsimp only [Ground.area]; omega, by rw [List.length_map]; dsimp only [Ground.area]; omega⟩, fun i h => ?_⟩
      rw [List.length_map] at h
      rw [List.getElem_map, ← letters i h]
      exact (write64_same m (by omega) _ (.inr (by omega))).at32 (by omega)
  · cases is

end Engine
