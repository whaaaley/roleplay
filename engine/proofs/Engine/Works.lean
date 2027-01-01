import Engine.Whole
import Roleplay.Accepts
import Roleplay.Placed

/-! The engine's call for calculations, from its first instruction to its answer. -/

namespace Engine
open Wasm Wasm.SmallStep
open Roleplay.File (File Worth Places Reckon Line)

variable {α : Type} {m : Module} {instance_ : ModuleInstance α}

/-- A call of one function of a module ends like this, with the values it gives (the last one first) and the memory by then. Every run ends, all end alike, and none traps. -/
def Leads (instance_ : ModuleInstance α) (function : Nat) (store : Store α) (arguments : List Value) (so : List Value → Mem → Prop) : Prop :=
  ∃ start, initConfig instance_ function store arguments = .ok start ∧
    TerminatesWith start (fun out after => so out after.wasm.mem) ∧ PartiallyMeets start (fun out after => so out after.wasm.mem) ∧ ∀ reason, ¬ TrapsWith start reason (fun _ => True)

/-- What a calculation leaves is its answer, as long as nothing called it. -/
theorem finishes (base : MachineStore α) {g : Ground} {s t : Now} {j : Junk} {names next : Nat} {w : Worth} (top : s.top = s.frame + 8 * names + 8) (f : Fine g s) (first : at64 s.mem (s.frame + 8 * names) = 0)
    (l : Lands g names s next (.answer w) t) : Reaches (head base t j) (gaveUp base t.mem) ∨ ∃ v, Stands t.mem (g.area t) w v ∧ Reaches (head base t j) ⟨.done [.i64 v, .i32 1], storeOf base t.mem⟩ := by
  obtain ⟨code, top', did, is⟩ := l
  have small := f.topSmall
  rcases begins_ base did.fine code with r | ⟨good, r⟩
  · exact .inl r
  · have frame := did.frame
    have more := code.behind
    have v := ends_step base { t with next := t.next + 4, left := t.left - 1 } j good (did.fine.code more) (names := names) (show at32 t.mem (t.next + 4) = .ofNat names from more.word did.fine)
      (show t.frame + 8 * names + 8 ≤ t.top by omega) (show at64 t.mem (t.frame + 8 * names) = 0 by rw [frame, below did (by omega) (by omega) (by omega)]; exact first)
    refine .inr ⟨_, is, ?_⟩
    have e : t.top - 8 = s.top := by omega
    exact e ▸ r.trans v

/-- How it begins: the place for where to go back to stays empty. -/
theorem enters_work (base : MachineStore α) {g : Ground} {at_ frame left names takes : Nat} (code : At g at_ [takes, names]) {mem : Mem} (holds : Has mem 0 (numbers g.words)) (file : 4 * g.words.length ≤ g.front) (front : g.front ≤ frame) (even : frame % 8 = 0)
    (inside : g.end_ ≤ mem.pages * 65536) (small : g.end_ ≤ 2 ^ 31) (fits : frame ≤ g.end_) (few : names ≤ 2 ^ 20) (time : left < 2 ^ 32) :
    let start : Config α := ⟨.running ⟨⟨[.i32 (.ofNat at_), .i32 (.ofNat frame), .i32 (.ofNat g.end_), .i32 (.ofNat left)], [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0], []⟩, workFunction.body, 2, [], [], []⟩, storeOf base mem⟩
    let s : Now := ⟨at_ + 8, frame, g.end_, left, frame + 8 * names + 8, mem.write64 (.ofNat (frame + 8 * names)) 0⟩
    Reaches start (gaveUp base mem) ∨ Fine g s ∧ Reaches start (head base s ⟨0, 0, 0, 0, 0, 0⟩) := by
  intro start s
  have last := code.fits
  simp only [List.length_cons, List.length_nil] at last
  have two : at32 mem (at_ + 4) = .ofNat names := by
    obtain ⟨x, y, is, rfl⟩ := code
    rw [is, numbers, List.map_append, List.map_append, Has.append, Has.append] at holds
    have := holds.1.2
    simp only [List.map_cons, List.length_map, Nat.zero_add, Has] at this
    exact this.2.2.2.2.2.1
  have reads : Reaches start ⟨.running ⟨⟨[.i32 (.ofNat at_), .i32 (.ofNat frame), .i32 (.ofNat g.end_), .i32 (.ofNat left)], [.i32 (.ofNat (frame + 8 * names)), .i32 0, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0], [.i32 (if UInt32.ofNat (frame + 8 * names + 8) > .ofNat g.end_ then 1 else 0)]⟩,
      workFunction.body.drop 12, 2, [], [], []⟩, storeOf base mem⟩ := by
    unfold start
    rw [show workFunction.body = workBefore ++ [.loop 0 0 workBody [] []] ++ [.const 0, .constI64 0] from rfl]
    unfold workBefore
    simp only [List.cons_append, List.nil_append, List.drop]
    walks
    refine Reaches.head (Step.load32 rfl (by rw [small32 (by omega)]; show at_ + 4 + 4 ≤ mem.pages * 65536; omega)) ?_
    rw [show UInt32.ofNat at_ + 4 = .ofNat (at_ + 4) from by rw [UInt32.add_comm]; exact four_on at_]
    rw [show (storeOf base mem).wasm.mem.read32 (UInt32.ofNat (at_ + 4)) = .ofNat names from two]
    walks
    rw [times8, add_ofNat, eight_on]
    exact ⟨_, .refl _⟩
  have rest : workFunction.body.drop 12 = [.iff 0 0 [.const 0, .constI64 0, .ret] [] [] [], .localGet 4, .constI64 0, .store64 0, .localGet 4, .const 8, .add, .localSet 4, .localGet 0, .const 8, .add,
    .localSet 0, .loop 0 0 workBody [] [], .const 0, .constI64 0] := rfl
  rw [rest] at reads
  by_cases full : g.end_ < frame + 8 * names + 8
  · refine .inl (reads.trans ?_)
    refine Reaches.head (Step.iff (ite_eq_left ?_).symm) ?_
    · rw [ite_eq_left ((gt_ofNat (by omega) (by omega)).mpr full)]; decide
    walks
    exact ⟨_, .single .returnFromFunction⟩
  · refine .inr ⟨?_, reads.trans ?_⟩
    · exact ⟨show frame ≤ frame + 8 * names + 8 by omega, show frame + 8 * names + 8 ≤ g.end_ by omega, time, front, file, le_refl _, inside, small, ⟨even, show (frame + 8 * names + 8) % 8 = 0 by omega⟩,
        holds_same (m := mem) rfl (write64_same _ (by omega) _ (.inl (by simp only [numbers, List.length_map]; omega))) holds⟩
    · refine Reaches.head (Step.iff (ite_eq_right ?_).symm) ?_
      · rw [ite_eq_right (fun h => full ((gt_ofNat (by omega) (by omega)).mp h))]; decide
      walks
      stores64 (by omega) (show _ ≤ mem.pages * 65536 by omega)
      walks
      refine Reaches.head Step.loop (Reaches.of_eq ?_)
      rw [eight_on, eight_on]
      rfl

theorem stood (f : File) (small : ∀ r ∈ f.functions, r.names ≤ 2 ^ 20) {front end_ : Nat} : Stood ⟨f.words, front, end_⟩ f.functions f.called where
  there i r is := by
    obtain ⟨before, behind, words, begins⟩ := f.stands_at (i := f.calculations.length + i) (r := r) (by rw [List.getElem?_append_right (by simp)]; simpa using is)
    refine ⟨before, behind, words, ?_⟩
    rw [File.called, List.getD_eq_getElem?_getD, List.getElem?_drop, begins]
    rfl
  few := small

/-- The engine works out what a calculation means, for every file, every calculation in it and all inputs. Its answer stands in the memory as the meaning says, or it says that it ran out of time or room.
It never traps, and it always ends. What the inputs have to be is said by `means`: a calculation that means nothing for them isn't spoken of here. -/
theorem works_out_what_it_says (hm : Decoder.Wat.decode source = .ok m) (h : instance_.module = m) (store : Store α) {f : File} (small : ∀ r ∈ f.calculations.map (·.2) ++ f.functions, r.names ≤ 2 ^ 20)
    {i : Nat} {fails : String} {r : Reckon} (is : f.calculations[i]? = some (fails, r)) {front frame end_ left : Nat} (holds : Has store.mem 0 (numbers f.words))
    (file : 4 * f.words.length ≤ front) (stack : front ≤ frame ∧ frame ≤ end_ ∧ frame % 8 = 0) (inside : end_ ≤ store.mem.pages * 65536 ∧ end_ ≤ 2 ^ 31) (time : left < 2 ^ 32)
    {inputs : List Worth} (stand : AllStand store.mem ⟨front, end_, end_⟩ inputs frame) {depth : Nat} {w : Worth} (means : Reckon.worth f.functions depth r inputs = some w) :
    ∃ at_, f.begins[i]? = some at_ ∧ Leads instance_ 3 store [.i32 (.ofNat left), .i32 (.ofNat end_), .i32 (.ofNat frame), .i32 (.ofNat at_)] (fun out mem =>
      out = [.i64 0, .i32 0] ∨ ∃ v heap, out = [.i64 v, .i32 1] ∧ Stands mem ⟨front, heap, end_⟩ w v) := by
  obtain rfl : m = engine := Except.ok.inj (hm.symm.trans engine_is_source)
  obtain ⟨before, behind, words, begins⟩ := f.stands_at (i := i) (r := r) (by rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp is).1)]; simp [is])
  refine ⟨_, begins, ?_⟩
  let g : Ground := ⟨f.words, front, end_⟩
  let base : MachineStore α := ⟨{ instances := #[instance_], entry := ⟨0⟩ }, store⟩
  have code : At g (4 * before.length) (r.code f.called) := ⟨before, behind, words, rfl⟩
  have known := knows (base := base) (stood f (fun r member => small r (List.mem_append_right _ member)) (front := front) (end_ := end_)) depth
  obtain ⟨takes, few, goes⟩ := known.func means
  have names : r.names ≤ 2 ^ 20 := small r (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? is, rfl⟩))
  suffices reaches : ∃ out mem, Reaches ⟨.running ⟨⟨[.i32 (.ofNat (4 * before.length)), .i32 (.ofNat frame), .i32 (.ofNat end_), .i32 (.ofNat left)], [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i64 0, .i64 0], []⟩, workFunction.body, 2, [], [], []⟩, storeOf base store.mem⟩
      ⟨.done out, storeOf base mem⟩ ∧ (out = [.i64 0, .i32 0] ∨ ∃ v heap, out = [.i64 v, .i32 1] ∧ Stands mem ⟨front, heap, end_⟩ w v) by
    obtain ⟨out, mem, ⟨trace, steps⟩, so⟩ := reaches
    have ends : TerminatesWith _ (fun out (after : MachineStore α) => out = [.i64 0, .i32 0] ∨ ∃ v heap, out = [.i64 v, .i32 1] ∧ Stands after.wasm.mem ⟨front, heap, end_⟩ w v) := ⟨trace, _, _, steps, so⟩
    exact ⟨_, by simp [initConfig, h, engine, workFunction, Function.toLocals, Function.numParams, base, storeOf]; exact ⟨rfl, rfl⟩, ends, ends.toPartiallyMeets, fun _ trapped => ends.not_trapsWith trapped⟩
  rcases enters_work base (g := g) (left := left) ((code.append (one := [_, _])).1) holds file stack.1 stack.2.2 inside.1 inside.2 stack.2.1 names time with r' | ⟨fine, r'⟩
  · exact ⟨_, _, r', .inl rfl⟩
  · have same : Same store.mem (store.mem.write64 (.ofNat (frame + 8 * r.names)) 0) 0 (frame + 8 * r.names) := write64_same _ (by have := inside.2; omega) _ (.inl (le_refl _))
    have smallEnd := inside.2
    have held : Held (store.mem.write64 (.ofNat (frame + 8 * r.names)) 0) ⟨front, end_, end_⟩ frame (begun inputs r.names) := by
      intro k v worth
      obtain ⟨near, got⟩ := begun_worth worth
      rw [(same.within (low' := frame + 8 * k) (high' := frame + 8 * k + 8) (by omega) (by omega)).at64 (by omega)]
      refine got ▸ (allStand_iff.mp stand k near).still ⟨rfl, rfl, le_refl _, ⟨by dsimp only; omega, by dsimp only; omega⟩, same.within (le_refl _) (by dsimp only; omega), fun i l h => by dsimp only at l h; omega⟩
    rcases goes (j := ⟨0, 0, 0, 0, 0, 0⟩) fine ((code.append (one := [_, _])).2) rfl held with ⟨m', r''⟩ | ⟨t, j, r'', lands⟩
    · exact ⟨_, _, r'.trans r'', .inl rfl⟩
    · rcases finishes base rfl fine (at64_write64 ..) lands (j := j) with r3 | ⟨v, stands, r3⟩
      · exact ⟨_, _, (r'.trans r'').trans r3, .inl rfl⟩
      · exact ⟨_, _, (r'.trans r'').trans r3, .inr ⟨v, t.heap, rfl, stands⟩⟩

/-- Both halves together, for a file that passes the check: whatever goes in, as long as it fits, the engine gives a value of the kind that the file promises, or says that it ran out of time or room. Nothing is left to be assumed about the calculation itself. -/
theorem always_gives_what_is_promised (hm : Decoder.Wat.decode source = .ok m) (h : instance_.module = m) (store : Store α) {f : File} (passes : f.fits = true)
    {i : Nat} {fails : String} {r : Reckon} (is : f.calculations[i]? = some (fails, r)) {front frame end_ left : Nat} (holds : Has store.mem 0 (numbers f.words))
    (file : 4 * f.words.length ≤ front) (stack : front ≤ frame ∧ frame ≤ end_ ∧ frame % 8 = 0) (inside : end_ ≤ store.mem.pages * 65536 ∧ end_ ≤ 2 ^ 31) (time : left < 2 ^ 32)
    {inputs : List Worth} (stand : AllStand store.mem ⟨front, end_, end_⟩ inputs frame) (fit : Roleplay.File.Fit.allHold (Roleplay.File.Shape.fits r.takes) inputs) :
    ∃ at_ w, f.begins[i]? = some at_ ∧ r.gives.fit.holds w ∧ (∃ depth, Reckon.worth f.functions depth r inputs = some w) ∧
      Leads instance_ 3 store [.i32 (.ofNat left), .i32 (.ofNat end_), .i32 (.ofNat frame), .i32 (.ofNat at_)] (fun out mem =>
        out = [.i64 0, .i32 0] ∨ ∃ v heap, out = [.i64 v, .i32 1] ∧ Stands mem ⟨front, heap, end_⟩ w v) := by
  have mem : r ∈ f.calculations.map (·.2) ++ f.functions := List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? is, rfl⟩)
  obtain ⟨depth, w, means, kind⟩ := Roleplay.File.refuses_what_does_not_fit passes mem fit
  have small : ∀ r ∈ f.calculations.map (·.2) ++ f.functions, r.names ≤ 2 ^ 20 := fun r mem => Roleplay.File.names_are_few passes mem
  obtain ⟨at_, begins, leads⟩ := works_out_what_it_says hm h store small is holds file stack inside time stand means
  exact ⟨at_, w, begins, kind, ⟨depth, means⟩, leads⟩

end Engine
