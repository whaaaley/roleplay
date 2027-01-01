import Roleplay.File

/-! Where the steps of each calculation stand in the file is where the file says they do. -/

namespace Roleplay.File

mutual
/-- How long the steps are doesn't depend on where the functions stand. -/
theorem Tree.long (b c : List Nat) : ∀ t : Tree, (t.code b).length = (t.code c).length
  | .fixed _ | .text _ | .name _ => by simp [Tree.code]
  | .one _ of => by simp [Tree.code, Tree.long b c of]
  | .two _ left right => by simp [Tree.code, Tree.long b c left, Tree.long b c right]
  | .both left right => by simp [Tree.code, Tree.long b c left, Tree.long b c right]
  | .part _ of => by simp [Tree.code, Tree.long b c of]
  | .call _ inputs => by simp [Tree.code, Tree.allLong b c inputs]
  | .list items => by simp [Tree.code, Tree.allLong b c items]
  | .bind _ is then_ => by simp [Tree.code, Tree.long b c is, Tree.long b c then_]
  | .keep _ _ _ of only is => by simp [Tree.code, loop, Tree.long b c of, Tree.long b c is, Tree.onlyLong b c loopHead only]
  | .sum _ _ of is => by simp [Tree.code, loop, Tree.long b c of, Tree.long b c is]
  | .some _ _ of is => by simp [Tree.code, loop, Tree.long b c of, Tree.long b c is]
theorem Tree.allLong (b c : List Nat) : ∀ l : List Tree, (Tree.allCode b l).length = (Tree.allCode c l).length
  | [] => by simp [Tree.allCode]
  | t :: more => by simp [Tree.allCode, Tree.long b c t, Tree.allLong b c more]
theorem Tree.onlyLong (b c : List Nat) : ∀ (from_ : Nat) (l : List Tree), (Tree.onlyCode b from_ l).length = (Tree.onlyCode c from_ l).length
  | _, [] => by simp [Tree.onlyCode]
  | from_, t :: more => by simp [Tree.onlyCode, Tree.long b c t, Tree.onlyLong b c _ more]
end

mutual
theorem Line.long (b c : List Nat) (names : Nat) : ∀ l : Line, (l.code b names).length = (l.code c names).length
  | .set _ is => by simp [Line.code, Tree.long b c is]
  | .if_ holds lines => by simp [Line.code, Tree.long b c holds, Line.allLong b c names lines]
  | .ret is => by simp [Line.code, Tree.long b c is]
theorem Line.allLong (b c : List Nat) (names : Nat) : ∀ l : List Line, (Line.allCode b names l).length = (Line.allCode c names l).length
  | [] => by simp [Line.allCode]
  | l :: more => by simp [Line.allCode, Line.long b c names l, Line.allLong b c names more]
end

theorem Reckon.long (b c : List Nat) (r : Reckon) : (r.code b).length = (r.code c).length := by simp [Reckon.code, Line.allLong b c]

theorem placed_length : ∀ (at_ : Nat) (l : List Reckon), (placed at_ l).length = l.length
  | _, [] => rfl
  | _, r :: more => by simp [placed, placed_length _ more]

/-- The steps of one of them, with those of the others before and behind. -/
theorem placed_at (b : List Nat) : ∀ (l : List Reckon) (at_ i : Nat) (r : Reckon), l[i]? = some r →
    ∃ before behind, l.flatMap (·.code b) = before ++ r.code b ++ behind ∧ (placed at_ l)[i]? = some (4 * (at_ + before.length))
  | [], _, _, _, h => by simp at h
  | r :: more, at_, 0, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨[], more.flatMap (·.code b), by simp, by simp [placed]⟩
  | r :: more, at_, i + 1, s, h => by
    obtain ⟨before, behind, is, there⟩ := placed_at b more (at_ + (r.code []).length) i s (by simpa using h)
    refine ⟨r.code b ++ before, behind, by simp [is], ?_⟩
    simp only [placed, List.getElem?_cons_succ, there, List.length_append, Reckon.long b [] r]
    congr 2; omega

theorem zipped_length : ∀ (heads : List (List Nat)) (begins : List Nat), heads.length ≤ begins.length → ((heads.zip begins).flatMap (fun (head, at_) => head ++ [at_])).length = (heads.map (·.length + 1)).sum
  | [], _, _ => by simp
  | h :: more, [], l => by simp at l
  | h :: more, b :: begins, l => by
    simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, zipped_length more begins (by simpa using l), List.length_singleton, List.map_cons, List.sum_cons]

/-- What stands in front of the byte of each calculation. -/
def File.heads (f : File) : List (List Nat) := f.calculations.map (fun ((fails, r) : String × Reckon) => word fails ++ r.words)

/-- How many numbers stand in front of all steps. -/
def File.ahead (f : File) : Nat := f.front.length + 3 + ((f.heads ++ f.functions.map Reckon.words).map (·.length + 1)).sum

/-- At which byte the steps of each begin: first the calculations, then the functions. -/
def File.begins (f : File) : List Nat := placed f.ahead (f.calculations.map (·.2) ++ f.functions)

/-- The same for the functions alone, which is what a call counts by. -/
def File.called (f : File) : List Nat := f.begins.drop f.calculations.length

/-- The file says itself where the steps of each calculation and each function begin. -/
theorem File.stands_at (f : File) {i : Nat} {r : Reckon} (h : (f.calculations.map (·.2) ++ f.functions)[i]? = some r) :
    ∃ before behind, f.words = before ++ r.code f.called ++ behind ∧ f.begins[i]? = some (4 * before.length) := by
  obtain ⟨before, behind, is, there⟩ := placed_at f.called _ f.ahead i r h
  have many : f.begins.length = f.calculations.length + f.functions.length := by simp [File.begins, placed_length]
  let all := (f.calculations.map (·.2) ++ f.functions).flatMap (·.code f.called)
  let head := f.front ++ (f.calculations.length :: (((f.heads.zip f.begins).flatMap (fun (head, at_) => head ++ [at_])) ++
      f.functions.length :: (((f.functions.map Reckon.words).zip f.called).flatMap (fun (head, at_) => head ++ [at_]) ++ [all.length])))
  have words : f.words = head ++ all := by
    have : f.words = f.front ++ (f.calculations.length :: ((f.heads.zip f.begins).flatMap (fun (head, at_) => head ++ [at_])) ++
      f.functions.length :: (((f.functions.map Reckon.words).zip f.called).flatMap (fun (head, at_) => head ++ [at_])) ++ all.length :: all) := rfl
    rw [this]; simp [head]
  have long : head.length = f.ahead := by
    have one := zipped_length f.heads f.begins (by simp [File.heads, many])
    have two := zipped_length (f.functions.map Reckon.words) f.called (by simp [File.called, many])
    simp only [head, File.ahead, List.length_append, List.length_cons, List.length_nil, one, two, List.map_append, List.sum_append]
    omega
  refine ⟨head ++ before, behind, by rw [words]; show head ++ (f.calculations.map (·.2) ++ f.functions).flatMap (·.code f.called) = _; rw [is]; simp, ?_⟩
  rw [File.begins, there, List.length_append, long]

end Roleplay.File
