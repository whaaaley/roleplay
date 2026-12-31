import Roleplay.Examples
import Roleplay.Theorems

/-! A program that is proven itself: what `updateBookmark` is for, for every bookmark, every person and every title. The theorems elsewhere hold for all programs and can't know this. -/

namespace Roleplay.Examples

/-- ```
test "Whoever gets an answer has changed the title, and nothing else"
  given article: bookmark, asker: user, newTitle: bookmark.title
  const answer = asker asks updateBookmark(article.id, newTitle)
  if (answer == Worked)
    expect read bookmark where { id: article.id } == article with { title: newTitle }
``` -/
theorem title_is_new {w after : World} {c : Caller} {input : Name → Val} {n : Nat} {article : Row} {values : List (Field × Val)}
    (id : input "id" = .ref n) (there : w.rows n = some article)
    (served : updateBookmark.serve bookmark w c input = some (.fields values, after)) :
    after.rows n = some (article.with [("title", input "newTitle")]) := by
  have asked : ∀ fields r, bookmark.look w c n fields = some r → r.id = n ∧ r.sets = [] := by
    intro fields r h; unfold Table.look at h; split at h <;> cases h; exact ⟨rfl, rfl⟩
  simp only [Proc.serve, updateBookmark, Proc.run, Expr.eval, id, Option.bind_eq_bind, Option.bind_some] at served
  generalize found : bookmark.look w c n _ = o at served
  cases o with
  | none => simp [Env.set, Answer.eval] at served
  | some r =>
    obtain ⟨at_n, fresh⟩ := asked _ _ found
    cases url : r.asked "url" <;> cases named : r.asked "id" <;>
      simp [Env.set, evalSets, Expr.eval, Answer.eval, getAll, Found.get, List.lookup, fresh, at_n, url, named] at served
    split at served
    · simp only [Prod.mk.injEq, Option.some.injEq] at served
      rw [← served.2]; simp [World.apply, there]
    · simp at served

/-- ```
test "Only the owner and the team's editors change a bookmark's title"
  given article: bookmark, asker: user, newTitle: bookmark.title
  asker asks updateBookmark(article.id, newTitle)
  if (!(asker == article.owner || asker in editor(article.team)))
    expect read bookmark where { id: article.id } pick { title } == article pick { title }
``` -/
theorem others_change_nothing {w after : World} {c : Caller} {input : Name → Val} {n : Nat} {article new : Row} {reply : Reply}
    (there : w.rows n = some article) (served : updateBookmark.serve bookmark w c input = some (reply, after))
    (now : after.rows n = some new)
    (other : (Who.field "owner").has w c article = false ∧ (Who.role "editor" "team").has w c article = false) :
    new "title" = article "title" := by
  by_cases same : new "title" = article "title"
  · exact same
  · have := (writes_need_right served there now same).1
    simp [Table.mayEdit, bookmark, other] at this

/-! ## A program with a mistake

It writes the new title into the address. It compiles, keeps to `only`, and asks for every right, since an editor may change both. Only the proof about what it is for notices. -/

def wrong : Proc :=
  .read "found" (.param "id") ["id", "title", "url"] <|
  .ifNothing "found" (.ret .notFound) <|
  .change "updated" "found" [("url", .param "newTitle")] <|
  .save "updated" (.pick "updated" ["id", "title", "url"])

#guard wrong.compiles
#guard wrong.within [.param "id"] fun _ => none

/-- The same sentence is false for it, and this is an example that shows it. -/
theorem wrong_is_wrong : ∃ (w after : World) (c : Caller) (input : Name → Val) (n : Nat) (article : Row) (values : List (Field × Val)),
    input "id" = .ref n ∧ w.rows n = some article ∧
    wrong.serve bookmark w c input = some (.fields values, after) ∧
    after.rows n ≠ some (article.with [("title", input "newTitle")]) := by
  refine ⟨world, _, { id := some mia, is := fun _ => false },
    (fun | "id" => .ref article | "newTitle" => .text "New" | _ => .nothing), article, stored, _, rfl, rfl, rfl, ?_⟩
  intro h
  have := congrFun (Option.some.inj h) "title"
  revert this; decide

end Roleplay.Examples
