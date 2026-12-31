import Roleplay.Compiles
import Roleplay.Only

/-! `updateBookmark` from docs/teams.md, and the first test from docs/tests.md. The build fails if one comes out differently. -/

namespace Roleplay.Examples

def bookmark : Table where
  fields := ["id", "owner", "team", "url", "title"]
  read _ := [.field "owner", .role "teamOwner" "team", .role "reader" "team", .role "editor" "team"]
  edit f := if f = "url" ∨ f = "title" then [.field "owner", .role "editor" "team"]
    else if f = "team" then [.field "owner"] else []

/-- ```
const found = read bookmark where { id } pick { id, title, url }
if (found == Nothing) return NotFound
const updated = found with { title: newTitle }
save updated
return updated pick { id, title, url }
``` -/
def updateBookmark : Proc :=
  .read "found" (.param "id") ["id", "title", "url"] <|
  .ifNothing "found" (.ret .notFound) <|
  .change "updated" "found" [("title", .param "newTitle")] <|
  .save "updated" (.pick "updated" ["id", "title", "url"])

-- mia owns the bookmark, cleo the team, ana edits, ben reads, dan has nothing to do with it.
def mia := 1
def ana := 2
def ben := 3
def cleo := 4
def dan := 5
def design := 10
def article := 20

def stored : Row
  | "id" => .ref article
  | "owner" => .ref mia
  | "team" => .ref design
  | "url" => .text "https://a.example"
  | "title" => .text "Old"
  | _ => .nothing

def world : World where
  rows n := if n = article then some stored else none
  roles name n := if n = design then
      match name with
      | "teamOwner" => [cleo]
      | "editor" => [ana]
      | "reader" => [ben]
      | _ => []
    else []

def asks (person : Option Nat) (p : Proc) (id : Nat := article) : Option (Reply × Option Val) :=
  (p.serve bookmark world { id := person, is := fun _ => false }
    (fun | "id" => .ref id | "newTitle" => .text "New" | _ => .nothing)).map
    fun (reply, after) => (reply, (after.rows article).map (· "title"))

def worked : Option (Reply × Option Val) :=
  some (.fields [("id", .ref article), ("title", .text "New"), ("url", .text "https://a.example")], some (.text "New"))
def notAllowed : Option (Reply × Option Val) := some (.refused "You may not do this.", some (.text "Old"))
def notThere : Option (Reply × Option Val) := some (.notFound, some (.text "Old"))

#guard asks (some mia) updateBookmark = worked
#guard asks (some ana) updateBookmark = worked
#guard asks (some ben) updateBookmark = notAllowed
#guard asks (some cleo) updateBookmark = notAllowed
#guard asks (some dan) updateBookmark = notThere
#guard asks none updateBookmark = notThere
#guard asks (some mia) updateBookmark (id := 21) = notThere

#guard updateBookmark.compiles && updateBookmark.namesFields bookmark
#guard updateBookmark.within [.param "id"] fun _ => none

/-! Programs that don't compile. -/

-- `found` may be Nothing
#guard !(Proc.read "found" (.param "id") ["title"] (.ret (.pick "found" ["title"]))).compiles
-- it uses a field that `read` doesn't name
#guard !(Proc.read "found" (.param "id") ["title"] <| .ifNothing "found" (.ret .notFound) <| .ret (.pick "found" ["url"])).compiles
-- it uses the id, which `read` doesn't name either
#guard !(Proc.read "found" (.param "id") ["title"] <| .ifNothing "found" (.ret .notFound) <|
  .ifHolds (.equal (.idOf "found") (.param "id")) (.ret .done) <| .ret .notFound).compiles
-- a comparison with Nothing doesn't stand alone
#guard !(Proc.ifHolds (.or (.equal (.param "id") (.lit .nothing)) (.equal .me (.param "id"))) (.ret .done) (.ret .notFound)).compiles
#guard !(Proc.ifHolds (.not (.not (.equal (.param "id") (.lit .nothing)))) (.ret .done) (.ret .notFound)).compiles
-- alone it is fine, as `==` and as `!=`
#guard (Proc.ifHolds (.equal (.param "id") (.lit .nothing)) (.ret .done) (.ret .notFound)).compiles
#guard (Proc.ifHolds (.not (.equal (.param "id") (.lit .nothing))) (.ret .done) (.ret .notFound)).compiles
-- a field the table doesn't have
#guard !(Proc.read "found" (.param "id") ["typo"] <| .ifNothing "found" (.ret .notFound) <| .ret (.pick "found" ["typo"])).namesFields bookmark
-- a name nobody made
#guard !(Proc.ret (.pick "other" ["title"])).compiles
-- it saves a bookmark that `only` doesn't name
#guard !(Proc.read "found" (.param "other") [] <| .ifNothing "found" (.ret .notFound) <| .save "found" .done).within
  [.param "id"] fun _ => none

end Roleplay.Examples
