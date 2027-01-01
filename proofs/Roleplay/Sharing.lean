import Roleplay.Several

/-! `sendShare` from docs/shares.md, with the three tables it touches. The build fails if a case comes out differently. -/

namespace Roleplay.Several.Sharing

def rowsWith (w : World) (table : Name) (f : Field) (v : Val) : List Row := (w.rows table).filter (· f == v)
def isFriend (w : World) (owner other : Val) : Bool := (w.find "friend" [("owner", owner), ("other", other)]).isSome

/-- `role friendOf(u) from friend where { other: u } take owner` -/
def friendOf : Who := .role (fun w u => (rowsWith w "friend" "other" u).map (· "owner")) "receiver"
/-- `role receiver(b) from share where { bookmark: b } && friend where { owner: receiver, other: sender } != Nothing take receiver` -/
def receiverOf : Who := .role (fun w b => ((rowsWith w "share" "bookmark" b).filter fun s => isFriend w (s "receiver") (s "sender")).map (· "receiver")) "id"
/-- `role linked(b) from shareLink where { bookmark: b } take token` -/
def linkedTo : Who := .secret (fun w b => (rowsWith w "shareLink" "bookmark" b).map (· "token")) "id"
/-- `role reader(s) from share where { id: s } && friend where { owner: receiver, other: sender } != Nothing take receiver` -/
def readerOf : Who := .role (fun w s => ((rowsWith w "share" "id" s).filter fun s => isFriend w (s "receiver") (s "sender")).map (· "receiver")) "id"

def tables : Tables
  | "friend" => {
      fields := ["id", "owner", "other"], unique := ["owner", "other"], points := [], add := [], attach := []
      read := fun _ => [.field "owner", .field "other"] }
  | "bookmark" => {
      fields := ["id", "owner", "url", "key", "title", "archiveStatus"], unique := ["owner", "key"], points := []
      add := [.field "owner"], attach := [.field "owner"]
      read := fun f => .field "owner" :: if f ∈ ["id", "url", "title", "archiveStatus"] then [receiverOf, linkedTo] else [] }
  | "share" => {
      fields := ["id", "bookmark", "sender", "receiver", "message", "readAt"], unique := ["bookmark", "receiver"], points := [("bookmark", "bookmark")]
      add := [.both (.field "sender") (.both friendOf (.caller "member"))], attach := []
      read := fun _ => [.field "sender", readerOf] }
  | _ => { fields := [], unique := [], points := [], add := [], attach := [], read := fun _ => [] }

/-- ```
const saved = read bookmark where { id } pick { owner, title, url }
if (saved == Nothing) return NotFound
if (saved.owner != me) return NotFound

if (!every (person of friends, read friend where { owner: me, other: person } pick { id } != Nothing))
  return Refused "You can share only with your friends."

for (receiver of friends)
  saveOnce new share { bookmark: id, sender: me, receiver, message }
notify friends { bookmark: id, title: saved.title, url: saved.url, message }
return Done
``` -/
def sendShare : Proc :=
  .read "saved" "bookmark" [("id", .param "id")] ["owner", "title", "url"] <|
  .ifNothing "saved" (.ret .notFound) <|
  .ifHolds (.not (.equal (.field "saved" "owner") .me)) (.ret .notFound) <|
  .ifHolds (.not (.everyFound "person" "friends" "friend" [("owner", .me), ("other", .param "person")] ["id"]))
    (.ret (.refused "You can share only with your friends.")) <|
  .together [
    .addEach "receiver" "friends" "share" [("bookmark", .param "id"), ("sender", .me), ("receiver", .param "receiver"), ("message", .param "message")],
    .notify "friends" [("bookmark", .param "id"), ("title", .field "saved" "title"), ("url", .field "saved" "url"), ("message", .param "message")]] .done

-- mia owns the article. ana and ben are her friends, and dan has nothing to do with her. ben has the article already.
def mia := 1
def ana := 2
def ben := 3
def dan := 5
def article := 20

def row (values : List (Field × Val)) : Row := fun f => (values.lookup f).getD .nothing
def friends (id a b : Nat) : Row := row [("id", .ref id), ("owner", .ref a), ("other", .ref b)]

def world : World where
  notes := []
  rows
    | "friend" => [friends 1 mia ana, friends 2 ana mia, friends 3 mia ben, friends 4 ben mia]
    | "bookmark" => [row [("id", .ref article), ("owner", .ref mia), ("url", .text "https://a.example"), ("title", .text "Old")]]
    | "share" => [row [("id", .ref 30), ("bookmark", .ref article), ("sender", .ref mia), ("receiver", .ref ben), ("message", .text "Before")]]
    | "shareLink" => [row [("id", .ref 40), ("bookmark", .ref article), ("token", .text "k3")]]
    | _ => []

/-- The answer, who has the article afterwards with which message, and who gets a message. -/
def asks (person : Option Nat) (receivers : List Nat) (id : Nat := article) (member : Bool := true) : Option (Reply × List (Val × Val) × List Val) :=
  (sendShare.serve tables (fun n => .ref (100 + n)) world { id := person, is := fun name => name == "member" && member }
    (fun | "id" => .ref id | "message" => .text "Look" | _ => .nothing) (fun | "friends" => receivers.map .ref | _ => [])).map
    fun (reply, after) => (reply, (after.rows "share").map (fun s => (s "receiver", s "message")), after.notes.map (·.to))

def unchanged (reply : Reply) : Option (Reply × List (Val × Val) × List Val) := some (reply, [(.ref ben, .text "Before")], [])

#guard asks (some mia) [ana] = some (.done, [(.ref ben, .text "Before"), (.ref ana, .text "Look")], [.ref ana])
-- ben has it already: his share stays as it was, and he hears of it again
#guard asks (some mia) [ben, ana] = some (.done, [(.ref ben, .text "Before"), (.ref ana, .text "Look")], [.ref ben, .ref ana])
-- one who is no friend stops all of it, wherever they stand in the list
#guard asks (some mia) [ana, dan] = unchanged (.refused "You can share only with your friends.")
#guard asks (some mia) [dan, ana] = unchanged (.refused "You can share only with your friends.")
#guard asks (some mia) [mia] = unchanged (.refused "You can share only with your friends.")
-- without a full account
#guard asks (some mia) [ana] (member := false) = unchanged (.refused "You may not do this.")
-- ben may read the bookmark, but not who owns it, so for him it isn't found either
#guard asks (some ben) [mia] = unchanged .notFound
#guard asks (some dan) [mia] = unchanged .notFound
#guard asks none [ana] = unchanged .notFound
#guard asks (some mia) [ana] (id := 21) = unchanged .notFound

/-- What somebody sees of the article, with the secrets they bring. -/
def sees (person : Option Nat) (brings : List Val) (fields : List Field) : Bool :=
  (world.look tables { id := person, is := fun _ => false, brings } "bookmark" [("id", .ref article)] fields).isSome

-- whoever has the link reads the article, without an account too
#guard sees none [.text "k3"] ["title", "url"]
#guard sees (some dan) [.text "k3"] ["title", "url"]
-- but not who owns it, and nobody gets in with another secret, without one, or by being signed in
#guard !sees none [.text "k3"] ["title", "owner"]
#guard !sees none [.text "k4"] ["title"]
#guard !sees none [] ["title"]
#guard !sees (some dan) [] ["title"]

end Roleplay.Several.Sharing
