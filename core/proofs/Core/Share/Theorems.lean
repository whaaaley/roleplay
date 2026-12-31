import Core.Share.Found
import Core.Theorems
import Roleplay.Sharing

/-! What is proven about the second trial. These statements are the ones to read. -/

namespace Core.Share
open Wasm Wasm.SmallStep Roleplay.Several Roleplay.Several.Sharing
open Roleplay (Name Field Val Row Caller Reply Answer.eval)

/-- What the hook for reading brings, as numbers. The friends stand in the memory. -/
structure Facts where
  member : UInt32
  there : UInt32
  owner : UInt64
  title : UInt32
  url : UInt32

/-- The promise of the hook for reading, and no more than the proof needs. `text` says which text a number stands for, and `m` is the memory with the list of friends.
Of the owner it only says whether it is the one who asks. Whether somebody is a friend is only said about who asks. -/
structure Facts.True (f : Facts) (w : World) (c : Caller) (me id : UInt64) (friends : List Val) (m : Mem) (text : UInt32 → Val) : Prop where
  bookmark : match w.find "bookmark" [("id", .ref id.toNat)] with
    | none => f.there = 0
    | some row => f.there ≠ 0 ∧ text f.title = row "title" ∧ text f.url = row "url" ∧ (me ≠ 0 → (f.owner = me ↔ row "owner" = .ref me.toNat))
  member : f.member ≠ 0 ↔ c.is "member" = true
  each : ∀ j (h : j < friends.length), friends[j] = .ref (friendIn m j).toNat ∧
    (me ≠ 0 → (isFriend m j ↔ (w.find "friend" [("owner", .ref me.toNat), ("other", friends[j])]).isSome))

/-- What the glue does with a decision: give the answer, or have the hook for writing add the shares that stand in the memory, with one message for each. -/
def carryOut (w : World) (fresh : Nat → Val) (text : UInt32 → Val) (total : Nat) : (UInt32 × UInt32 × UInt32) × Mem → Reply × World
  | ((code, title, url), m) =>
    if code = 0 then (.notFound, w)
    else if code = 1 then (.refused "You can share only with your friends.", w)
    else if code = 2 then (.refused "You may not do this.", w)
    else
      let shares := (List.range total).map (shareIn m)
      (.done, w.apply tables fresh {
        adds := shares.map fun (bookmark, sender, receiver, message) =>
          ("share", [("bookmark", .ref bookmark.toNat), ("sender", .ref sender.toNat), ("receiver", .ref receiver.toNat), ("message", text message)])
        notes := shares.map fun (bookmark, _, receiver, message) =>
          ⟨.ref receiver.toNat, [("bookmark", .ref bookmark.toNat), ("title", text title), ("url", text url), ("message", text message)]⟩ })

theorem mapM_some {β γ : Type} {l : List β} {f : β → Option γ} {g : β → γ} (h : ∀ x ∈ l, f x = some (g x)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.mapM_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem find_values {w : World} {table : Name} {values : List (Field × Val)} {row : Row} (h : w.find table values = some row) :
    ∀ f v, (f, v) ∈ values → row f = v := by
  intro f v hv
  have := List.find?_some h
  simp only [List.all_eq_true] at this
  exact beq_iff_eq.mp (this _ hv)

theorem find_mem {w : World} {table : Name} {values : List (Field × Val)} {row : Row} (h : w.find table values = some row) : row ∈ w.rows table :=
  List.mem_of_find?_eq_some h

/-- A bookmark with its owner is read by its owner, and by nobody else. -/
theorem look_bookmark (w : World) (c : Caller) (id : Val) :
    w.look tables c "bookmark" [("id", id)] ["owner", "title", "url"] =
      match w.find "bookmark" [("id", id)] with
      | none => none
      | some row => if c.id.isSome ∧ row "owner" = me c then some row else none := by
  unfold World.look
  cases w.find "bookmark" [("id", id)] with
  | none => rfl
  | some row =>
    by_cases a : c.id.isSome = true <;> by_cases b : row "owner" = me c <;> simp [tables, Roleplay.Several.Table.mayRead, Roleplay.Several.Who.has, a, b]

/-- One's own friendships are read by the person themselves. -/
theorem look_friend (w : World) (c : Caller) (other : Val) (inside : c.id.isSome = true) :
    w.look tables c "friend" [("owner", me c), ("other", other)] ["id"] = w.find "friend" [("owner", me c), ("other", other)] := by
  unfold World.look
  cases found : w.find "friend" [("owner", me c), ("other", other)] with
  | none => rfl
  | some row =>
    have own : row "owner" = me c := find_values found "owner" (me c) (by simp)
    simp [tables, Roleplay.Several.Table.mayRead, Roleplay.Several.Who.has, inside, own]

/-- The table lets the owner of the bookmark add a share for a friend, if they have a full account. -/
theorem may_add {w : World} {c : Caller} {id receiver message : Val} {row : Row} (inside : c.id.isSome = true) (found : w.find "bookmark" [("id", id)] = some row)
    (owns : row "owner" = me c) (friend : (w.find "friend" [("owner", me c), ("other", receiver)]).isSome) :
    mayAdd tables w c "share" (newRow .nothing [("bookmark", id), ("sender", me c), ("receiver", receiver), ("message", message)]) = c.is "member" := by
  obtain ⟨friendship, there⟩ := Option.isSome_iff_exists.mp friend
  have known : ∃ a ∈ rowsWith w "friend" "other" receiver, a "owner" = me c :=
    ⟨friendship, List.mem_filter.mpr ⟨find_mem there, by simp [find_values there "other" receiver (by simp)]⟩, find_values there "owner" _ (by simp)⟩
  simp [mayAdd, tables, Roleplay.Several.Who.has, friendOf, newRow, List.lookup, inside, found, owns]
  exact fun _ => known

theorem not_eval {t : Tables} {w : World} {c : Caller} {env : Roleplay.Several.Env} {a : Roleplay.Several.Cond} : (Roleplay.Several.Cond.not a).eval t w c env = (a.eval t w c env).map (!·) := by
  rw [Roleplay.Several.Cond.eval]; cases a.eval t w c env <;> rfl

theorem equal_eval {t : Tables} {w : World} {c : Caller} {env : Roleplay.Several.Env} {a b : Roleplay.Expr} :
    (Roleplay.Several.Cond.equal a b).eval t w c env = (Roleplay.Several.eval c env a).bind fun x => (Roleplay.Several.eval c env b).map (x == ·) := by
  rw [Roleplay.Several.Cond.eval]; cases Roleplay.Several.eval c env a <;> cases Roleplay.Several.eval c env b <;> rfl

/-- The program in WebAssembly does what `sendShare` says, for everything stored, everyone who asks, every bookmark, every message and every list of 1 to 50 friends: it ends, never traps, gives the same answer, and leaves the same shares and messages behind. What the memory held before doesn't matter, apart from the list. `w` is what is stored at the moment of the write, so the hook for writing has to write only if what was read is still true then. This is about one call of `found` and one write that goes through. -/
theorem share_does_what_the_program_says {α : Type} {module_ : Module} (hm : Decoder.Wat.decode source = .ok module_)
    {instance_ : ModuleInstance α} (h : instance_.module = module_) (store : Store α) (room : 1 ≤ store.mem.pages)
    (w : World) (c : Caller) (fresh : Nat → Val) (input : Name → Val) (lists : Name → List Val) (text : UInt32 → Val)
    (me_ id : UInt64) (message count : UInt32) (f : Facts)
    (who : c.id = person me_) (which : input "id" = .ref id.toNat) (what : input "message" = text message)
    (long : count.toNat = (lists "friends").length) (some_ : 1 ≤ (lists "friends").length) (few : (lists "friends").length ≤ 50)
    (promise : f.True w c me_ id (lists "friends") store.mem text) :
    ∃ d m, Leaves instance_ 0 store
        [.i32 count, .i32 f.url, .i32 f.title, .i64 f.owner, .i32 f.there, .i32 message, .i64 id, .i32 f.member, .i64 me_] (results d) m ∧
      sendShare.serve tables fresh w c input lists = some (carryOut w fresh text count.toNat (d, m)) := by
  obtain rfl : module_ = program := Except.ok.inj (hm.symm.trans program_is_source)
  refine ⟨_, _, found_leaves h store _ _ _ _ _ _ _ _ _ room (by omega), ?_⟩
  obtain ⟨bookmark, member, each⟩ := promise
  -- Whoever isn't the owner of a bookmark that is there gets NotFound.
  have stranger (none_ : w.look tables c "bookmark" [("id", .ref id.toNat)] ["owner", "title", "url"] = none)
      (code : me_ = 0 ∨ f.there = 0 ∨ f.owner ≠ me_) :
      sendShare.serve tables fresh w c input lists =
        some (carryOut w fresh text count.toNat (decision store.mem me_ f.member id message f.there f.owner f.title f.url count.toNat)) := by
    simp [decision, code, carryOut, Roleplay.Several.Proc.serve, sendShare, Roleplay.Several.Proc.run, evalAll, Roleplay.Several.eval, which, none_, Roleplay.Several.Env.set, Answer.eval]
  rw [look_bookmark] at stranger
  cases found : w.find "bookmark" [("id", .ref id.toNat)] with
  | none => simp only [found] at bookmark stranger; exact stranger trivial (.inr (.inl bookmark))
  | some row =>
    simp only [found] at bookmark stranger
    obtain ⟨there, title, url, owner⟩ := bookmark
    by_cases visitor : me_ = 0
    · exact stranger (by simp [who, person, visitor]) (.inl visitor)
    have inside : c.id.isSome = true := by simp [who, person, visitor]
    have myself : me c = .ref me_.toNat := by simp [me, who, person, visitor]
    by_cases owns : row "owner" = .ref me_.toNat
    case neg => exact stranger (by simp [myself, owns]) (.inr (.inr fun same => owns ((owner visitor).mp same)))
    have saved : w.look tables c "bookmark" [("id", .ref id.toNat)] ["owner", "title", "url"] = some row := by
      rw [look_bookmark, found]; simp [inside, myself, owns]
    have start : ¬ (me_ = 0 ∨ f.there = 0 ∨ f.owner ≠ me_) := by simp [visitor, there, (owner visitor).mpr owns]
    -- What `every` finds is what stands in the memory.
    have each' : ∀ j (h : j < (lists "friends").length), isFriend store.mem j ↔ (w.find "friend" [("owner", me c), ("other", (lists "friends")[j])]).isSome := by
      intro j h; rw [myself]; exact (each j h).2 visitor
    have every_ : (∀ v ∈ lists "friends", (w.find "friend" [("owner", me c), ("other", v)]).isSome) ↔ ¬ ∃ j < count.toNat, ¬ isFriend store.mem j := by
      rw [List.forall_mem_iff_forall_getElem]
      exact ⟨fun all ⟨j, l, no_⟩ => no_ ((each' j (long ▸ l)).mpr (all j _)), fun none_ j h => (each' j h).mp (by_contra fun no_ => none_ ⟨j, long ▸ h, no_⟩)⟩
    have looked : ∀ env : Roleplay.Several.Env, env.lists = lists →
        (Roleplay.Several.Cond.everyFound "person" "friends" "friend" [("owner", .me), ("other", .param "person")] ["id"]).eval tables w c env =
          some (((lists "friends").map fun v => (w.find "friend" [("owner", me c), ("other", v)]).isSome).all _root_.id) := by
      intro env same
      simp only [Roleplay.Several.Cond.eval, same]
      rw [mapM_some (g := fun v => (w.find "friend" [("owner", me c), ("other", v)]).isSome)]
      · rfl
      · intro v _; simp [evalAll, Roleplay.Several.eval, Roleplay.Several.Env.item, look_friend w c v inside]
    by_cases b : ∃ j < count.toNat, ¬ isFriend store.mem j
    · have : ((lists "friends").map fun v => (w.find "friend" [("owner", me c), ("other", v)]).isSome).all _root_.id = false := by
        rw [Bool.eq_false_iff]; intro all; exact every_.mp (by simpa using all) b
      have refused : sendShare.serve tables fresh w c input lists = some (.refused "You can share only with your friends.", w) := by
        simp only [Roleplay.Several.Proc.serve, sendShare, Roleplay.Several.Proc.run, evalAll, Roleplay.Several.eval, which, Option.bind_eq_bind, Option.bind_some, Option.pure_def, saved,
          Option.map_some, Roleplay.Several.Env.set, ite_true, not_eval, equal_eval, owns, myself, List.mem_cons, true_or, BEq.rfl, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [looked _ rfl, this]
        simp [Answer.eval]
      rw [refused]; simp [decision, start, b, carryOut]
    have all_ : ((lists "friends").map fun v => (w.find "friend" [("owner", me c), ("other", v)]).isSome).all _root_.id = true := by simpa using every_.mpr b
    -- What the `together` holds.
    have ran : sendShare.run tables w c { input, lists, rows := fun _ => none } = some (.done, some
        { adds := (lists "friends").map fun v => ("share", [("bookmark", .ref id.toNat), ("sender", me c), ("receiver", v), ("message", text message)])
          notes := (lists "friends").map fun v => ⟨v, [("bookmark", .ref id.toNat), ("title", row "title"), ("url", row "url"), ("message", text message)]⟩ }) := by
      simp only [sendShare, Roleplay.Several.Proc.run, evalAll, Roleplay.Several.eval, which, Option.bind_eq_bind, Option.bind_some, Option.pure_def, saved,
        Option.map_some, Roleplay.Several.Env.set, ite_true, not_eval, equal_eval, owns, myself, List.mem_cons, true_or, BEq.rfl, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [looked _ rfl, all_]
      simp only [planAll, Roleplay.Several.Step.plan, Option.map_some, Bool.not_true]
      rw [mapM_some (g := fun v => ("share", [("bookmark", .ref id.toNat), ("sender", me c), ("receiver", v), ("message", text message)]))]
      · simp [evalAll, Roleplay.Several.eval, which, what, Answer.eval, myself]
      · intro v _; simp [evalAll, Roleplay.Several.eval, Roleplay.Several.Env.item, which, what]
    have may : ∀ v ∈ lists "friends", mayAdd tables w c "share" (newRow .nothing [("bookmark", .ref id.toNat), ("sender", me c), ("receiver", v), ("message", text message)]) = c.is "member" :=
      fun v hv => may_add inside found (by rw [owns, myself]) (every_.mpr b v hv)
    have allowed : ∀ notes, Roleplay.Several.Plan.allowed tables w c
        { adds := (lists "friends").map fun v => ("share", [("bookmark", .ref id.toNat), ("sender", me c), ("receiver", v), ("message", text message)]), notes } = c.is "member" := by
      intro notes
      simp only [Roleplay.Several.Plan.allowed, List.all_map]
      cases full : c.is "member" with
      | true => rw [List.all_eq_true]; intro v hv; exact (may v hv).trans full
      | false =>
        rw [Bool.eq_false_iff, Ne, List.all_eq_true]
        intro all
        have first := List.getElem_mem (l := lists "friends") (n := 0) some_
        exact absurd ((may _ first).symm.trans (all _ first)) (by simp [full])
    unfold Roleplay.Several.Proc.serve
    rw [ran]
    simp only [allowed]
    by_cases full : f.member = 0
    · have : c.is "member" = false := by rw [Bool.eq_false_iff]; exact fun yes_ => member.mpr yes_ full
      simp [decision, start, b, full, this, carryOut]
    have : c.is "member" = true := member.mp full
    -- What stands in the memory is what the program would add.
    have written : (List.range count.toNat).map (shareIn (writeAll me_ id message store.mem 0 count.toNat)) =
        (List.range count.toNat).map fun j => (id, me_, friendIn store.mem j, message) :=
      List.map_congr_left fun j hj => writeAll_share _ _ _ (by omega) (Nat.zero_le j) (by simpa using hj)
    have same : lists "friends" = (List.range count.toNat).map fun j => Val.ref (friendIn store.mem j).toNat :=
      List.ext_getElem (by simp [long]) fun j h _ => by simp [(each j h).1]
    simp only [decision, start, b, full, this, ite_true, ite_false, carryOut, written, List.map_map]
    rw [same]
    simp [Function.comp_def, myself, title, url]

/-- The promise can be kept: for Mia, who shares the article with Ana, in the world from Sharing.lean. So the theorem isn't about nothing. -/
example : Facts.True { member := 1, there := 1, owner := 1, title := 1, url := 2 } world { id := some mia, is := fun name => name == "member" } 1 20 [.ref ana]
    (((⟨1, fun _ => 0⟩ : Mem).write64 0 2).write32 8 1) (fun n => if n = 1 then .text "Old" else .text "https://a.example") where
  bookmark := by simp [World.find, world, row, article, mia, List.lookup]
  member := by simp
  each := by
    intro j h
    obtain rfl : j = 0 := by simpa using h
    have one : friendIn (((⟨1, fun _ => 0⟩ : Mem).write64 0 2).write32 8 1) 0 = 2 := by decide
    have two : isFriend (((⟨1, fun _ => 0⟩ : Mem).write64 0 2).write32 8 1) 0 := by decide
    simp [one, two, World.find, world, friends, row, mia, ana, List.lookup]

/-- After the write, as in the first trial: answer when it is stored, start again when something had changed, fail when that was the third time, and say that it isn't known otherwise. That the loop in `shareDrive.ts` counts right is tested, not proven. -/
theorem share_starts_again_or_ends {α : Type} {m : Module} (hm : Decoder.Wat.decode source = .ok m)
    {instance_ : ModuleInstance α} (h : instance_.module = m) (store : Store α) (outcome tries : UInt32) :
    Runs instance_ 1 store [.i32 tries, .i32 outcome]
      [.i32 (if outcome = 0 then 0 else if outcome = 1 ∧ tries < 3 then 1 else if outcome = 1 then 2 else 3)] := by
  obtain rfl : m = program := Except.ok.inj (hm.symm.trans program_is_source)
  exact runs_of_reaches (by simp [initConfig, h, program, savedFunction, Function.toLocals, Function.numParams]) (saved_ends instance_ store ..)

end Core.Share
