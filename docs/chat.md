# A chat room, as a draft

The second app for roleplay, after the [to-do app](todo.md). It is on paper only. People register, make friends, make chats, join those of others and write to each other.

## Who may do what

| Who | What they can do |
| --- | --- |
| Everyone with a full account | see everyone's name and handle, ask somebody to be a friend and say yes, make a chat, find open chats and join them |
| Who was invited | see the name of the chat and who invited them, and join it, also when it is closed. Without a full account they see only the name of the chat, and can't join |
| Who is in a chat | see who else is in it, read all its messages, also older ones, write, invite their own friends, and take these invitations back |
| Who wrote a message | delete it, as long as they are in the chat |
| Who owns the chat, with a full account | rename, open, close and delete it, and see and take away every invitation. While they are in it, also take people and messages out |

An account that isn't full, such as an anonymous one, can only see that it was asked or invited, and drop that. That holds for each request anew: an account that stops being full keeps its place in a chat, but can't use it until it is full again.

### Leaving

**Whoever leaves a chat sees nothing of it any more:** no messages, not even their own, no people, and not whom they had invited. Their messages stay for the others. If the chat is open, they see its name like everyone else.

**The owner can't leave.** They can delete the chat. So each chat keeps somebody who can take people and messages out, as long as their account is full. Reading takes being in the chat, for the owner too. `createChat` puts them in and `removePerson` never takes them out. A table can't say that, so it is up to these two. If the row were missing all the same, the owner would read no messages and see no people, and could take none out until they join again.

### Invitations

**An invitation belongs to the chat.** It stands until it is used, or until it is taken away: by who was invited, by the owner, or by who sent it, as long as they are in the chat. Owner and sender need a full account for that.

It also stands when its sender has left, when the friendship is over, and when the chat gets closed. There is one for each person and chat: if somebody else has invited them already, a second invitation changes nothing.

Joining uses it up, and nobody in the chat can be invited. So whoever is taken out of a closed chat can't come back by themselves. Somebody in the chat would have to invite them again.

Three things are chosen here: a chat is open or closed, as its owner says, anyone in it can invite, not only the owner, and [how often](backend.md#how-often) somebody can write, invite, ask to be a friend and make a chat. All of them can still change.

## The people

Registering, signing in and passwords are the job of the login library, as in every app. It makes the row in `User` and asks for the name and the handle.

```lang
// users

caller signedIn { knownUser, sameSite, tokenLimit, currentTerms }
caller member { signedIn, fullAccount }

table User
  name: text(1 to 60)
  handle: text(3 to 30)
  unique(handle)

  can
    read: member
```

## Friends

A friendship is two rows, one for each side. The table lets somebody add one only when they were asked. That both come and go together, and that a request is used up by the yes, isn't something a table can say, since `always` is about one row. The procedures in this file see to it, and nothing outside this file can write here.

Two requests can't cross. Whoever asks somebody who has asked them already is told to say yes instead.

```lang
// friends

from users take { member }

role friendOf(u: User.id) from Friend where { other: u } take owner
role askedBy(u: User.id) from FriendRequest where { sender: u } take receiver

table FriendRequest
  sender: User
  receiver: User
  unique(sender, receiver)

  always
    sender != receiver

  can
    read: sender, receiver
    add: sender && member
    remove: sender, receiver

table Friend
  owner: User
  other: User
  unique(owner, other)

  always
    owner != other

  can
    read: owner && member, other && member
    add: owner && askedBy(other) && member, other && askedBy(owner) && member
    remove: owner && member, other && member
```

### Asking and saying yes

```lang
procedure askFriend(handle: User.handle)
  fails: "Failed to send the request."
  atMost: 20 each hour
  only: adds FriendRequest where { sender: me }

  const person = read User where { handle } pick { id }
  if (person == Nothing) return NotFound
  if (person.id == me) return Refused "You can't be your own friend."

  if (read Friend where { owner: me, other: person.id } pick { id } != Nothing)
    return Refused "You are friends already."
  if (read FriendRequest where { sender: person.id, receiver: me } pick { id } != Nothing)
    return Refused "They have asked you already. Say yes to that."

  saveOnce new FriendRequest { sender: me, receiver: person.id }
  return Done

procedure listRequests()
  fails: "Failed to list who asked you."

  return list FriendRequest where { receiver: me } newest limit 100 pick { id, sender { name, handle } }

procedure acceptFriend(id: FriendRequest.id)
  fails: "Failed to accept the request."
  only:
    adds Friend limit 2
    removes FriendRequest where { id }

  const request = read FriendRequest where { id } pick { sender, receiver }
  if (request == Nothing) return NotFound
  if (request.receiver != me) return NotFound

  together
    saveOnce new Friend { owner: me, other: request.sender }
    saveOnce new Friend { owner: request.sender, other: me }
    remove request
  return Done

procedure dropRequest(id: FriendRequest.id)
  fails: "Failed to take the request away."
  only: removes FriendRequest where { id }

  const request = read FriendRequest where { id } pick { id }
  if (request == Nothing) return NotFound

  remove request
  return Done
```

### The list of friends

```lang
procedure listFriends()
  fails: "Failed to list your friends."

  return list Friend where { owner: me } newest limit 100 pick { other { id, name, handle } }

procedure removeFriend(person: User.id)
  fails: "Failed to end the friendship."
  only:
    removes Friend where { owner: me, other: person }
    removes Friend where { owner: person, other: me }

  const mine = read Friend where { owner: me, other: person } pick { id }
  const theirs = read Friend where { owner: person, other: me } pick { id }
  if (mine == Nothing) return NotFound
  if (theirs == Nothing) return NotFound

  together
    remove mine
    remove theirs
  return Done
```

### The tests of friends

```lang
test "Only who was asked can make a friendship of it, and the request is used up"
  given asker: User, request: FriendRequest

  const friends = list Friend
  const requests = list FriendRequest
  const answer = asker asks acceptFriend(request.id)

  if (asker.id == request.receiver)
    expect answer == Done
    expect read Friend where { owner: request.sender, other: request.receiver } != Nothing
    expect read Friend where { owner: request.receiver, other: request.sender } != Nothing
    expect read FriendRequest where { id: request.id } == Nothing
  if (asker.id != request.receiver)
    expect answer == NotFound
    expect list Friend == friends
    expect list FriendRequest == requests

test "Two requests never cross"
  given person: User, asker: User

  const theirs = read FriendRequest where { sender: person.id, receiver: asker.id }
  const before = list FriendRequest
  const answer = asker asks askFriend(person.handle)

  if (theirs != Nothing)
    expect answer == Refused
    expect list FriendRequest == before

test "Two people become friends, and it can end for good"
  const mia = new User { name: "Mia", handle: "mia" }
  save mia
  const ana = new User { name: "Ana", handle: "ana" }
  save ana

  const asked = mia asks askFriend("ana")
  expect asked == Done
  const request = read FriendRequest where { sender: mia.id, receiver: ana.id }
  expect request != Nothing

  const accepted = ana asks acceptFriend(request.id)
  expect accepted == Done
  expect count Friend == 2
  expect read Friend where { owner: mia.id, other: ana.id } != Nothing
  expect read Friend where { owner: ana.id, other: mia.id } != Nothing
  expect count FriendRequest == 0

  const ended = mia asks removeFriend(ana.id)
  expect ended == Done
  expect count Friend == 0
```

## Chats

```lang
// chats

from users take { member }
from friends take { Friend, friendOf }

role inChat(c: Chat.id) from ChatMember where { chat: c } take user
role guest(c: Chat.id) from Invite where { chat: c } take receiver

table Chat
  owner: User
  name: text(1 to 60)
  open: boolean

  can
    read: owner && member, inChat(id) && member, guest(id), open && member
    attach: owner && member, inChat(id) && member, guest(id) && member, open && member
    add: owner && member
    edit(name, open): owner && member
    remove: owner && member

table ChatMember
  chat: partOf Chat
  user: User
  unique(chat, user)

  can
    read: inChat(chat) && member
    add: user && chat.owner && member, user && guest(chat) && member, user && chat.open && member
    remove: user && member, chat.owner && member

table Invite
  chat: partOf Chat
  sender: User
  receiver: User
  unique(chat, receiver)

  can
    read: receiver, chat.owner && member, sender && inChat(chat) && member
    add: sender && inChat(chat) && friendOf(receiver) && member
    remove: receiver, chat.owner && member, sender && inChat(chat) && member

table Message
  chat: partOf Chat
  author: User
  body: text(1 to 4000)

  can
    read: inChat(chat) && member
    add: author && inChat(chat) && member
    remove: chat.owner && member, author && inChat(chat) && member
```

### Making a chat

```lang
procedure createChat(name: Chat.name, open: Chat.open)
  fails: "Failed to make the chat."
  atMost: 10 each day
  only:
    adds Chat
    adds ChatMember where { user: me }

  const made = new Chat { owner: me, name, open }
  together
    save made
    save new ChatMember { chat: made.id, user: me }
  return made pick { id, name, open }

procedure editChat(id: Chat.id, name: Chat.name, open: Chat.open)
  fails: "Failed to change the chat."
  only: edits Chat where { id }

  const found = read Chat where { id } pick { id }
  if (found == Nothing) return NotFound

  save found with { name: name, open: open }
  return Done

procedure deleteChat(id: Chat.id)
  fails: "Failed to delete the chat."
  only: removes Chat where { id }

  const found = read Chat where { id } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done
```

### Finding and joining one

```lang
procedure listMyChats()
  fails: "Failed to list your chats."

  return list ChatMember where { user: me } newest limit 100 pick { chat { id, name, open } }

procedure listOpenChats()
  fails: "Failed to list the open chats."

  return list Chat where { open: true } newest limit 50 pick { id, name }

procedure joinChat(id: Chat.id)
  fails: "Failed to join the chat."
  only:
    adds ChatMember where { chat: id, user: me }
    removes Invite where { chat: id, receiver: me }

  const found = read Chat where { id } pick { id }
  if (found == Nothing) return NotFound
  if (read ChatMember where { chat: id, user: me } pick { id } != Nothing) return Done

  const invitation = read Invite where { chat: id, receiver: me } pick { id }
  if (invitation == Nothing)
    save new ChatMember { chat: id, user: me }
    return Done

  together
    save new ChatMember { chat: id, user: me }
    remove invitation
  return Done
```

### The people in it

```lang
procedure listPeople(chat: Chat.id)
  fails: "Failed to list who is in the chat."

  return list ChatMember where { chat } newest limit 100 pick { user { id, name, handle } }

procedure removePerson(chat: Chat.id, user: User.id)
  fails: "Failed to take this person out of the chat."
  only: removes ChatMember where { chat, user }

  const room = read Chat where { id: chat } pick { owner }
  if (room == Nothing) return NotFound
  if (room.owner == user) return Refused "The owner can't leave. They can delete the chat."

  const found = read ChatMember where { chat, user } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done
```

### Inviting a friend

```lang
procedure inviteFriend(chat: Chat.id, friend: User.id)
  fails: "Failed to invite your friend."
  atMost: 20 each hour
  only: adds Invite where { chat, sender: me, receiver: friend }

  if (read ChatMember where { chat, user: friend } pick { id } != Nothing)
    return Refused "Your friend is in this chat already."

  saveOnce new Invite { chat, sender: me, receiver: friend }
  return Done

procedure listInvites()
  fails: "Failed to list your invitations."

  return list Invite where { receiver: me } newest limit 100 pick { id, chat { id, name }, sender { name } }

procedure listInvited(chat: Chat.id)
  fails: "Failed to list who is invited."

  return list Invite where { chat } newest limit 100 pick { id, receiver { name }, sender { name } }

procedure dropInvite(id: Invite.id)
  fails: "Failed to take the invitation away."
  only: removes Invite where { id }

  const found = read Invite where { id } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done
```

### Messages

```lang
procedure followMessages(chat: Chat.id)
  fails: "Failed to load the messages."

  return stream Message where { chat } limit 50 pick { id, author { id, name }, body, madeAt }

procedure sendMessage(chat: Chat.id, body: Message.body)
  fails: "Failed to send the message."
  atMost: 30 each minute
  only: adds Message where { chat, author: me }

  const made = new Message { chat, author: me, body }
  save made
  return made pick { id, body, madeAt }

procedure deleteMessage(id: Message.id)
  fails: "Failed to delete the message."
  only: removes Message where { id }

  const found = read Message where { id } pick { id }
  if (found == Nothing) return NotFound

  remove found
  return Done
```

### Tests about messages

```lang
test "Nobody outside a chat reads its messages"
  given asker: User, room: Chat

  const answer = asker asks followMessages(room.id)

  if (!(asker.id in inChat(room.id)))
    expect answer == NotFound

test "Only who is in a chat writes in it, and in their own name"
  given asker: User, room: Chat, body: Message.body

  const before = list Message
  const answer = asker asks sendMessage(room.id, body)

  if (asker.id in inChat(room.id))
    expect answer == Worked
    expect every (old of before, old.id != answer.id)
    const made = read Message where { id: answer.id }
    expect made != Nothing
    expect made pick { chat, author, body } == { chat: room.id, author: asker.id, body: body }
  if (!(asker.id in inChat(room.id)))
    expect answer == Refused
    expect list Message == before
```

### Tests about joining

```lang
test "An open chat lets every full account in, and a closed one only its owner and who is invited"
  given asker: User, room: Chat

  const inside = read ChatMember where { chat: room.id, user: asker.id }
  const invitation = read Invite where { chat: room.id, receiver: asker.id }
  const people = list ChatMember
  const invites = list Invite
  const answer = asker asks joinChat(room.id)

  if (inside == Nothing)
    if (room.open == true || asker.id == room.owner)
      expect answer == Done
      expect read ChatMember where { chat: room.id, user: asker.id } != Nothing
      expect read Invite where { chat: room.id, receiver: asker.id } == Nothing

    if (invitation != Nothing)
      expect answer == Done
      expect read ChatMember where { chat: room.id, user: asker.id } != Nothing
      expect read Invite where { chat: room.id, receiver: asker.id } == Nothing
    if (invitation == Nothing)
      if (room.open == false && asker.id != room.owner)
        expect answer == NotFound
        expect list ChatMember == people
        expect list Invite == invites

  if (inside != Nothing)
    expect answer == Done
    expect list ChatMember == people
    expect list Invite == invites
```

### Tests about inviting and the owner

```lang
test "Only who is in a chat invites, and only their friends"
  given asker: User, room: Chat, person: User

  const inside = read ChatMember where { chat: room.id, user: person.id }
  const standing = read Invite where { chat: room.id, receiver: person.id }
  const before = list Invite
  const answer = asker asks inviteFriend(room.id, person.id)

  if (inside == Nothing)
    if (asker.id in inChat(room.id) && asker.id in friendOf(person.id))
      expect answer == Done
      expect read Invite where { chat: room.id, receiver: person.id } != Nothing
      if (standing != Nothing)
        expect list Invite == before

  if (inside != Nothing)
    if (asker.id in inChat(room.id))
      expect answer == Refused
      expect list Invite == before
  if (!(asker.id in inChat(room.id) && asker.id in friendOf(person.id)))
    expect answer != Worked
    expect list Invite == before

test "Nobody takes the owner out, not even the owner"
  given asker: User, room: Chat

  const before = list ChatMember
  const answer = asker asks removePerson(room.id, room.owner)

  expect answer != Worked
  expect list ChatMember == before
  if (asker.id in inChat(room.id))
    expect answer == Refused
```

### A test about accounts that aren't full

```lang
test "An account that isn't full can use neither its place, its invitation nor its own chat"
  const mia = new User { name: "Mia", handle: "mia" }
  save mia
  const ana = new User { name: "Ana", handle: "ana" }
  save ana
  const dan = new User { name: "Dan", handle: "dan" }
  save dan
  given !fullAccount(ana), !fullAccount(dan)

  const room = new Chat { owner: mia.id, name: "Tea", open: true }
  save room
  save new ChatMember { chat: room.id, user: mia.id }
  save new ChatMember { chat: room.id, user: ana.id }

  save new Invite { chat: room.id, sender: mia.id, receiver: dan.id }
  save new Message { chat: room.id, author: ana.id, body: "Hello" }
  const own = new Chat { owner: ana.id, name: "Mine", open: false }
  save own

  const seen = ana asks followMessages(room.id)
  expect seen == NotFound
  const sent = ana asks sendMessage(room.id, "Again")
  expect sent == Refused
  const deleted = ana asks deleteChat(own.id)
  expect deleted == NotFound
  const joined = dan asks joinChat(room.id)
  expect joined == Refused
  expect count Invite where { chat: room.id, receiver: dan.id } == 1

  const invitation = read Invite where { chat: room.id, receiver: dan.id }
  expect invitation != Nothing
  const invites = dan asks listInvites()
  expect invites == { rows: [{ id: invitation.id, chat: { id: room.id, name: "Tea" }, sender: Nothing }], next: Nothing }

  const dropped = dan asks dropInvite(invitation.id)
  expect dropped == Done
  expect count Invite where { chat: room.id, receiver: dan.id } == 0
```

### A test from the invitation to leaving

```lang
test "A guest joins a closed chat, reads it, and sees nothing of it after leaving"
  const mia = new User { name: "Mia", handle: "mia" }
  save mia

  const ana = new User { name: "Ana", handle: "ana" }
  save ana
  const ben = new User { name: "Ben", handle: "ben" }
  save ben
  save new Friend { owner: ana.id, other: ben.id }
  save new Friend { owner: ben.id, other: ana.id }

  const room = new Chat { owner: mia.id, name: "Tea", open: false }
  save room
  save new ChatMember { chat: room.id, user: mia.id }
  save new Invite { chat: room.id, sender: mia.id, receiver: ana.id }
  const hello = new Message { chat: room.id, author: mia.id, body: "Hello" }
  save hello

  const joined = ana asks joinChat(room.id)
  expect joined == Done
  expect read ChatMember where { chat: room.id, user: ana.id } != Nothing
  expect count Invite where { chat: room.id } == 0

  const seen = ana asks followMessages(room.id)
  expect seen == { rows: [{ id: hello.id, author: { id: mia.id, name: "Mia" }, body: "Hello", madeAt: hello.madeAt }], next: Nothing }

  const invited = ana asks inviteFriend(room.id, ben.id)
  expect invited == Done
  expect count Invite where { chat: room.id, sender: ana.id, receiver: ben.id } == 1

  const left = ana asks removePerson(room.id, ana.id)
  expect left == Done
  expect read ChatMember where { chat: room.id, user: ana.id } == Nothing

  const messages = ana asks followMessages(room.id)
  expect messages == NotFound
  const invites = ana asks listInvited(room.id)
  expect invites == { rows: [], next: Nothing }
  const back = ana asks joinChat(room.id)
  expect back == NotFound
```

### Leaving, and older messages

Leaving a chat is `removePerson` with oneself. Older messages come with `after`, which [each list takes](backend.md#what-it-gives-back) without saying so. The tests are those about who gets in and who reads what. The compiler would ask for more: one for each other procedure, and [tests with rows](tests.md#what-is-needed).

## What the language lacks

**1. A right that depends on a yes or no in the row.** `open && member` doesn't compile today, and neither does `chat.open`. Behind a right stands a user, a role or a caller, and `open` is none of them. Without it, "everyone may join an open chat" can only be said in a procedure, and then the table no longer says who gets in. Suggested: a `boolean` field may stand beside them with `&&`, also through one dot. It takes no new word, and is as easy to prove as `owner`.

**2. News for one chat only.** A new message already reaches the others by itself, since [each write tells the open screens](backend.md#screens-hear-of-changes). But it tells every screen that shows any messages, so one message in one chat makes every open chat in the app ask again. Suggested: the note also keeps the value of the fields that the `where` compares. `followMessages` asks for `where { chat }`, so only the screens with this chat are told. A right hangs on other tables too: `inChat(chat)` looks into `ChatMember`. So a write there carries its `chat` as well, and for a row that goes or changes also the value it had before. Then whoever is taken out is told, and their screen empties. Where the compiler can't work out such a value, all are told, as today. It takes no new word either.

### A stream

**3. A stream.** Messages are streamed. People post by a normal request with `sendMessage`, and read with `followMessages`. [Streams](backend.md#streams) says how it works. For this chat it means:

- The last 50 messages come first, and then each new one as it is stored. A deleted one goes away everywhere, also far up, and a new name shows up beside each message.

- Whoever is taken out of the chat gets `NotFound`, their stream ends and the screen empties, also when nobody writes. The same goes for an account that stops being full. A screen that is offline does it when it comes back.

- After a lost connection the last 50 come as they are now, and if more came meanwhile, the screen asks for more by itself until nothing is missing in between, up to 500. A message written and deleted meanwhile is never sent.

- Scrolling back makes the stream longer, up to 500 messages, and all of them stay up to date. Still older ones come as pages from the same procedure, asked with `after`.

- `use sse for stream` is the first way it travels, and `use webSocket for stream` the second.

### Everyone but one

**4. Everyone but one.** An owner can take somebody out of an open chat, and that person can come right back. A ban needs a right that says no: `!banned(chat)`. Today rights only add up, so one can read each line by itself, and a no would end that. Suggested: leave it out of the first version. An owner can close the chat first, and then nobody comes back without a new invitation.

Not in the draft: who is online, who is typing, read marks, pictures and changing a message. The first two are gone after a moment, and the language has no word for that yet.
