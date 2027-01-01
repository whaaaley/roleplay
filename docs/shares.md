# The hard case: sharing bookmarks

An app that saves web pages lets people share them: with friends, and with anyone by a link. These are its 13 procedures.

## The tables

```lang
enum ArchiveStatus { pending, ready, partial, failed }

caller session { signedIn, noToken }
caller member { signedIn, fullAccount }
caller sessionMember { session, member }

function firstWord(name: User.name) gives text(0 to 200)
function pageKey(url: Bookmark.url) gives text(1 to 2048)
function linkAddress(token: ShareLink.token) gives text(1 to 2048)

role self(u: User.id) from User where { id: u } take id
role friendOf(u: User.id) from Friend where { other: u } take owner
role sharer(u: User.id) from Share where { receiver: u } take sender
role linkedTo(u: User.id) from ShareLink where { owner: u } take holder

role receiver(b: Bookmark.id) from Share where { bookmark: b } && Friend where { owner: receiver, other: sender } != Nothing take receiver
role linked(b: Bookmark.id) from ShareLink where { bookmark: b } take holder
role reader(s: Share.id) from Share where { id: s } && Friend where { owner: receiver, other: sender } != Nothing take receiver

table User
  name: private text(1 to 200)
  firstName: firstWord(name)

  can
    read(name): self(id), friendOf(id), sharer(id)
    read(firstName): self(id), linkedTo(id)

table Friend
  owner: User
  other: User
  unique(owner, other)

  can
    read: owner, other
    remove: owner, other

table Bookmark
  owner: User
  url: text(1 to 2048)
  key: text(1 to 2048)
  title: text(1 to 512)
  archiveStatus: ArchiveStatus
  unique(owner, key)

  can
    read: owner
    read(url, title, archiveStatus): receiver(id), linked(id)
    attach: owner
    add: owner
    edit(title): owner
    remove: owner
```

### What hangs on a bookmark

```lang
table Capture
  bookmark: partOf Bookmark
  files: file[0 to 200]
  words: text(0 to 1000000)
  author: text(0 to 200)
  site: text(0 to 200)
  readable: boolean
  bytes: number(0 to 1000000000)
  unique(bookmark)

  can
    read: bookmark.owner, receiver(bookmark)
    read(files, words, author, site): linked(bookmark)
    add: bookmark.owner
    remove: bookmark.owner

table Share
  bookmark: partOf Bookmark
  sender: User
  receiver: User
  message: text(0 to 2000)
  readAt: optional time
  unique(bookmark, receiver)

  can
    read: sender, reader(id)
    add: sender && friendOf(receiver) && member
    edit(readAt): reader(id)
    remove: sender, reader(id)

table ShareLink
  bookmark: partOf Bookmark
  owner: User
  token: secret
  url: linkAddress(token)
  unique(bookmark)

  can
    read(bookmark): owner
    read(url): owner && session
    read(bookmark, owner): holder
    add: owner && sessionMember
    remove: owner && session
```

### What keeps strangers out

Four things keep strangers out, for every procedure over these tables:

- **`attach: owner`** on the bookmark. Only its owner can make a share or a link that points to it.

- **`sender && friendOf(receiver) && member`** on the share. The sender is the caller, the receiver is a friend, and the caller has a full account.

- **Nobody can add a friend.** That happens elsewhere, when a request is accepted, always in both directions and never with oneself. It isn't one of the 13 procedures, so here the right is missing. A friendship can't be made up.

- **A link gives only what is public:** the page, its archive and the first name.

## Sending and taking back

```lang
procedure sendShare(id: Bookmark.id, friends: User.id[1 to 50], message: Share.message)
  fails: "Failed to share the bookmark."
  only: adds Share where { bookmark: id, receiver: in friends } limit 50

  const saved = read Bookmark where { id } pick { owner, title, url }
  if (saved == Nothing) return NotFound
  if (saved.owner != me) return NotFound

  if (!every (person of friends, read Friend where { owner: me, other: person } pick { id } != Nothing))
    return Refused "You can share only with your friends."

  together
    for (receiver of friends)
      saveOnce new Share { bookmark: id, sender: me, receiver, message }
    notify friends about { bookmark: id, title: saved.title, url: saved.url, message }
  return Done

procedure unshare(id: Share.id)
  fails: "Failed to stop sharing."
  only: removes Share where { id }

  const sent = read Share where { id } pick { sender }
  if (sent == Nothing) return NotFound
  if (sent.sender != me) return NotFound

  remove sent
  return Done

procedure dismissShare(id: Share.id)
  fails: "Failed to remove the shared bookmark."
  only: removes Share where { id }

  const received = read Share where { id } pick { receiver }
  if (received == Nothing) return NotFound
  if (received.receiver != me) return NotFound

  remove received
  return Done
```

## Reading

A field that points to another row can be opened in the `return`, with the fields wanted.

```lang
procedure listShares()
  fails: "Failed to list what was shared with you."

  return list Share where { receiver: me } newest limit 100 pick { id, bookmark { title, url, archiveStatus }, sender { name }, message, readAt, madeAt }

procedure countUnread()
  fails: "Failed to count what was shared with you."

  return { count: count Share where { receiver: me, readAt: Nothing } }

procedure listReceivers(id: Bookmark.id)
  fails: "Failed to list who this is shared with."

  const saved = read Bookmark where { id } pick { owner }
  if (saved == Nothing) return NotFound
  if (saved.owner != me) return NotFound

  return list Share where { bookmark: id, sender: me } newest limit 100 pick { id, receiver { name }, madeAt }

procedure markShareRead(id: Share.id)
  fails: "Failed to mark the share as seen."
  only: edits Share where { id }

  const received = read Share where { id } pick { receiver, readAt }
  if (received == Nothing) return NotFound
  if (received.receiver != me) return NotFound
  if (received.readAt != Nothing) return Done

  save received with { readAt: now }
  return Done
```

### The shared archive

```lang
procedure readSharedArchive(id: Share.id)
  fails: "Failed to open the shared archive."

  const received = read Share where { id } pick { receiver, bookmark, message }
  if (received == Nothing) return NotFound
  if (received.receiver != me) return NotFound

  const page = read Bookmark where { id: received.bookmark } pick { title, url }
  if (page == Nothing) return NotFound

  const archive = read Capture where { bookmark: received.bookmark } pick { words, author, site, files }
  if (archive == Nothing) return Refused "This page has no archive yet."

  return {
    message: received.message, title: page.title, url: page.url,
    words: archive.words, author: archive.author, site: archive.site, files: address archive.files
  }
```

## Keeping a copy

`keepShare` writes a bookmark and its archive in one go. So it stands in the file with the bookmarks, together with the tables `Bookmark` and `Capture`, the query `myUsage`, the functions `pageKey` and `statusOf`, and its tests. That file begins with `from shares take { Share, receiver, linked }`. It only reads `Share`, and the two roles stand under `can` in its tables.

```lang
query myUsage()
  gives bookmarks: number(0 to 1000000)
  gives bytes: number(0 to 1000000000000)
  gives mostBookmarks: number(0 to 1000000)
  gives mostBytes: number(0 to 1000000000000)
  reads: Bookmark, Capture, User
```

### What `keepShare` stores

```lang
procedure keepShare(id: Share.id)
  fails: "Failed to save the shared bookmark to your library."
  only:
    adds Bookmark
    adds Capture

  const received = read Share where { id } pick { receiver, bookmark }
  if (received == Nothing) return NotFound
  if (received.receiver != me) return NotFound

  const page = read Bookmark where { id: received.bookmark } pick { title, url }
  if (page == Nothing) return NotFound

  const key = pageKey(page.url)
  if (read Bookmark where { owner: me, key } pick { id } != Nothing)
    return Refused "This page is already in your library."

  const usage = myUsage()
  if (usage.bookmarks >= usage.mostBookmarks) return Refused "Your library is full."

  const archive = read Capture where { bookmark: received.bookmark } pick { words, author, site, readable, bytes, files }
  if (archive == Nothing)
    const bare = new Bookmark { owner: me, url: page.url, key, title: page.title, archiveStatus: ArchiveStatus.failed }
    save bare
    return { bookmark: bare.id }

  if (usage.bytes + archive.bytes > usage.mostBytes) return Refused "Your storage is full."

  const kept = new Bookmark { owner: me, url: page.url, key, title: page.title, archiveStatus: statusOf(archive.readable) }
  const files = copyFiles archive.files

  together
    save kept
    save new Capture {
      bookmark: kept.id, files, words: archive.words, author: archive.author,
      site: archive.site, readable: archive.readable, bytes: archive.bytes
    }
  return { bookmark: kept.id }
```

### The function it uses

```lang
function statusOf(readable: Capture.readable)
  if (readable) return ArchiveStatus.ready
  return ArchiveStatus.partial
```

## Public links

```lang
procedure readLink(id: Bookmark.id)
  fails: "Failed to read the bookmark's link."

  const saved = read Bookmark where { id } pick { owner }
  if (saved == Nothing) return NotFound
  if (saved.owner != me) return NotFound

  const found = read ShareLink where { bookmark: id } pick { url }
  if (found == Nothing) return { url: Nothing }

  return found pick { url }

procedure createLink(id: Bookmark.id)
  fails: "Failed to make a link."
  only: adds ShareLink

  const saved = read Bookmark where { id } pick { owner }
  if (saved == Nothing) return NotFound
  if (saved.owner != me) return NotFound

  const found = read ShareLink where { bookmark: id } pick { url }
  if (found != Nothing) return found pick { url }

  const made = new ShareLink { bookmark: id, owner: me, token: newSecret }
  save made
  return made pick { url }
```

### Turning it off, and opening it

```lang
procedure deleteLink(id: Bookmark.id)
  fails: "Failed to turn the link off."
  only: removes ShareLink where { bookmark: id }

  const saved = read Bookmark where { id } pick { owner }
  if (saved == Nothing) return NotFound
  if (saved.owner != me) return NotFound

  const found = read ShareLink where { bookmark: id } pick { id }
  if (found == Nothing) return Done

  remove found
  return Done

procedure readLinkedArchive(token: ShareLink.token)
  fails: "Failed to open the link."

  const found = read ShareLink where { token } pick { bookmark, owner }
  if (found == Nothing) return NotFound

  const page = read Bookmark where { id: found.bookmark } pick { title, url, archiveStatus }
  const sharer = read User where { id: found.owner } pick { firstName }
  if (page == Nothing) return NotFound
  if (sharer == Nothing) return NotFound

  const bare = { title: page.title, url: page.url, archiveStatus: page.archiveStatus, sharedBy: sharer.firstName, words: "", author: "", site: "", files: [] }

  const archive = read Capture where { bookmark: found.bookmark } pick { words, author, site, files }
  if (archive == Nothing) return bare

  return {
    title: page.title, url: page.url, archiveStatus: page.archiveStatus, sharedBy: sharer.firstName,
    words: archive.words, author: archive.author, site: archive.site, files: address archive.files
  }
```

The caller can't get the full name, whatever the procedure says: with a link, only `firstName` can be read. And no procedure can give out the token by itself. Its owner reads the finished `url`, which opens the page for whoever has it.

If two requests make a link at once, one of them finds that there is a link now, starts again and gives back that one.

## What it showed

- **Permissions are most of it.** The roles and `can` blocks say in one place what is otherwise spread over many `where` clauses. No procedure needed a rule of its own.
- **Rows that point to rows are where it goes wrong.** In the second draft a receiver could have passed on someone else's bookmark, though each procedure looked right. `attach` closes that for all of them.
- **The storage limit** rests on `myUsage`, which may be old. Two copies at once can both fit and together be too much.
