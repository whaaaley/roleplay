// The two hooks of the second trial, for `sendShare`. They fetch and store, and decide nothing.
// Each one has a promise. The proof in ../proofs rests on them, and ../tests holds them to it.
// When a hook throws, nothing was written.
import { CHANGED, exact, SAVED, text, UNKNOWN } from './database.ts'

// What was read, just as the database gave it.
type Bookmark = { owner: number; url: string; title: string }
type Friendship = { id: number; other: number }

export type ShareFacts = {
  // Whether the caller has a full account.
  member: boolean
  bookmark: Bookmark | null
  friendships: Friendship[]
}

// One new share, and with it one message for its receiver.
export type Share = { bookmark: number; sender: number; receiver: number; message: string }

// Promise: what it brings is what is stored, all of it from one moment, since D1 runs a batch as one transaction.
export const readShare = async (db: D1Database, me: number, id: number, friends: number[]): Promise<ShareFacts> => {
  const [users, bookmarks, friendships] = await db.batch([
    db.prepare('SELECT fullAccount FROM user WHERE id = ?1').bind(me),
    db.prepare('SELECT owner, url, title FROM bookmark WHERE id = ?1').bind(id),
    db.prepare('SELECT id, other FROM friend WHERE owner = ?1 AND other IN (SELECT value FROM json_each(?2))').bind(me, JSON.stringify(friends)),
  ])
  return {
    member: (users.results as { fullAccount: number }[])[0]?.fullAccount === 1,
    bookmark: (bookmarks.results as Bookmark[])[0] ?? null,
    friendships: friendships.results as Friendship[],
  }
}

// Everything that was read, value by value: the bookmark, that each friendship is still the same row, and the full account.
const STILL_SO = `SELECT 1 FROM bookmark b JOIN user u ON u.id = ?2 AND u.fullAccount = 1
  WHERE b.id = ?3 AND b.owner = ?4 AND b.url = ?5 AND b.title = ?6 AND NOT EXISTS (
    SELECT 1 FROM json_each(?7) was LEFT JOIN friend f ON f.owner = ?2 AND f.other = was.value ->> 'other' WHERE f.id IS NOT was.value ->> 'id')`

// Promise: with SAVED each share is stored, unless its receiver had this bookmark already, and each message waits to go out. At that moment all that was read was still so.
// With CHANGED it wasn't, and nothing is written. With UNKNOWN nobody can tell. It is all or nothing either way.
export const saveShares = async (db: D1Database, me: number, id: number, shares: Share[], title: string, url: string, facts: ShareFacts, request: string): Promise<number> => {
  if (facts.bookmark === null) throw new Error('there is no bookmark to share')
  const { owner, url: oldUrl, title: oldTitle } = facts.bookmark
  exact(owner); text(oldUrl); text(oldTitle)
  for (const row of facts.friendships) { exact(row.id); exact(row.other) }
  const rows = JSON.stringify(shares)
  const guard = db.prepare(`INSERT INTO request (number, holds) VALUES (?1, (${STILL_SO}))`)
    .bind(request, me, id, owner, oldUrl, oldTitle, JSON.stringify(facts.friendships))
  const add = db.prepare(`INSERT INTO share (bookmark, sender, receiver, message)
    SELECT value ->> 'bookmark', value ->> 'sender', value ->> 'receiver', value ->> 'message' FROM json_each(?1) WHERE true
    ON CONFLICT (bookmark, receiver) DO NOTHING`).bind(rows)
  const notify = db.prepare(`INSERT INTO note (request, receiver, bookmark, title, url, message)
    SELECT ?2, value ->> 'receiver', value ->> 'bookmark', ?3, ?4, value ->> 'message' FROM json_each(?1)`).bind(rows, request, title, url)

  try {
    await db.batch([guard, add, notify])
    return SAVED
  } catch (error) {
    return String(error).includes('NOT NULL constraint failed: request.holds') ? CHANGED : UNKNOWN
  }
}
