// The two hooks of the trial. They fetch and store, and decide nothing.
// Each one has a promise. The proof in ../proofs rests on them, and ../tests holds them to it.
// When a hook throws, nothing was written.

// What was read, just as the database gave it.
type Row = { owner: number; url: string; title: string; teamOwner: number | null; role: string | null }

export type Facts = {
  there: boolean
  owner: number
  teamOwner: number
  // 0 none, 1 reader, 2 editor
  role: number
  url: string
  // For the save, which looks whether all of it is still so. The core never sees it.
  row: Row | null
}

const ROLES = new Map([['reader', 1], ['editor', 2]])
// The membership is found through the team, so one that outlived its team gives no right.
const FROM = 'FROM bookmark b LEFT JOIN team t ON t.id = b.team LEFT JOIN teamMember m ON m.team = t.id AND m.user = ?1 WHERE b.id = ?2'

// JavaScript can't tell some whole numbers apart from 2^53 on, so no id may be that large.
export const exact = (id: number): number => {
  if (!Number.isSafeInteger(id) || id < 0) throw new RangeError('an id is out of range')
  return id
}
export const text = (value: string): string => {
  if (typeof value !== 'string') throw new TypeError('a text is of another type')
  return value
}
// SQLite may hold another type than the column says. A stored id that is none stands for nobody.
// Reading never fails over what a row holds, or a failure would tell a stranger that the row is there. The save looks at that, once the core has said yes.
export const known = (id: number | null): number => (Number.isSafeInteger(id) && Number(id) > 0 ? Number(id) : 0)

// Promise: what it brings is what is stored, all of it from one moment.
export const readBookmark = async (db: D1Database, me: number, id: number): Promise<Facts> => {
  const row = await db.prepare(`SELECT b.owner, b.url, b.title, t.owner AS teamOwner, m.role ${FROM}`).bind(me, id).first<Row>()
  if (row === null) return { there: false, owner: 0, teamOwner: 0, role: 0, url: '', row }

  return { there: true, owner: known(row.owner), teamOwner: known(row.teamOwner), role: ROLES.get(row.role ?? '') ?? 0, url: row.url, row }
}

export const SAVED = 0
export const CHANGED = 1
export const UNKNOWN = 2

// Promise: with SAVED the title is stored, and at that moment the row still held what the program had read and the right to change it still held. With CHANGED it wasn't so, and nothing is written. With UNKNOWN nobody can tell whether the title is stored.
// The first statement looks once more. If something changed, it puts NULL into a column that takes none, and D1 undoes the whole batch.
// The right is asked again, by the table's `edit(title): owner, editor(team)`, which `read` allows as well. It may hold for another reason than before.
// The rest it compares by the values themselves, also the old title that is about to go: whoever saves has to have seen what they replace. A version number would miss a row that was replaced by one with the same id and number.
export const saveTitle = async (db: D1Database, me: number, id: number, title: string, facts: Facts, request: string): Promise<number> => {
  if (facts.row === null) throw new Error('there is no row to save')
  const { url, title: old } = facts.row
  const guard = db.prepare(`INSERT INTO request (number, holds) VALUES (?3, (SELECT 1 ${FROM} AND b.url = ?4 AND b.title = ?5 AND (b.owner = ?1 OR m.role = 'editor')))`)
    .bind(me, id, request, text(url), text(old))
  const write = db.prepare('UPDATE bookmark SET title = ?1 WHERE id = ?2').bind(title, id)

  try {
    await db.batch([guard, write])
    return SAVED
  } catch (error) {
    // D1 names the reason only in the text of its error. With other words it would be UNKNOWN, which is still true.
    return String(error).includes('NOT NULL constraint failed: request.holds') ? CHANGED : UNKNOWN
  }
}
