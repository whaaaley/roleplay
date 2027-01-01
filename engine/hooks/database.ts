// The two hooks. They fetch and store for any table of a program, and decide nothing.
// Each one has a promise. The proof in ../proofs rests on them, and ../tests holds them to it.
// When a hook throws, nothing was written.
import type { Column, Fact, File, Procedure, Table } from './file.ts'

export type Value = string | number | null
// What was read, one value for each field behind `pick`, just as the database gave it. Each bit of `facts` is one fact of the table.
export type Found = { there: boolean; facts: number; row: Value[] }

// JavaScript can't tell some whole numbers apart from 2^53 on, so no id may be that large.
export const exact = (id: unknown): number => {
  if (!Number.isSafeInteger(id) || Number(id) < 0) throw new RangeError('an id is out of range')
  return Number(id)
}

// A value has the type that its field or input says, and a text keeps to its limits, counted in characters.
export const typed = ({ name, kind }: Column, value: unknown): Value => {
  if (value === null && kind.optional) return null
  if (kind.of === 'row') return exact(value)
  if (typeof value !== 'string') throw new TypeError(`${name} is no text`)
  const long = [...value].length
  if (long < kind.low || long > kind.high) throw new RangeError(`${name} is too short or too long`)
  return value
}

// A name from the file stands in SQL only in quotes.
const quoted = (name: string): string => `"${name.replaceAll('"', '""')}"`
// A table is called in the database as in the program, but with a small letter in front.
const called = (name: string): string => quoted(name.charAt(0).toLowerCase() + name.slice(1))

// One fact about the row `r`, for the person in ?1. How a role is found isn't in the file yet, so the two that there are stand here.
// The membership is found through the team, so one that outlived its team gives no right.
const asks = (file: File, table: Table, { of, field, name }: Fact): string => {
  const { name: column, kind } = table.fields[field]
  const value = `r.${quoted(column)}`
  if (of === 'holds') return `IFNULL(${value} = ?1, 0)`
  const to = called(file.names[kind.table])
  if (of === 'through') return `EXISTS (SELECT 1 FROM ${to} x WHERE x.id = ${value} AND x.${quoted(name)} = ?1)`
  return `EXISTS (SELECT 1 FROM ${to} x JOIN "teamMember" m ON m.team = x.id WHERE x.id = ${value} AND m.user = ?1 AND m.role COLLATE BINARY = '${name.replaceAll(`'`, `''`)}')`
}

// Puts a sign between all of them, halves in brackets. One behind the other, each would stand a step deeper, and D1 takes 100 steps.
const joined = (all: string[], sign: string): string => {
  if (all.length < 2) return all[0] ?? '0'
  const half = Math.ceil(all.length / 2)
  return `(${joined(all.slice(0, half), sign)} ${sign} ${joined(all.slice(half), sign)})`
}

// What is asked about the row with the id in ?2: one value for each field behind `pick`, and all facts in one number.
const seen = (file: File, { table, pick }: Procedure): string => {
  const fields = pick.map((field, i) => `r.${quoted(table.fields[field].name)} COLLATE BINARY AS f${i}`)
  const facts = table.facts.map((fact, i) => `(${asks(file, table, fact)} << ${i})`)
  return `SELECT ${[...fields, `${joined(facts, '|')} AS facts`].join(', ')} FROM ${called(table.name)} r WHERE r.id = ?2 AND ?1 = ?1`
}

// Promise: what it brings is what is stored, all of it from one moment.
// Nothing is said here about a value of a wrong type, or a stranger would learn that the row is there. `held` looks at that, once the engine has let them in.
export const read = async (db: D1Database, file: File, procedure: Procedure, me: number, id: number): Promise<Found> => {
  const row = await db.prepare(seen(file, procedure)).bind(me, id).first<Record<string, Value>>()
  if (row === null) return { there: false, facts: 0, row: [] }
  return { there: true, facts: Number(row.facts), row: procedure.pick.map((_, i) => row[`f${i}`]) }
}

// What was read, each value of the type that its field says.
export const held = ({ table, pick }: Procedure, { row }: Found): Value[] => pick.map((field, i) => typed(table.fields[field], row[i]))

export const SAVED = 0
export const CHANGED = 1
export const UNKNOWN = 2

// The table of the requests, just like this. Without `NOT NULL` a write would go through that had to stop, and without the key a request could write twice.
export const REQUEST = 'CREATE TABLE request (number TEXT PRIMARY KEY NOT NULL, holds INTEGER NOT NULL)'

// The first statement of each save, so it is about the very tables that the save meets. It gives an error, and with it nothing is written, where a save could do more than the program says:
// the table of the requests is another one, there is a trigger, a row changes along with the one it points to, or a column is worked out from others. A program never changes an id, so what happens to others then doesn't matter.
const LOOK = `SELECT CASE WHEN (SELECT COUNT(*) FROM sqlite_master WHERE type = 'table' AND name = 'request' AND sql = '${REQUEST}') = 1
  AND NOT EXISTS (SELECT 1 FROM sqlite_master WHERE type = 'trigger')
  AND NOT EXISTS (SELECT 1 FROM sqlite_master t, pragma_foreign_key_list(t.name) k WHERE t.type = 'table' AND k.on_update NOT IN ('NO ACTION', 'RESTRICT'))
  AND NOT EXISTS (SELECT 1 FROM sqlite_master t, pragma_table_xinfo(t.name) c WHERE t.type = 'table' AND c.hidden <> 0)
  THEN 1 ELSE json('no') END`

// Promise: with SAVED these fields are stored, and at that moment the row still held each value that was read, and who asks could still read them and change these fields. With CHANGED it wasn't so, and nothing is written. With UNKNOWN nobody can tell whether it is stored.
// The second statement looks once more at the row. If something changed, it puts NULL into a column that takes none, and D1 undoes the whole batch.
// The rights are asked again, and may hold for another reason than before. Each value behind `pick` is compared by itself, also one that is about to go. A field that is set and wasn't read isn't compared: who may change it can do so without having seen it. A column may take `a` and `A` for the same, and this doesn't.
// `OR ABORT` stands above what a table says for a broken rule, such as to throw the other row out.
export const save = async (db: D1Database, file: File, procedure: Procedure, me: number, id: number, sets: [number, Value][], row: Value[], request: string): Promise<number> => {
  const { table, pick } = procedure
  const same = pick.map((_, i) => `f${i} COLLATE BINARY IS ?${i + 4}`)
  // One fact is enough for each right, and a right without any is nobody's.
  const may = [...new Set([...pick.map((field) => table.read[field]), ...sets.map(([field]) => table.edit[field])])].map((rights) => `(facts & ${rights}) <> 0`)
  // No table of a program can be called `_seen`, since a name begins with a letter.
  // D1 takes 100 values in a statement. A file that passes the check has 32 fields here at most.
  const guard = db.prepare(`INSERT OR ABORT INTO request (number, holds) VALUES (?3, (WITH _seen AS MATERIALIZED (${seen(file, procedure)}) SELECT 1 FROM _seen WHERE ${joined([...same, ...may], 'AND')}))`)
    .bind(me, id, request, ...row)
  const write = db.prepare(`UPDATE OR ABORT ${called(table.name)} SET ${sets.map(([field], i) => `${quoted(table.fields[field].name)} = ?${i + 2}`).join(', ')} WHERE id = ?1`)
    .bind(id, ...sets.map(([, value]) => value))

  try {
    await db.batch([db.prepare(LOOK), guard, write])
    return SAVED
  } catch (error) {
    if (String(error).includes('malformed JSON')) throw new Error('a save could do more here than the program says', { cause: error })
    // D1 names the reason only in the text of its error. With other words it would be UNKNOWN, which is still true.
    return String(error).includes('NOT NULL constraint failed: request.holds') ? CHANGED : UNKNOWN
  }
}
