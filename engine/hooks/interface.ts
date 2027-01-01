// What the driver asks of a tool that keeps rows. It names no database, and a tool decides nothing.
// Each promise here is one that the proof in ../proofs rests on, and ../tests/promises.ts holds every tool to it.
import type { Column, File, Procedure } from './file.ts'

export type Value = string | number | null
// What was read, one value for each field behind `pick`, just as it is stored. Each bit of `facts` is one fact of the table, in the order of the file.
export type Found = { there: boolean; facts: number; row: Value[] }

export const SAVED = 0
export const CHANGED = 1
export const UNKNOWN = 2
export const FAILED = 3

export type Hooks = Readonly<{
  // Promise: what it brings is what is stored, the row and its facts, all of it from one moment.
  // Without such a row it is `{ there: false, facts: 0, row: [] }`, and the driver answers NotFound. So when it can't look, it throws, and never says that no row is there.
  // It says nothing about a value of a wrong type, or a stranger would learn that the row is there. `held` looks at that, once the engine has let them in.
  read: (file: File, procedure: Procedure, me: number, id: number) => Promise<Found>
  // `sets` are the fields to store, `row` is what was read, and `request` is the number of the request.
  // Promise: looking and storing are one step. Either all of it happens, or nothing:
  // - The look: no save with this number is stored yet, the row still holds each value that was read, and who asks can still read those and change these. The right may come from another fact than before. A field that is set and wasn't read isn't compared.
  // - What is stored: each field in `sets`, in this one row, and the number. No other field, row, table or number changes.
  // What it says:
  // - SAVED: all of it is stored.
  // - CHANGED: the row or the rights were no longer as the look wants them, and nothing is stored, the number neither.
  // - UNKNOWN: all of it is stored or nothing is, by this save or by an earlier one with this number, and nobody can tell which. A number that comes back changes nothing and gives this, or CHANGED where that is true.
  // - FAILED: surely nothing is stored, such as when it never got as far as sending anything.
  // When it throws, that counts as UNKNOWN. So an error that nobody thought of never says more than is true, and only a tool that is sure says FAILED.
  save: (file: File, procedure: Procedure, me: number, id: number, sets: [number, Value][], row: Value[], request: string) => Promise<number>
}>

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

// What was read, each value of the type that its field says.
export const held = ({ table, pick }: Procedure, { row }: Found): Value[] => pick.map((field, i) => typed(table.fields[field], row[i]))

// What a list, a set or a request holds itself, and not what it takes from another object behind it.
export const own = (of: object, key: string | number): unknown => Object.hasOwn(of, key) ? (of as Record<string | number, unknown>)[key] : undefined
