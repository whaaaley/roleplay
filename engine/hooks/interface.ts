// What the driver asks of a tool that keeps rows. It names no database, and a tool decides nothing.
// Each promise here is one that the proof in ../proofs rests on, and ../tests/promises.ts holds every tool to it.
import type { Column, File, Procedure } from './file.ts'

export type Value = string | number | null
// What was read, one value for each field behind `pick`, just as it is stored. Each bit of `facts` is one fact of the table, in the order of the file.
export type Found = { there: boolean; facts: number; row: Value[] }

export const SAVED = 0
export const CHANGED = 1
export const UNKNOWN = 2

export type Hooks = Readonly<{
  // Promise: what it brings is what is stored, the row and its facts, all of it from one moment.
  // It says nothing about a value of a wrong type, or a stranger would learn that the row is there. `held` looks at that, once the engine has let them in.
  read: (file: File, procedure: Procedure, me: number, id: number) => Promise<Found>
  // Promise: `sets` are the fields to store, and `row` is what was read.
  // With SAVED they are stored and nothing else is, and at that moment the row still held each value that was read, and who asks could still read those and change these. The right may come from another fact than before. A field that is set and wasn't read isn't compared.
  // With CHANGED it wasn't so, and nothing is written. With UNKNOWN nobody can tell whether it is stored.
  // A request number is stored with its save and never saves twice. Coming back, it gives UNKNOWN, or CHANGED where that is true.
  // When it throws, nothing was written.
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
