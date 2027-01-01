// Carries what the engine asks for to the hooks, and their answers back. It knows no program: all it needs stands in the file.
// It decides one thing by itself: when a hook throws, nothing was written, and the answer is Failed.
import { exact, type Found, read, save, typed, type Value } from './database.ts'
import { type File, type Procedure, readFile } from './file.ts'

type Calls = {
  begin: (me: bigint) => number
  found: (at: number, there: number, facts: number) => [number, number]
  saved: (outcome: number, tries: number) => number
}

export type Engine = { engine: Calls; file: File }
export type Hooks = { read: typeof read; save: typeof save }
export type Answer = { kind: 'SignedOut' | 'NotFound' | 'Refused' | 'Failed' | 'NotKnown' } | { kind: 'Worked'; fields: Record<string, Value> }

const PAGE = 65536

// The file goes into the memory once, and nothing writes there again: the engine can't, and its memory stays in here.
export const start = (module: WebAssembly.Module, bytes: ArrayBuffer): Engine => {
  const { memory, begin, found, saved } = new WebAssembly.Instance(module, {}).exports as unknown as Calls & { memory: WebAssembly.Memory }
  const more = Math.ceil(bytes.byteLength / PAGE) - memory.buffer.byteLength / PAGE
  if (more > 0) memory.grow(more)
  new Uint8Array(memory.buffer).set(new Uint8Array(bytes))
  return { engine: { begin, found, saved }, file: readFile(bytes) }
}

// The fields of an answer, in the list at this place. Behind each field stands where it comes from: 0 is the row, and from 1 on it is an input.
const fields = (file: File, { table, pick }: Procedure, at: number, found: Found, inputs: Value[]): Answer => ({
  kind: 'Worked',
  fields: Object.fromEntries(file.list(at, 2).all.map(([field, from]) => [table.fields[field].name, from === 0 ? found.row[pick.indexOf(field)] : inputs[from - 1]])),
})

const drive = async ({ engine, file }: Engine, hooks: Hooks, db: D1Database, procedure: Procedure, me: number, inputs: Value[], request: string): Promise<Answer> => {
  const id = Number(inputs[procedure.id])
  for (let tries = 1; ; tries++) {
    const found = await hooks.read(db, file, procedure, me, id)
    const [code, at] = engine.found(procedure.code, Number(found.there), found.facts)
    if (code === 0) return { kind: 'NotFound' }
    if (code === 1) return { kind: 'Refused' }
    if (code === 3) return fields(file, procedure, at, found, inputs)

    const { all, end } = file.list(at, 3)
    const next = engine.saved(await hooks.save(db, file, procedure, me, id, all.map(([, field, input]) => [field, inputs[input]]), found, request), tries)
    if (next === 2) return { kind: 'Failed' }
    if (next === 3) return { kind: 'NotKnown' }
    // The answer stands behind the save: 3 and its list, or 0 for NotFound.
    if (next === 0) return file.number(end) === 3 ? fields(file, procedure, (end + 1) * 4, found, inputs) : { kind: 'NotFound' }
  }
}

// Each input is held against its type, and a text against its limits, before anything is read.
const taken = (procedure: Procedure, given: Record<string, unknown>): Value[] => procedure.takes.map((column) => {
  const value = typed(column, given[column.name])
  const long = typeof value === 'string' ? [...value].length : column.kind.low
  if (column.kind.of === 'text' && (long < column.kind.low || long > column.kind.high)) throw new RangeError(`${column.name} is too short or too long`)
  return value
})

// `me` is 0 for a visitor.
export const ask = async (app: Engine, hooks: Hooks, db: D1Database, name: string, me: number, given: Record<string, unknown>, request: unknown): Promise<Answer> => {
  const procedure = app.file.procedures.get(name)
  if (procedure === undefined) throw new Error(`there is no ${name}`)
  try {
    if (app.engine.begin(BigInt(exact(me))) === 0) return { kind: 'SignedOut' }
    if (typeof request !== 'string') throw new TypeError('a request has no number')
    return await drive(app, hooks, db, procedure, exact(me), taken(procedure, given), request)
  } catch {
    return { kind: 'Failed' }
  }
}
