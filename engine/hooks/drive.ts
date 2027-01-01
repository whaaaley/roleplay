// Carries what the engine asks for to the hooks, and their answers back. It knows no program: all it needs stands in the file.
// It decides one thing by itself, what an error comes to. Before a save nothing was written, so the answer is Failed. An error of a save itself says nothing about what is stored, so it isn't known.
import { type File, type Procedure, readFile } from './file.ts'
import { exact, FAILED, held, type Hooks, own, typed, UNKNOWN, type Value } from './interface.ts'
import { type Reckon, type Reckoned, reckons, ROOM, type Work } from './reckon.ts'
import { safe, safeAsync } from './safe.ts'

type Calls = {
  begin: (me: bigint) => number
  found: (at: number, there: number, facts: number) => [number, number]
  saved: (outcome: number, tries: number) => number
}

export type Engine = Readonly<{ engine: Readonly<Calls>; file: File; reckons: (one: Reckon, given: Record<string, unknown>) => Reckoned | undefined }>
export type Answer = { kind: 'SignedOut' | 'NotFound' | 'NotKnown' } | { kind: 'Refused' | 'Failed'; says: string } | { kind: 'Worked'; fields: Record<string, Reckoned> }

const PAGE = 65536
// The same in every program. The runner and Lean have it too.
const REFUSED = 'You may not do this.'

// The file goes into the memory once, and nothing writes there again: the engine writes only behind it, and its memory stays in here.
export const start = (module: WebAssembly.Module, bytes: ArrayBuffer): Engine => {
  const file = readFile(bytes)
  const { memory, begin, found, saved, work } = new WebAssembly.Instance(module, {}).exports as unknown as Calls & { memory: WebAssembly.Memory; work: Work }
  const more = Math.ceil((bytes.byteLength + (file.reckoning ? ROOM : 0)) / PAGE) - memory.buffer.byteLength / PAGE
  if (more > 0) memory.grow(more)
  new Uint8Array(memory.buffer).set(new Uint8Array(bytes))
  return Object.freeze({ engine: Object.freeze({ begin, found, saved }), file, reckons: (one, given) => reckons(memory, work, bytes.byteLength, one, given) })
}

const saved = async (hooks: Hooks, ...given: Parameters<Hooks['save']>): Promise<number> => {
  const { data, error } = await safeAsync(async () => hooks.save(...given))
  return error ? UNKNOWN : data
}

// The fields of an answer, in the list at this place. Behind each field stands where it comes from: 0 is the row, and from 1 on it is an input.
const fields = (file: File, { table, pick }: Procedure, at: number, row: Value[], inputs: Value[]): Answer => ({
  kind: 'Worked',
  fields: Object.fromEntries(file.list(at, 2).all.map(([field, from]) => [table.fields[field].name, from === 0 ? row[pick.indexOf(field)] : inputs[from - 1]])),
})

const drive = async ({ engine, file }: Engine, hooks: Hooks, procedure: Procedure, me: number, inputs: Value[], request: string): Promise<Answer> => {
  const id = Number(inputs[procedure.id])
  for (let tries = 1; ; tries++) {
    const found = await hooks.read(file, procedure, me, id)
    const [code, at] = engine.found(procedure.code, Number(found.there), found.facts)
    if (code === 0) return { kind: 'NotFound' }
    if (code === 1) return { kind: 'Refused', says: REFUSED }
    // They may read it, so they may learn that something is wrong with it.
    const row = held(procedure, found)
    if (code === 3) return fields(file, procedure, at, row, inputs)

    const { all, end } = file.list(at, 3)
    const outcome = await saved(hooks, file, procedure, me, id, all.map(([, field, input]) => [field, inputs[input]]), row, request)
    if (outcome === FAILED) return { kind: 'Failed', says: procedure.fails }
    const next = engine.saved(outcome, tries)
    if (next === 2) return { kind: 'Failed', says: procedure.fails }
    if (next === 3) return { kind: 'NotKnown' }
    // The answer stands behind the save: 3 and its list, or 0 for NotFound.
    if (next === 0) return file.number(end) === 3 ? fields(file, procedure, (end + 1) * 4, row, inputs) : { kind: 'NotFound' }
  }
}

// `me` is 0 for a visitor.
export const ask = async (app: Engine, hooks: Hooks, name: string, me: number, given: Record<string, unknown>, request: unknown): Promise<Answer> => {
  const one = app.file.reckon(name)
  if (one !== undefined) {
    const { data } = safe(() => app.reckons(one, given))
    return data == null ? { kind: 'Failed', says: one.fails } : { kind: 'Worked', fields: data as Record<string, Reckoned> }
  }
  const procedure = app.file.procedure(name)
  if (procedure === undefined) throw new Error(`there is no ${name}`)
  const { data, error } = await safeAsync(async (): Promise<Answer> => {
    if (app.engine.begin(BigInt(exact(me))) === 0) return { kind: 'SignedOut' }
    if (typeof request !== 'string') throw new TypeError('a request has no number')
    // Each input is held against its type before anything is read.
    const inputs = procedure.takes.map((column) => typed(column, own(given, column.name)))
    return await drive(app, hooks, procedure, exact(me), inputs, request)
  })
  return error ? { kind: 'Failed', says: procedure.fails } : data
}
