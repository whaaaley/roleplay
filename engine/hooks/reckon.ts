// Carries a calculation to the engine and its result back. It touches no table, so no hook is asked.
import type { Reader } from './file.ts'
import { own } from './interface.ts'

export type Shape = Readonly<{ optional: boolean }> & (
  | Readonly<{ of: 'text'; low: number; high: number }>
  | Readonly<{ of: 'number'; low: number; high: number }>
  | Readonly<{ of: 'boolean' }>
  | Readonly<{ of: 'choice'; names: readonly string[] }>
  | Readonly<{ of: 'list'; low: number; high: number; item: Shape }>
  | Readonly<{ of: 'set'; fields: readonly Field[] }>
)
export type Field = Readonly<{ name: string; shape: Shape }>
export type Reckon = Readonly<{ name: string; fails: string; takes: readonly Field[]; gives: Shape; code: number }>
export type Reckoned = string | number | boolean | null | Reckoned[] | { [name: string]: Reckoned }
export type Work = (at: number, frame: number, heap: number, left: number) => [number, bigint]

// Nothing is the smallest number of 64 bits, which no number of the language gets near.
const NOTHING = -(2n ** 63n)
// How much memory one calculation gets besides the file, and how many steps it may take.
export const ROOM = 64 * 1024 * 1024
const STEPS = 50_000_000

const shape = (read: Reader): Shape => {
  const optional = read.next() === 1
  const wide = () => Number(BigInt.asIntN(64, BigInt(read.next()) | (BigInt(read.next()) << 32n)))
  const kinds: Record<number, () => Shape> = {
    0: () => ({ optional, of: 'text', low: read.next(), high: read.next() }),
    2: () => ({ optional, of: 'number', low: wide(), high: wide() }),
    3: () => ({ optional, of: 'boolean' }),
    4: () => ({ optional, of: 'choice', names: read.many(read.word) }),
    5: () => ({ optional, of: 'list', low: read.next(), high: read.next(), item: shape(read) }),
    6: () => ({ optional, of: 'set', fields: read.many(() => field(read)) }),
  }
  return kinds[read.next()]()
}
const field = (read: Reader): Field => ({ name: read.word(), shape: shape(read) })

// Its lines are for Lean, and so are the functions it calls: the engine has the steps of both.
export const reckon = (read: Reader): Reckon => {
  const [fails, name, takes, gives] = [read.word(), read.word(), read.many(() => field(read)), shape(read)]
  read.next()
  read.many(read.next)
  return { name, fails, takes, gives, code: read.next() }
}

const within = (long: number, { low, high }: { low: number; high: number }, name: string) => {
  if (long < low || long > high) throw new RangeError(`${name} is out of its limits`)
}

// Puts a value into the memory, from `at` on, and gives the number that stands for it.
const putter = (memory: WebAssembly.Memory, from: number, until: number) => {
  let at = from
  const view = new DataView(memory.buffer)
  // Everything begins at a multiple of 8.
  const take = (bytes: number) => {
    const begins = at
    at += Math.ceil(bytes / 8) * 8
    if (at > until) throw new RangeError('what goes in is too large')
    return begins
  }
  const slice = (long: number, place: number) => (BigInt(long) << 32n) | BigInt(place)
  const row = (values: bigint[]) => {
    const place = take(values.length * 8)
    values.forEach((value, i) => view.setBigInt64(place + i * 8, value, true))
    return slice(values.length, place)
  }
  const put = (kind: Shape, value: unknown, name: string): bigint => {
    if (value === null && kind.optional) return NOTHING
    if (kind.of === 'text') {
      if (typeof value !== 'string') throw new TypeError(`${name} is no text`)
      const letters = [...value]
      within(letters.length, kind, name)
      const place = take(letters.length * 4)
      letters.forEach((letter, i) => view.setUint32(place + i * 4, letter.codePointAt(0)!, true))
      return slice(letters.length, place)
    }
    if (kind.of === 'number') {
      if (typeof value !== 'number' || !Number.isSafeInteger(value)) throw new TypeError(`${name} is no whole number`)
      within(value, kind, name)
      return BigInt(value)
    }
    if (kind.of === 'boolean') {
      if (typeof value !== 'boolean') throw new TypeError(`${name} is neither true nor false`)
      return BigInt(value)
    }
    if (kind.of === 'choice') {
      const place = kind.names.findIndex((one) => one === value)
      if (place < 0) throw new RangeError(`${name} is none of its values`)
      return BigInt(place)
    }
    if (kind.of === 'list') {
      if (!Array.isArray(value)) throw new TypeError(`${name} is no list`)
      within(value.length, kind, name)
      // Not map, which leaves out a place without a value, and with it what stood there before.
      return row(Array.from({ length: value.length }, (_, i) => put(kind.item, own(value, i), name)))
    }
    if (typeof value !== 'object' || value === null || Array.isArray(value)) throw new TypeError(`${name} is no set of fields`)
    return row(kind.fields.map((one) => put(one.shape, own(value, one.name), `${name}.${one.name}`)))
  }
  return { put, row, take }
}

// Takes a value out of the memory again.
const taken = (memory: WebAssembly.Memory, kind: Shape, value: bigint): Reckoned => {
  const view = new DataView(memory.buffer)
  const take = (kind: Shape, value: bigint): Reckoned => {
    if (value === NOTHING && kind.optional) return null
    const [long, place] = [Number(value >> 32n), Number(value & 0xffffffffn)]
    if (kind.of === 'number') return Number(value)
    if (kind.of === 'boolean') return value === 1n
    if (kind.of === 'choice') return kind.names[Number(value)]
    if (kind.of === 'text') return Array.from({ length: long }, (_, i) => String.fromCodePoint(view.getUint32(place + i * 4, true))).join('')
    const one = (i: number) => view.getBigInt64(place + i * 8, true)
    if (kind.of === 'list') return Array.from({ length: long }, (_, i) => take(kind.item, one(i)))
    return Object.fromEntries(kind.fields.map(({ name, shape }, i) => [name, take(shape, one(i))]))
  }
  return take(kind, value)
}

// Gives the result, or nothing when there was no room or no time left. `from` is where the file ends.
export const reckons = (memory: WebAssembly.Memory, work: Work, from: number, { takes, gives, code }: Reckon, given: Record<string, unknown>, { steps = STEPS, until = memory.buffer.byteLength } = {}): Reckoned | undefined => {
  const { put, take } = putter(memory, Math.ceil(from / 8) * 8, until)
  const values = takes.map(({ name, shape }) => put(shape, own(given, name), name))
  const frame = take(values.length * 8)
  const view = new DataView(memory.buffer)
  values.forEach((value, i) => view.setBigInt64(frame + i * 8, value, true))
  const [done, value] = work(code, frame, until, steps)
  return done === 1 ? taken(memory, gives, value) : undefined
}
