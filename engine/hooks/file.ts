// Reads the file of a checked program, as docs/file.md lays it out. Lean has checked it when the app was built, so only its size is looked at here.
import { type Reckon, reckon } from './reckon.ts'

// Goes through the numbers of a file from front to back.
export type Reader = Readonly<{ next: () => number; many: <T>(one: () => T) => T[]; word: () => string }>
export type Kind = Readonly<{ optional: boolean; of: 'text' | 'row'; low: number; high: number; table: number }>
export type Column = Readonly<{ name: string; kind: Kind }>
export type Fact = Readonly<{ of: 'holds' | 'through' | 'role'; field: number; name: string }>
export type Table = Readonly<{ name: string; fields: readonly Column[]; facts: readonly Fact[]; read: readonly number[]; edit: readonly number[] }>
export type Procedure = Readonly<{ name: string; fails: string; takes: readonly Column[]; table: Table; id: number; pick: readonly number[]; code: number }>
// `number` gives one number of the file, by its place. `list` gives a list as the engine points to it, by its byte: how many there are, and then so many numbers for each.
export type File = Readonly<{
  names: readonly string[]
  procedure: (name: string) => Procedure | undefined
  // Says whether anything in it is a calculation, which takes more memory.
  reckoning: boolean
  reckon: (name: string) => Reckon | undefined
  number: (place: number) => number
  list: (byte: number, width: number) => { all: number[][]; end: number }
}>

const FACTS = ['holds', 'through', 'role'] as const

// As many numbers as a file has at most. Lean and the compiler hold it to the same.
const LARGEST = 262144

// Nobody can change it any more, nor anything in it.
const fixed = <T>(value: T): T => {
  if (typeof value === 'object' && value !== null && !Object.isFrozen(value)) {
    Object.freeze(value)
    Object.values(value).forEach(fixed)
  }
  return value
}

// It keeps a copy of its own, and all it gives out is fixed, so nobody can change afterwards what the engine has decided about.
export const readFile = (bytes: ArrayBuffer): File => {
  if (bytes.byteLength / 4 > LARGEST) throw new RangeError('the file is too large')
  const numbers = new Uint32Array(bytes.slice(0))
  // It begins with its version.
  let at = 1
  const next = (): number => numbers[at++]
  const many = <T>(one: () => T): T[] => Array.from({ length: next() }, one)
  const word = (): string => many(() => String.fromCodePoint(next())).join('')
  const kind = (): Kind => {
    const [optional, of, one, two] = [next(), next(), next(), next()]
    return { optional: optional === 1, of: of === 0 ? 'text' : 'row', low: one, high: two, table: one }
  }
  const column = (): Column => ({ name: word(), kind: kind() })
  const fact = (): Fact => ({ of: FACTS[next()], field: next(), name: word() })

  // The engine has the code for these, so they are only passed by.
  const answer = (): void => { if (next() === 1) { next(); many(next) } }
  const lines = (): void => {
    for (;;) {
      const line = next()
      if (line === 1) { next(); many(() => [next(), next()]) }
      if (line === 2) next()
      if (line > 1) return answer()
    }
  }
  // An answer in the code is 0, or 3 with a list of pairs.
  const answerCode = (): void => { if (next() === 3) many(() => [next(), next()]) }
  const code = (): void => {
    many(next)
    while (numbers[at] === 1) at++
    if (numbers[at] === 2) { at++; many(() => [next(), next(), next()]) }
    answerCode()
  }

  const names = many(word)
  // Which fields hold a person is for Lean.
  many(() => many(word))
  const tables = many((): Table => ({ name: names[next()], fields: many(column), facts: many(fact), read: many(next), edit: many(next) }))
  const procedures = many((): [string, Procedure] => {
    const [name, fails, takes, table, id] = [word(), word(), many(column), tables[next()], next()]
    // Its `only` is for Lean. What is saved is always the row that was read.
    next()
    const pick = many(next)
    lines()
    const begins = at * 4
    code()
    return [name, fixed({ name, fails, takes, table, id, pick, code: begins })]
  })
  const reckons = new Map(many(() => reckon({ next, many, word })).map((one) => [one.name, fixed(one)]))
  const called = new Map(procedures)
  return fixed({
    names,
    procedure: (name: string) => called.get(name),
    reckoning: reckons.size > 0,
    reckon: (name: string) => reckons.get(name),
    number: (place: number) => numbers[place],
    list: (byte: number, width: number) => {
      const begins = byte / 4 + 1
      const all = Array.from({ length: numbers[byte / 4] }, (_, i) => [...numbers.subarray(begins + i * width, begins + (i + 1) * width)])
      return { all, end: begins + all.length * width }
    },
  })
}
