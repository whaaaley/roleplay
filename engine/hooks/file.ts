// Reads the file of a checked program, as docs/file.md lays it out. Lean has checked it when the app was built, so nothing is checked here again.
export type Kind = { optional: boolean; of: 'text' | 'row'; low: number; high: number; table: number }
export type Column = { name: string; kind: Kind }
export type Fact = { of: 'holds' | 'through' | 'role'; field: number; name: string }
export type Table = { name: string; fields: Column[]; facts: Fact[]; read: number[]; edit: number[] }
export type Procedure = { name: string; fails: string; takes: Column[]; table: Table; id: number; pick: number[]; code: number }
// `number` gives one number of the file, by its place. `list` gives a list as the engine points to it, by its byte: how many there are, and then so many numbers for each.
export type File = {
  names: string[]
  procedures: Map<string, Procedure>
  number: (place: number) => number
  list: (byte: number, width: number) => { all: number[][]; end: number }
}

const FACTS = ['holds', 'through', 'role'] as const

// It keeps a copy of its own, so nobody can change afterwards what the engine has decided about.
export const readFile = (bytes: ArrayBuffer): File => {
  const numbers = new Uint32Array(bytes.slice(0))
  // It begins with its version.
  let at = 1
  const next = (): number => numbers[at++]
  const many = <T>(one: () => T): T[] => Array.from({ length: next() }, one)
  const word = (): string => String.fromCodePoint(...many(next))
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
    return [name, { name, fails, takes, table, id, pick, code: begins }]
  })
  return {
    names,
    procedures: new Map(procedures),
    number: (place) => numbers[place],
    list: (byte, width) => {
      const begins = byte / 4 + 1
      const all = Array.from({ length: numbers[byte / 4] }, (_, i) => [...numbers.subarray(begins + i * width, begins + (i + 1) * width)])
      return { all, end: begins + all.length * width }
    },
  }
}
