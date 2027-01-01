// A tool that keeps its rows in memory, so that a second one passes the promises. With a fault it breaks one of them on purpose, and a test has to notice.
import type { File, Procedure } from '../hooks/file.ts'
import { CHANGED, type Found, type Hooks, SAVED, UNKNOWN, type Value } from '../hooks/interface.ts'
import type { World } from './promises.ts'

type Row = Record<string, Value>
export const faults = [
  'reads each value by itself', 'hides a wrong value', 'finds a role without its team', 'forgets a role beside another fact',
  'looks first and writes later', 'ignores capital letters', 'compares only what it stores', 'looks only whether the row is the same', 'asks no right to change', 'asks no right to read', 'wants the same fact as before', 'stops at any change', 'ignores who asks',
  'stores in every row', 'stores the whole row that it read', 'keeps no number', 'keeps a number of a save that stopped', 'writes before it looks',
  'says saved for a number that comes back', 'says changed for a number that comes back', 'says that a lost reply failed', 'throws when a reply is lost', 'says changed when it is away', 'says saved when it is away', 'finds nothing when it is away',
] as const
export type Fault = (typeof faults)[number]

export const memory = (fault?: Fault): World => {
  const tables = new Map<string, Map<number, Row>>()
  const numbers = new Set<string>()
  const table = (name: string) => tables.get(name) ?? tables.set(name, new Map()).get(name)!
  const pause = () => new Promise<void>((done) => setImmediate(done))

  const facts = (file: File, { table: { fields, facts: all } }: Procedure, me: number, row: Row): number => {
    const holds = all.map(({ of, field, name }) => {
      const value = row[fields[field].name]
      if (of === 'holds') return value === me
      const to = value === null ? undefined : table(file.names[fields[field].kind.table]).get(Number(value))
      if (of === 'through') return to !== undefined && to[name] === me
      return (to !== undefined || fault === 'finds a role without its team') && [...table('TeamMember').values()].some((member) => member.team === value && member.user === me && member.role === name)
    })
    const first = holds.indexOf(true)
    return holds.reduce((sum, yes, i) => yes && (fault !== 'forgets a role beside another fact' || i === first) ? sum | (1 << i) : sum, 0)
  }

  // What the last read of somebody came to. Only a fault looks at it.
  const before = new Map<number, { facts: number; row: Row }>()
  const hooks = (breaks?: 'read' | 'save' | 'reply'): Hooks => ({
    read: async (file, procedure, me, id): Promise<Found> => {
      const none = { there: false, facts: 0, row: [] }
      if (breaks === 'read') {
        if (fault === 'finds nothing when it is away') return none
        throw new Error('the memory is away')
      }
      const { table: { name, fields }, pick } = procedure
      const row = table(name).get(id)
      if (row === undefined) return none
      const values: Value[] = []
      for (const field of pick) {
        if (fault === 'reads each value by itself') await pause()
        const value = table(name).get(id)![fields[field].name]
        if (fault === 'hides a wrong value' && value === '') return none
        values.push(value)
      }
      const found = facts(file, procedure, me, table(name).get(id)!)
      before.set(me, { facts: found, row })
      return { there: true, facts: found, row: values }
    },

    save: async (file, procedure, me, id, sets, read, request): Promise<number> => {
      const { table: { name, fields, read: reads, edit }, pick } = procedure
      if (breaks === 'save') {
        if (fault === 'says changed when it is away') return CHANGED
        if (fault === 'says saved when it is away') return SAVED
        throw new Error('the memory is away')
      }
      const row = table(name).get(id)
      const was = before.get(me)
      const write = () => {
        const fresh = Object.fromEntries(sets.map(([field, value]) => [fields[field].name, value]))
        for (const [at, one] of table(name)) {
          if (at === id) table(name).set(at, { ...(fault === 'stores the whole row that it read' ? was!.row : one), ...fresh })
          else if (fault === 'stores in every row') table(name).set(at, { ...one, ...fresh })
        }
      }
      if (fault === 'keeps a number of a save that stopped') numbers.add(request)
      if (fault === 'writes before it looks') write()

      const same = (field: number, value: Value) => {
        const now = row![fields[field].name]
        if (fault === 'compares only what it stores' && !sets.some(([set]) => set === field)) return true
        if (fault === 'ignores capital letters') return String(now).toLowerCase() === String(value).toLowerCase()
        return now === value
      }
      const may = (rights: readonly number[], of: readonly number[]) => row !== undefined && of.every((field) => facts(file, procedure, me, row) & rights[field])
      let right = (fault === 'asks no right to read' || may(reads, pick)) && (fault === 'asks no right to change' || may(edit, sets.map(([field]) => field)))
      if (fault === 'ignores who asks') right = true
      if (fault === 'wants the same fact as before' && row !== undefined) right &&= facts(file, procedure, me, row) === was!.facts
      if (fault === 'stops at any change') right &&= row === was!.row
      const holds = row !== undefined && (fault === 'looks only whether the row is the same' ? row === was!.row : right && pick.every((field, i) => same(field, read[i])))
      if (!holds) return CHANGED
      if (numbers.has(request) && fault !== 'keeps a number of a save that stopped') return fault === 'says saved for a number that comes back' ? SAVED : fault === 'says changed for a number that comes back' ? CHANGED : UNKNOWN

      if (fault === 'looks first and writes later') await pause()
      write()
      if (fault !== 'keeps no number') numbers.add(request)
      if (breaks !== 'reply') return SAVED
      if (fault === 'throws when a reply is lost') throw new Error('the reply got lost')
      return fault === 'says that a lost reply failed' ? CHANGED : UNKNOWN
    },
  })

  return {
    hooks: hooks(),
    broken: hooks,
    put: async (name, row) => { await pause(); table(name).set(Number(row.id), { ...row }) },
    drop: async (name, id) => { table(name).delete(id) },
    rows: async (name) => [...table(name).values()].map((row) => ({ ...row })),
    requests: async () => [...numbers],
  }
}
