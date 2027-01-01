// A tool that keeps its rows in memory, so that a second one passes the promises. With a fault it breaks one of them on purpose, and a test has to notice.
import type { File, Procedure } from '../hooks/file.ts'
import { CHANGED, FAILED, type Found, type Hooks, SAVED, UNKNOWN, type Value } from '../hooks/interface.ts'
import type { World } from './promises.ts'

type Row = Record<string, Value>
export const faults = [
  'brings what it saw before it was asked', 'reads each value by itself', 'reads the facts by themselves', 'asks by itself whether a row is there', 'takes the values of a row that is gone by now', 'hides a wrong value', 'finds a role without its team', 'forgets a role beside another fact',
  'looks first and writes later', 'ignores capital letters', 'compares only what it stores', 'looks only whether the row is the same', 'asks no right to change', 'asks no right to read', 'wants the same fact as before', 'stops at any change', 'ignores who asks',
  'stores in every row', 'stores another membership too', 'stores only the first field', 'leaves a save half done', 'says changed when it breaks halfway', 'stores the whole row that it read', 'keeps no number', 'keeps another number when a reply is lost', 'keeps a number of a save that stopped', 'writes before it looks',
  'says saved for a number that comes back', 'says changed for a number that comes back', 'says changed when a reply is lost', 'says failed when a reply is lost', 'says failed for a number that comes back', 'says changed when it is away', 'says saved when it is away', 'throws when it knows that nothing is stored', 'finds nothing when it is away',
] as const
export type Fault = (typeof faults)[number]

export const memory = (fault?: Fault): World => {
  const tables = new Map<string, Map<number, Row>>()
  const numbers = new Set<string>()
  const table = (name: string) => tables.get(name) ?? tables.set(name, new Map()).get(name)!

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

  const still = async () => {}
  // What the last read of somebody came to. Only a fault looks at it.
  const before = new Map<number, { facts: number; row: Row }>()
  const hooks = (breaks?: 'read' | 'save' | 'reply' | { behind: number }, step = still): Hooks => ({
    read: async (file, procedure, me, id): Promise<Found> => {
      if (fault === 'brings what it saw before it was asked' && step !== still) {
        const seen = await hooks(breaks).read(file, procedure, me, id)
        await step()
        return seen
      }
      await step()
      const none = { there: false, facts: 0, row: [] }
      if (breaks === 'read') {
        if (fault === 'finds nothing when it is away') return none
        throw new Error('the memory is away')
      }
      const { table: { name, fields }, pick } = procedure
      // What is found here stays, or is looked up once more by a tool whose parts stand apart.
      const first = table(name).get(id)
      const apart = fault === 'asks by itself whether a row is there'
      if (apart) await step()
      if (apart && table(name).get(id) === undefined) return { ...none, there: first !== undefined }
      if (apart && first === undefined) return { ...none, there: false, row: pick.map((field) => table(name).get(id)![fields[field].name]) }
      const row = table(name).get(id)
      if (row === undefined) return none
      const values: Value[] = []
      for (const field of pick) {
        if (fault === 'reads each value by itself') await step()
        const value = (table(name).get(id) ?? row)[fields[field].name]
        if (fault === 'hides a wrong value' && value === '') return none
        values.push(value)
      }
      if (fault === 'reads the facts by themselves') await step()
      if (fault === 'takes the values of a row that is gone by now') { await step(); if (!table(name).has(id)) return { there: true, facts: 0, row: values } }
      const found = facts(file, procedure, me, table(name).get(id) ?? row)
      before.set(me, { facts: found, row })
      return { there: true, facts: found, row: values }
    },

    save: async (file, procedure, me, id, sets, read, request): Promise<number> => {
      await step()
      const { table: { name, fields, read: reads, edit }, pick } = procedure
      if (breaks === 'save') {
        if (fault === 'says changed when it is away') return CHANGED
        if (fault === 'says saved when it is away') return SAVED
        if (fault === 'throws when it knows that nothing is stored') throw new Error('the memory is away')
        return FAILED
      }
      const row = table(name).get(id)
      const was = before.get(me)
      // All parts of a save, one behind the other. Where one breaks, what was there before comes back.
      const number = () => { if (fault !== 'keeps no number') numbers.add(breaks === 'reply' && fault === 'keeps another number when a reply is lost' ? `${request}!` : request) }
      const store = ([field, value]: [number, Value]) => {
        for (const [at, one] of table(name)) {
          if (at === id || fault === 'stores in every row') table(name).set(at, { ...(fault === 'stores the whole row that it read' ? was!.row : one), [fields[field].name]: value })
        }
      }
      const write = () => {
        const undo = [new Map(table(name)), new Set(numbers)] as const
        const parts = [number, ...(fault === 'stores only the first field' ? sets.slice(0, 1) : sets).map((set) => () => store(set))]
        for (const [done, part] of parts.entries()) {
          if (typeof breaks === 'object' && breaks.behind === done) {
            if (fault !== 'leaves a save half done') {
              tables.set(name, undo[0])
              numbers.clear()
              for (const one of undo[1]) numbers.add(one)
            }
            throw new Error('the memory broke')
          }
          part()
        }
        if (fault === 'stores another membership too') for (const [at, one] of table('TeamMember')) if (one.role === 'reader') table('TeamMember').set(at, { ...one, role: 'editor' })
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
      if (numbers.has(request) && fault !== 'keeps a number of a save that stopped') return fault === 'says saved for a number that comes back' ? SAVED : fault === 'says changed for a number that comes back' ? CHANGED : fault === 'says failed for a number that comes back' ? FAILED : UNKNOWN

      if (fault === 'looks first and writes later') await step()
      if (fault === 'says changed when it breaks halfway') { try { write() } catch { return CHANGED } } else write()
      if (breaks !== 'reply') return SAVED
      if (fault === 'says changed when a reply is lost') return CHANGED
      if (fault === 'says failed when a reply is lost') return FAILED
      throw new Error('the reply got lost')
    },
  })

  return {
    hooks: hooks(),
    broken: hooks,
    // Behind the number, and behind the first field.
    halfway: [1, 2].map((behind) => hooks({ behind })),
    stepped: (step) => hooks(undefined, step),
    blocked: () => new Promise(() => {}),
    patience: 10_000,
    put: async (name, row) => { table(name).set(Number(row.id), { ...row }) },
    drop: async (name, id) => { table(name).delete(id) },
    rows: async (name) => [...table(name).values()].map((row) => ({ ...row })),
    requests: async () => [...numbers],
    make: async (name) => async () => { tables.delete(name) },
  }
}
