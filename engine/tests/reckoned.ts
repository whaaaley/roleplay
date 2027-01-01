// Calculations through the engine. What it gives is written as tests in roleplay, and the runner has to pass them all.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { cpSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { ask, start } from '../hooks/drive.ts'
import type { Hooks } from '../hooks/interface.ts'
import { type Field, type Reckoned, reckons, type Shape, type Work } from '../hooks/reckon.ts'
import { safe } from '../hooks/safe.ts'
import { built, engine } from './requests.ts'

const here = (path: string) => new URL(path, import.meta.url)
// How many inputs are made up for each procedure.
const CASES = 60
const PAGE = 65536
// How many calls the runner takes inside each other.
const DEEPEST = 10000

// The same numbers in each run, so that what fails once can be looked at again.
const dice = (seed: number) => (below: number): number => {
  seed = (Math.imul(seed, 1103515245) + 12345) >>> 0
  return Math.floor((seed / 2 ** 32) * below)
}

// Each limit comes up often, since that is where mistakes are.
const between = (roll: (below: number) => number, low: number, high: number): number => [low, high, low + roll(high - low + 1), low + roll(Math.min(3, high - low + 1))][roll(4)]
const LETTERS = ['a', 'B', 'é', '-', '😀', '漢']

const invent = (roll: (below: number) => number, kind: Shape): Reckoned => {
  if (kind.optional && roll(3) === 0) return null
  if (kind.of === 'number') return between(roll, kind.low, kind.high)
  if (kind.of === 'boolean') return roll(2) === 1
  if (kind.of === 'choice') return kind.names[roll(kind.names.length)]
  if (kind.of === 'text') return Array.from({ length: between(roll, kind.low, Math.min(kind.high, 12)) }, () => LETTERS[roll(LETTERS.length)]).join('')
  if (kind.of === 'list') return Array.from({ length: between(roll, kind.low, Math.min(kind.high, 9)) }, () => invent(roll, kind.item))
  return Object.fromEntries(kind.fields.map(({ name, shape }) => [name, invent(roll, shape)]))
}

// How a value is written in roleplay. The one enum there is has this name.
const literal = (kind: Shape, value: Reckoned): string => {
  if (value === null) return 'Nothing'
  if (kind.of === 'choice') return `Size.${value}`
  if (kind.of === 'list') return `[${(value as Reckoned[]).map((one) => literal(kind.item, one)).join(', ')}]`
  if (kind.of === 'set') return `{ ${kind.fields.map(({ name, shape }) => `${name}: ${literal(shape, (value as Record<string, Reckoned>)[name])}`).join(', ')} }`
  return JSON.stringify(value)
}

const hooks: Hooks = { read: () => assert.fail('it read a row'), save: () => assert.fail('it saved a row') }
const roleplay = (...words: string[]) => spawnSync(here('../../build/roleplay').pathname, words, { encoding: 'utf8', maxBuffer: 1 << 28 })
const given = (takes: readonly Field[], roll: (below: number) => number) => Object.fromEntries(takes.map(({ name, shape }) => [name, invent(roll, shape)]))

// Each procedure of a program, asked with made-up inputs.
const agrees = (program: string, from = `../../testdata/engine/${program}/`, stops: (name: string, inputs: Record<string, Reckoned>) => boolean = () => false) => async () => {
  const app = start(engine(), built(program))
  const folder = here(`../build/agree/${program}/`)
  rmSync(folder, { recursive: true, force: true })
  mkdirSync(folder, { recursive: true })
  const source = here(from)
  cpSync(source, folder, { recursive: true })
  let asked = 0
  const tooDeep: string[] = []
  for (const file of readdirSync(source)) {
    const text = readFileSync(new URL(file, source), 'utf8')
    const wrote: string[] = []
    for (const [, name] of text.matchAll(/^procedure (\w+)/gm)) {
      const one = app.file.reckon(name)
      assert.ok(one, `${name} is no calculation in the file`)
      const roll = dice(name.length)
      for (let i = 0; i < CASES; i++) {
        const inputs = given(one.takes, roll)
        const answer = await ask(app, hooks, name, 0, inputs, 'r')
        assert.equal(answer.kind, 'Worked', `${name} with ${JSON.stringify(inputs)}`)
        if (answer.kind !== 'Worked') return
        wrote.push(`test "${name} ${i}"`, `  expect visitor asks ${name}(${one.takes.map(({ name, shape }) => literal(shape, inputs[name])).join(', ')}) == ${literal(one.gives, answer.fields)}`, '')
        if (stops(name, inputs)) tooDeep.push(`${name} ${i}`)
        asked++
      }
    }
    writeFileSync(new URL(file, folder), `${text}\n${wrote.join('\n')}`)
  }
  const { status, stdout, stderr } = roleplay('test', folder.pathname)
  const said = `${stdout}${stderr}`.split('\n').filter((line) => !line.startsWith('  passed'))
  // The runner stops a function that calls itself more than 10000 times, and the engine goes on as long as it has room.
  const failed = said.flatMap((line, i) => line.startsWith('  failed: ') ? [{ name: line.slice('  failed: '.length), why: said[i + 1] }] : [])
  const others = failed.filter(({ why }) => !why.endsWith(`calls itself more than ${DEEPEST} times, each inside the one before, so it was stopped`))
  assert.deepEqual(others, [])
  assert.deepEqual(failed.map(({ name }) => name), tooDeep, 'not exactly those that go too deep were stopped')
  assert.equal(status, tooDeep.length > 0 ? 1 : 0, said.slice(0, 40).join('\n'))
  assert.ok(asked > 0, 'nothing was asked')
}

const broken = async () => {
  const bytes = built('functions')
  const app = start(engine(), bytes)
  const asks = (name: string, given: Record<string, unknown>) => ask(app, hooks, name, 0, given, 'r')
  const failed = { kind: 'Failed', says: 'Failed to greet.' }
  for (const wrong of [{}, { given: 'Mia' }, { given: '', family: 'B' }, { given: 'M'.repeat(101), family: 'B' }, { given: 7, family: 'B' }, { given: null, family: 'B' }]) assert.deepEqual(await asks('greet', wrong), failed)
  const count = { kind: 'Failed', says: 'Failed to count down.' }
  for (const from of [-1, 21, 1.5, '3', NaN, null]) assert.deepEqual(await asks('countDown', { from }), count)
}

// The memory is used again, so a place in a list that holds nothing would still have what an earlier request put there.
const holes = async () => {
  const app = start(engine(), built('functions'))
  const asks = (numbers: unknown[]) => ask(app, hooks, 'findLargest', 0, { numbers }, 'r')
  assert.deepEqual(await asks([7, 99, 8]), { kind: 'Worked', fields: { largest: 99 } })
  const withHole = [7, 99, 8]
  delete withHole[1]
  const failed = (await asks([1, 101])).kind
  assert.equal(failed, 'Failed')
  // An array can also take a value from what it is made after.
  const borrowed: unknown[] = new Array(3)
  borrowed[0] = 7
  borrowed[2] = 8
  Object.setPrototypeOf(borrowed, Object.assign(Object.create(Array.prototype), { 1: 99 }))
  for (const wrong of [withHole, borrowed, new Array(3), [7, undefined, 8], [7, null, 8]]) assert.equal((await asks(wrong)).kind, 'Failed', JSON.stringify(wrong))
}

// What an object takes from another one behind it was never in the request.
const borrowed = async () => {
  const app = start(engine(), built('functions'))
  const asks = (name: string, given: Record<string, unknown>) => ask(app, hooks, name, 0, given, 'r')
  const behind = (own: object, from: object) => Object.assign(Object.create(from), own) as Record<string, unknown>
  assert.equal((await asks('greet', { given: 'Mia', family: 'B' })).kind, 'Worked')
  assert.equal((await asks('greet', behind({ given: 'Mia' }, { family: 'B' }))).kind, 'Failed')
  const inside = { b: 'q', c: false }
  assert.equal((await asks('pairsUp', { one: { a: 1, inside }, maybe: null })).kind, 'Worked')
  assert.equal((await asks('pairsUp', { one: behind({ inside }, { a: 1 }), maybe: null })).kind, 'Failed')
  assert.equal((await asks('pairsUp', { one: { a: 1, inside: behind({ c: false }, { b: 'q' }) }, maybe: null })).kind, 'Failed')

  // A procedure with a table says so before it reads anything.
  const notes = start(engine(), built('notes'))
  let read = 0
  const counts: Hooks = { ...hooks, read: () => { read++; throw new Error('nothing stands here') } }
  const saves = (given: Record<string, unknown>) => ask(notes, counts, 'updateNote', 1, given, 'r')
  await saves({ id: 1, newTitle: 'New', newBody: 'More' })
  assert.equal(read, 1)
  for (const wrong of [behind({ id: 1, newTitle: 'New' }, { newBody: 'More' }), behind({ newTitle: 'New', newBody: 'More' }, { id: 1 })]) assert.equal((await saves(wrong)).kind, 'Failed')
  assert.equal(read, 1, 'it read a row for a request that lacks something')
}

// With too little of it, a calculation ends without a result, and never with a wrong one or a trap. With enough it gives what it always does.
const runsOut = async () => {
  const bytes = built('functions')
  const app = start(engine(), bytes)
  const one = app.file.reckon('changesList')!
  const roll = dice(5)
  const { memory, work } = new WebAssembly.Instance(engine(), {}).exports as unknown as { memory: WebAssembly.Memory; work: Work }
  new Uint8Array(memory.buffer).set(new Uint8Array(bytes))
  const from = bytes.byteLength
  const inputs = given(one.takes, roll)
  const whole = app.reckons(one, inputs)
  assert.ok(whole)
  let [without, withIt] = [0, 0]
  const tries = (room: number, steps: number) => {
    // What an earlier one left is wiped away, so that what stands behind the room now comes from this one.
    new Uint8Array(memory.buffer, from).fill(0)
    // What goes in has to fit as well, and the driver says so itself.
    const { data: came, error } = safe(() => reckons(memory, work, from, one, inputs, { steps, until: room }))
    if (error) assert.ok(error instanceof RangeError, String(error))
    if (came == null) without++
    else { withIt++; assert.deepEqual(came, whole) }
    assert.deepEqual(new Uint8Array(memory.buffer, 0, from), new Uint8Array(bytes), 'the file was changed')
    assert.ok(new Uint8Array(memory.buffer, room).every((byte) => byte === 0), 'it wrote behind its room')
  }
  const both = (says: string) => {
    assert.ok(without > 50 && withIt > 50, `${says}: ${without} without a result, ${withIt} with one`)
    without = withIt = 0
  }
  for (let steps = 0; steps < 2000; steps++) tries(PAGE, steps)
  both('steps')
  for (let room = Math.ceil(from / 8) * 8; room < from + 8000; room += 8) tries(room, 1_000_000)
  both('room')
}

export const reckoned: [string, () => Promise<void>][] = [
  ['the runner and the engine agree on functions, numbers, texts and lists', agrees('functions')],
  ['and on each example of a function or a list that the runner takes', agrees('examples', '../build/examples/', (name, { n }) => /^tries\d+Deep$/.test(name) && Number(n) > DEEPEST)],
  ['an input that its type doesn\'t allow is refused before it is worked with', broken],
  ['a list with a hole in it is refused, and shows nothing of an earlier request', holes],
  ['what an input takes from an object behind it counts for nothing', borrowed],
  ['a calculation that runs out of room or time has no result, and never a wrong one', runsOut],
]
