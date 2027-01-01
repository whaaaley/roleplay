// Runs the engine with rows in memory, holds that tool to the promises of the hooks, and the engine against the runner.
// A tool for a real database runs the same lists of tests in a repository of its own.
import assert from 'node:assert/strict'
import { test } from 'node:test'
import { ask, start } from '../hooks/drive.ts'
import { readFile } from '../hooks/file.ts'
import { FAILED, type Hooks, SAVED } from '../hooks/interface.ts'
import { counted } from './counted.ts'
import { faults, memory } from './memory.ts'
import { promises } from './promises.ts'
import { reckoned } from './reckoned.ts'
import { built, comparesRightly, engine, home, type Place, requests } from './requests.ts'

const [mia, article, draft] = [1, 20, 40]
const module = engine()
const files = { bookmarks: readFile(built('bookmarks')), drafts: readFile(built('drafts')), notes: readFile(built('notes')) }
const apps = Object.fromEntries(['bookmarks', 'drafts', 'forms', 'notes'].map((name) => [name, start(module, built(name))]))

const inMemory = (): Place => {
  const world = memory()
  return {
    world,
    ask: async (procedure, me, given, { request, meanwhile, times, breaks } = {}) => {
      const { hooks, counts } = counted(breaks === undefined ? world.hooks : world.broken(breaks), meanwhile, times)
      const answer = await ask(apps[home[procedure]], hooks, procedure, me, given, request)
      return { answer, ...counts }
    },
  }
}

for (const [says, holds] of promises) test(`in memory: ${says}`, () => holds(memory(), files))
for (const [says, holds] of reckoned) test(says, holds)
for (const [says, holds] of requests) test(says, () => holds(inMemory()))
test('a wrong id, answer or row is noticed when both are compared', comparesRightly)

// Where two parts of a tool stand apart, the test that gets in between has to see it, and not only the ones with many requests at once.
const apart = ['brings what it saw before it was asked', 'reads each value by itself', 'reads the facts by themselves', 'asks by itself whether a row is there', 'takes the values of a row that is gone by now', 'looks first and writes later']
test('a change that never comes, or waits without an end, fails the test', async () => {
  for (const [blocked, says] of [[() => new Promise<void>(() => {}), /nothing was tried/], [async () => {}, /still not stored/]] as const) {
    for (const [name, holds] of promises.filter(([says]) => says.startsWith('whoever gets in front'))) {
      const world = memory()
      let stuck = false
      const never = new Promise<void>(() => {})
      await assert.rejects(holds({
        ...world, blocked, patience: 20,
        put: (...given) => stuck ? never : world.put(...given),
        drop: (...given) => stuck ? never : world.drop(...given),
        // This tool goes on after an error, as one may.
        stepped: (step) => world.stepped(async () => { stuck = true; await step().catch(() => {}) }),
      }, files), says, name)
    }
  }
})
for (const fault of faults) {
  test(`a tool is noticed that ${fault}`, async () => {
    const failed: string[] = []
    for (const [says, holds] of promises) await holds(memory(fault), files).catch((error) => { assert.ok(error instanceof assert.AssertionError, String(error)); failed.push(says) })
    assert.notDeepEqual(failed, [], 'no promise noticed it')
    if (apart.includes(fault)) assert.ok(failed.some((says) => says.startsWith('whoever gets in front')), failed.join('\n'))
  })
}

test('an error that a save never told of is not known, and only FAILED says that it failed', async () => {
  const hooks = (save: Hooks['save']): Hooks => ({ read: async () => ({ there: true, facts: 1, row: [article, 'Old', 'https://a.example'] }), save })
  const answer = (save: Hooks['save']) => ask(apps.bookmarks, hooks(save), 'updateBookmark', 1, { id: article, newTitle: 'New' }, 'r')
  assert.deepEqual(await answer(async () => { throw new Error('nobody thought of this') }), { kind: 'NotKnown' })
  assert.deepEqual(await answer(() => { throw new Error('nor of this') }), { kind: 'NotKnown' })
  assert.deepEqual(await answer(async () => FAILED), { kind: 'Failed', says: 'Failed to save the bookmark.' })
})

test('what is changed in the file after the start changes nothing in the engine', async () => {
  const bytes = built('bookmarks')
  const app = start(module, bytes)
  const sets: unknown[] = []
  const hooks = { read: async () => ({ there: true, facts: 1, row: [article, 'Old', 'https://a.example'] }), save: async (...given: unknown[]) => { sets.push(given[4]); return SAVED } }
  const asks = () => ask(app, hooks, 'updateBookmark', mia, { id: article, newTitle: 'New' }, 'r')
  const first = await asks()
  new Uint32Array(bytes).fill(0)
  const procedure = app.file.procedure('updateBookmark')!
  const changes: (() => void)[] = [
    () => { (procedure.table as { name: string }).name = 'Team' }, () => { (procedure.table.fields[3] as { name: string }).name = 'title' }, () => { (procedure.pick as number[])[0] = 1 },
    () => { (procedure.table.edit as number[])[4] = 255 }, () => { (app.file.names as string[])[0] = 'Other' }, () => { (app as { file: unknown }).file = {} }, () => { (app.engine as { begin: unknown }).begin = () => 1 },
  ]
  for (const change of changes) assert.throws(change, TypeError, String(change))
  assert.deepEqual(await asks(), first)
  assert.deepEqual(first, { kind: 'Worked', fields: { id: article, title: 'New', url: 'https://a.example' } })
  assert.deepEqual(sets[1], sets[0])
})

test('a procedure with a long text in it is read, and a file that is too large is not', async () => {
  const words = new Uint32Array(built('drafts'))
  const fails = 'Failed to save the draft.'
  const at = words.findIndex((_, i) => words[i] === fails.length && String.fromCodePoint(...words.subarray(i + 1, i + 1 + fails.length)) === fails)
  const longer = (length: number) => Uint32Array.from([...words.subarray(0, at), length, ...Array.from({ length }, () => 0x1f600), ...words.subarray(at + 1 + fails.length)]).buffer
  const most = 262144 - (words.length - fails.length)
  const app = start(module, longer(most))
  assert.equal(app.file.procedure('updateDraft')?.fails, '\u{1F600}'.repeat(most))
  const hooks = { read: async () => ({ there: true, facts: 1, row: ['Old', null] }), save: async () => SAVED }
  assert.deepEqual(await ask(app, hooks, 'readDraft', mia, { id: draft }, 'r'), { kind: 'Worked', fields: { reviewer: null, title: 'Old' } })
  assert.throws(() => start(module, longer(most + 1)), RangeError)
})
