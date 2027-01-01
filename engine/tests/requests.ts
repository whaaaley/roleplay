// Whole requests through the engine, as tests that take any tool. No database is named here.
// What the engine answers and leaves behind is also written as tests in roleplay, and the runner has to pass them all.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { ask as askApp, type Answer, start as startApp } from '../hooks/drive.ts'
import { CHANGED, SAVED, UNKNOWN, type Value } from '../hooks/interface.ts'
import type { Counts } from './counted.ts'
import { state, type World } from './promises.ts'

type Given = Record<string, unknown>
// `meanwhile` is what another request does between the read and the save, and `times` how often. `breaks` is what goes wrong in the tool.
export type More = { request?: unknown; meanwhile?: () => Promise<void>; times?: number; breaks?: 'read' | 'save' | 'reply' }
export type Came = Counts & { answer: Answer }
export type Place = Readonly<{
  world: World
  // Asks a procedure of one of the programs in testdata/engine.
  ask: (procedure: string, me: number, given: Given, more?: More) => Promise<Came>
}>

const here = (path: string) => new URL(path, import.meta.url)
export const built = (name: string): ArrayBuffer => new Uint8Array(readFileSync(here(`../build/${name}.program`))).buffer
export const engine = () => new WebAssembly.Module(readFileSync(here('../build/engine.wasm')))
// Which program each procedure stands in.
export const home: Readonly<Record<string, string>> = {
  updateBookmark: 'bookmarks', updateDraft: 'drafts', readDraft: 'drafts', updateNote: 'notes',
  setsTwoRows: 'forms', setsAndForgets: 'forms', savesAndHides: 'forms', givesTheId: 'forms', givesTheKind: 'forms', setsUnseen: 'forms', neverLooks: 'forms',
}

const [mia, ana, ben, cleo, dan, nobody] = [1, 2, 3, 4, 5, 0]
const [design, article, note, draft] = [10, 20, 30, 40]
const url = 'https://a.example'
const old = { id: article, owner: mia, team: design, url, title: 'Old' }
const team = { id: design, owner: cleo }
const member = (id: number, user: number, role: string) => ({ id, team: design, user, role })
const editing = member(1, ana, 'editor')
const reading = member(2, ben, 'reader')
const longNote = { id: note, owner: mia, title: 'Old', body: 'Long' }
const oldDraft = { id: draft, owner: mia, reviewer: null, writer: null, title: 'Old', kind: null, mark: null }

const refused = { kind: 'Refused', says: 'You may not do this.' }
const failed = { kind: 'Failed', says: 'Failed to save the bookmark.' }
const notFound = { kind: 'NotFound' }
const signedOut = { kind: 'SignedOut' }
const workedWith = (more: Given) => ({ kind: 'Worked', fields: { id: article, title: 'New', url, ...more } })
const worked = workedWith({})

const fill = async ({ put }: World) => {
  await put('Team', team)
  await put('TeamMember', editing)
  await put('TeamMember', reading)
  await put('Bookmark', old)
}
const first = async ({ rows }: World, table: string) => (await rows(table))[0]
const titleOf = async (world: World, table = 'Bookmark') => (await first(world, table))?.title

// How each test asks when it doesn't say more.
const asks = ({ ask }: Place) => {
  let number = 0
  const next = () => `r${++number}`
  return {
    bookmark: (me: number, given: Given = {}, more: More = {}) => ask('updateBookmark', me, { id: article, newTitle: 'New', ...given }, { request: next(), ...more }),
    note: (me: number, given: Given = {}, more: More = {}) => ask('updateNote', me, { id: note, newTitle: 'New', newBody: '', ...given }, { request: next(), ...more }),
    draft: (me: number, procedure = 'updateDraft', given: Given = {}, more: More = {}) => ask(procedure, me, { id: draft, newTitle: 'New', one: 'New', two: 'Two', ...given }, { request: next(), ...more }),
  }
}

// The same requests go through the runner.
type Shared = { title: string; id: number; rows: string[]; asker: string; asks: string; came: Answer; holds: string[] }
const people = new Map([[mia, 'mia'], [ana, 'ana'], [nobody, 'visitor']])
const literal = (value: unknown) => JSON.stringify(value)
const person = (name: string) => [`const ${name} = new User { name: ${literal(name)} }`, `save ${name}`]
// The runner gives its rows other ids, so each id that came back is held against the one it has to be before it gets its name in the test.
const field = (name: string, value: unknown, id: number): string => {
  if (name === 'id') { assert.equal(value, id, 'the engine gave another id'); return 'row.id' }
  if (name === 'reviewer') return value === null ? 'Nothing' : `${people.get(value as number)}.id`
  return value === null ? 'Nothing' : literal(value)
}
// A test in roleplay can't ask for the text of a failure, so it is held against the one in the program here.
const written = (text: string) => ({ title, id, rows, asker, asks, came, holds }: Shared): string => {
  if (came.kind === 'Failed') assert.equal(came.says, text.split(`procedure ${asks.split('(')[0]}(`)[1]?.match(/fails: "(.*)"/)?.[1], 'the engine failed with another text')
  const answer = came.kind === 'Refused' ? `Refused ${literal(came.says)}` : came.kind !== 'Worked' ? came.kind : `{ ${Object.entries(came.fields).map(([name, value]) => `${name}: ${field(name, value, id)}`).join(', ')} }`
  return [`test ${literal(title)}`, ...rows, '', `const answer = ${asker} asks ${asks}`, `expect answer == ${answer}`, ...holds].map((line, n) => (n === 0 || line === '' ? line : `  ${line}`)).join('\n')
}
const roleplay = (...words: string[]) => spawnSync(here('../../build/roleplay').pathname, words, { encoding: 'utf8' })
const agree = (program: string, shared: Shared[]) => {
  const folder = here(`../build/agree/${program}/`)
  const file = new URL(`${program}.roleplay`, folder)
  rmSync(folder, { recursive: true, force: true })
  mkdirSync(folder, { recursive: true })
  cpSync(here(`../../testdata/engine/${program}`), folder, { recursive: true })
  const text = readFileSync(file, 'utf8')
  writeFileSync(file, `${text}\n${shared.map(written(text)).join('\n\n')}\n`)
  const came = roleplay('test', folder.pathname)
  assert.match(came.stdout, new RegExp(`\\n${shared.length + text.split('\ntest "').length - 1} passed, 0 failed`), came.stdout.split('\n').filter((line) => !line.includes('passed:')).join('\n').slice(0, 3000) + came.stderr)
}

// A table with so many texts and teams. The editors of the first half of the teams may read, those of the second half may edit, and each text asks for other teams. What the runner says about it is held against the engine.
export const wide = async ({ put, drop, rows, make, hooks }: World, table: string, count: number, named: (start: string, i: number) => string) => {
  const folder = here('../build/agree/wide/')
  rmSync(folder, { recursive: true, force: true })
  mkdirSync(folder, { recursive: true })
  for (const name of ['people', 'teams']) cpSync(here(`../../testdata/engine/bookmarks/${name}.roleplay`), new URL(`${name}.roleplay`, folder))
  const all = Array.from({ length: count }, (_, i) => ({ text: named('t', i), team: named('g', i) }))
  const half = count / 2
  const editors = (i: number, from: number) => [i % half, ...(i < half || half === 1 ? [] : [(i + 1) % half])].map((at) => `editor(${all[from + at].team})`).join(', ')
  const texts = all.map(({ text }) => text)
  const each = (value: string) => texts.map((text) => `${text}: ${value}`).join(', ')
  // In the first one, ana edits all the teams. In each other one, a single team is missing, and with it the right to read one text, or to edit one that can still be read.
  const cases = [-1, ...all.keys()]
  writeFileSync(new URL('wide.roleplay', folder), `// a table as wide as it gets

from teams take { Team, TeamMember, TeamRole, editor }

table ${table}
  owner: User
${all.map(({ text, team }) => `  ${team}: optional Team\n  ${text}: text(1 to 9)`).join('\n')}

  can
${all.map(({ text }, i) => `    read(${text}): ${editors(i, 0)}\n    edit(${text}): ${editors(i, half)}`).join('\n')}

procedure widen(id: ${table}.id, one: ${table}.${texts[0]})
  fails: "Failed to widen it."
  only: edits ${table} where { id }

  const found = read ${table} where { id } pick { ${texts.join(', ')} }
  if (found == Nothing) return NotFound

  save found with { ${each('one')} }
  return found pick { ${texts.join(', ')} }

${cases.map((missing) => `test "Without team ${missing}"
  const mia = new User { name: "Mia" }
  save mia
  const ana = new User { name: "Ana" }
  save ana
  const design = new Team { owner: mia.id, name: "Design" }
  save design
  const other = new Team { owner: mia.id, name: "Other" }
  save other
  save new TeamMember { team: design.id, user: ana.id, role: TeamRole.editor }
  const row = new ${table} { owner: mia.id, ${all.map(({ text, team }, i) => `${team}: ${i === missing ? 'other' : 'design'}.id, ${text}: "Old"`).join(', ')} }
  save row

  const answer = ana asks widen(row.id, "New")
  expect answer == ${missing < 0 ? `{ ${each('"Old"')} }` : missing < half ? 'NotFound' : 'Refused "You may not do this."'}
  expect read ${table} where { id: row.id } == row${missing < 0 ? ` with { ${each('"New"')} }` : ''}`).join('\n\n')}
`)
  const file = here('../build/wide.program')
  const made = roleplay('build', folder.pathname, file.pathname)
  assert.equal(made.status, 0, made.stdout.slice(0, 2000) + made.stderr.slice(0, 2000))
  assert.match(roleplay('test', folder.pathname).stdout, new RegExp(`\\n${cases.length} passed, 0 failed`))

  const app = startApp(engine(), built('wide'))
  const values = (value: string) => Object.fromEntries(texts.map((text) => [text, value]))
  const row = (missing: number): Record<string, Value> => ({ id: 1, owner: mia, ...Object.fromEntries(all.map(({ team }, i) => [team, i === missing ? 12 : design])), ...values('Old') })
  await put('Team', team)
  await put('Team', { id: 12, owner: mia })
  await put('TeamMember', editing)
  const unmake = await make(table, row(-1))
  try {
    for (const missing of cases) {
      await put(table, row(missing))
      const answer = await askApp(app, hooks, 'widen', ana, { id: 1, one: 'New' }, `${table} ${missing}`)
      assert.deepEqual(answer, missing < 0 ? { kind: 'Worked', fields: values('Old') } : missing < half ? notFound : refused, `without team ${missing}`)
      assert.deepEqual(await rows(table), [{ ...row(missing), ...values(missing < 0 ? 'New' : 'Old') }])
      await drop(table, 1)
    }
  } finally {
    await unmake()
  }
}

export const requests: readonly (readonly [says: string, holds: (place: Place) => Promise<void>])[] = [
  ['each person gets the answer that docs/tests.md gives them', async (place) => {
    const { world } = place
    await fill(world)
    const ask = asks(place).bookmark
    for (const [me, answer] of [[mia, worked], [ana, worked], [ben, refused], [cleo, refused], [dan, notFound], [nobody, signedOut]] as const) {
      await world.put('Bookmark', old)
      assert.deepEqual((await ask(me)).answer, answer, `person ${me}`)
      assert.equal(await titleOf(world), answer === worked ? 'New' : 'Old', `person ${me}`)
    }
  }],

  ['a bookmark that is not there is not found', async (place) => {
    await fill(place.world)
    assert.deepEqual((await asks(place).bookmark(mia, { id: 21 })).answer, notFound)
  }],

  ['only the title changes', async (place) => {
    await fill(place.world)
    const before = await state(place.world)
    await asks(place).bookmark(mia)
    assert.deepEqual((await state(place.world)).tables, { ...before.tables, Bookmark: [{ ...old, title: 'New' }] })
  }],

  ['an editor who loses the role between reading and saving changes nothing', async (place) => {
    const { world } = place
    const ask = asks(place).bookmark
    for (const meanwhile of [() => world.drop('TeamMember', 1), () => world.put('Bookmark', { ...old, team: null }), () => world.drop('Bookmark', article)]) {
      await fill(world)
      assert.deepEqual((await ask(ana, {}, { meanwhile })).answer, notFound, String(meanwhile))
      assert.notEqual(await titleOf(world), 'New', String(meanwhile))
    }
  }],

  ['an editor who becomes a reader meanwhile is refused', async (place) => {
    await fill(place.world)
    assert.deepEqual((await asks(place).bookmark(ana, {}, { meanwhile: () => place.world.put('TeamMember', member(1, ana, 'reader')) })).answer, refused)
    assert.equal(await titleOf(place.world), 'Old')
  }],

  ['a row replaced by another with the same id counts as changed', async (place) => {
    const { world } = place
    await fill(world)
    assert.deepEqual((await asks(place).bookmark(mia, {}, { meanwhile: () => world.put('Bookmark', { ...old, owner: dan }) })).answer, notFound)
    assert.equal(await titleOf(world), 'Old')
    assert.deepEqual(await world.requests(), [])
  }],

  ['an editor whose bookmark is replaced gets the address of the new one', async (place) => {
    await fill(place.world)
    const meanwhile = () => place.world.put('Bookmark', { ...old, owner: dan, url: 'https://b.example' })
    assert.deepEqual(await asks(place).bookmark(ana, {}, { meanwhile }), { answer: workedWith({ url: 'https://b.example' }), reads: 2, saves: [CHANGED, SAVED] })
  }],

  ['a team that is gone gives no right, before the read or after it', async (place) => {
    await fill(place.world)
    const ask = asks(place).bookmark
    assert.deepEqual(await ask(ana, {}, { meanwhile: () => place.world.drop('Team', design) }), { answer: notFound, reads: 2, saves: [CHANGED] })
    assert.deepEqual((await ask(ana)).answer, notFound)
    assert.equal(await titleOf(place.world), 'Old')
  }],

  ['a change that takes no right away is waited out', async (place) => {
    await fill(place.world)
    const ask = asks(place).bookmark
    assert.deepEqual(await ask(mia, {}, { meanwhile: () => place.world.put('Bookmark', { ...old, url: 'https://b.example' }) }), { answer: workedWith({ url: 'https://b.example' }), reads: 2, saves: [CHANGED, SAVED] })
    assert.equal(await titleOf(place.world), 'New')
  }],

  ['what only gives a right may change while the right still holds', async (place) => {
    const { world } = place
    const ask = asks(place).bookmark
    await world.put('Team', { id: 11, owner: cleo })
    await world.put('TeamMember', { ...member(3, ana, 'editor'), team: 11 })
    for (const meanwhile of [
      () => world.put('Team', { ...team, owner: dan }), async () => { await world.drop('TeamMember', 1); await world.put('TeamMember', member(9, ana, 'editor')) },
      () => world.put('Bookmark', { ...old, team: 11 }), () => world.put('Bookmark', { ...old, owner: ana, team: null }),
    ]) {
      await world.drop('TeamMember', 9)
      await fill(world)
      assert.deepEqual(await ask(ana, {}, { meanwhile }), { answer: worked, reads: 1, saves: [SAVED] }, String(meanwhile))
    }
  }],

  ['a new title in between is seen before it is replaced', async (place) => {
    await fill(place.world)
    assert.deepEqual(await asks(place).bookmark(ana, {}, { meanwhile: () => place.world.put('Bookmark', { ...old, title: 'Theirs' }) }), { answer: worked, reads: 2, saves: [CHANGED, SAVED] })
  }],

  ['after three tries it fails, and only a save that worked leaves its number', async (place) => {
    const { world } = place
    await fill(world)
    const ask = asks(place).bookmark
    const meanwhile = async () => { const now = await first(world, 'Bookmark'); await world.put('Bookmark', { ...now, url: `${now.url}!` }) }
    assert.deepEqual(await ask(mia, {}, { meanwhile, times: 2, request: 'works' }), { answer: workedWith({ url: `${url}!!` }), reads: 3, saves: [CHANGED, CHANGED, SAVED] })
    assert.deepEqual(await world.requests(), ['works'])
    await world.put('Bookmark', old)
    assert.deepEqual(await ask(mia, {}, { meanwhile, times: 3, request: 'fails' }), { answer: failed, reads: 3, saves: [CHANGED, CHANGED, CHANGED] })
    assert.equal(await titleOf(world), 'Old')
    assert.deepEqual(await world.requests(), ['works'])
  }],

  ['when the reply to a save gets lost, nobody says that it failed', async (place) => {
    await fill(place.world)
    assert.deepEqual(await asks(place).bookmark(mia, {}, { breaks: 'reply' }), { answer: { kind: 'NotKnown' }, reads: 1, saves: [UNKNOWN] })
    assert.equal(await titleOf(place.world), 'New')
  }],

  ['when the tool is away before a save is sent, it failed and nothing is written', async (place) => {
    await fill(place.world)
    const before = await state(place.world)
    for (const breaks of ['read', 'save'] as const) assert.deepEqual((await asks(place).bookmark(mia, {}, { breaks })).answer, failed, breaks)
    assert.deepEqual(await state(place.world), before)
  }],

  ['an id that JavaScript could take for its neighbor is turned away', async (place) => {
    const { world } = place
    await fill(world)
    const large = 9007199254740992
    await world.put('Bookmark', { ...old, id: large })
    const ask = asks(place).bookmark
    for (const [me, given] of [[mia, { id: large }], [large, {}], [mia, { id: -1 }], [mia, { id: 1.5 }]] as const) assert.deepEqual((await ask(me, given)).answer, failed, JSON.stringify([me, given]))
    assert.deepEqual((await world.rows('Bookmark')).map((row) => row.title), ['Old', 'Old'])
  }],

  ['an input of another type is turned away before anything is read', async (place) => {
    await fill(place.world)
    const ask = asks(place).bookmark
    for (const request of [null, 7]) assert.deepEqual(await ask(mia, {}, { request }), { answer: failed, reads: 0, saves: [] }, String(request))
    for (const newTitle of [123, null, ['New']]) assert.deepEqual(await ask(mia, { newTitle }), { answer: failed, reads: 0, saves: [] }, String(newTitle))
    assert.equal(await titleOf(place.world), 'Old')
  }],

  ['a request number writes once, and coming back it is only not known', async (place) => {
    await fill(place.world)
    const ask = asks(place).bookmark
    await ask(mia, {}, { request: 'same' })
    for (const newTitle of ['New', 'Newer']) assert.deepEqual((await ask(mia, { newTitle }, { request: 'same' })).answer, { kind: 'NotKnown' })
    assert.equal(await titleOf(place.world), 'New')
    assert.deepEqual(await place.world.requests(), ['same'])
  }],

  ['a request number that comes back is looked at only when it gets as far as saving', async (place) => {
    await fill(place.world)
    const ask = asks(place).bookmark
    await ask(ana, {}, { request: 'same' })
    await place.world.put('TeamMember', member(1, ana, 'reader'))
    assert.deepEqual(await ask(ana, {}, { request: 'same' }), { answer: refused, reads: 1, saves: [] })
    await place.world.drop('Bookmark', article)
    assert.deepEqual(await ask(ana, {}, { request: 'same' }), { answer: notFound, reads: 1, saves: [] })
  }],

  ['fifty requests at once each get their own answer', async (place) => {
    await fill(place.world)
    await place.world.drop('Bookmark', article)
    const all = Array.from({ length: 50 }, (_, n) => ({ me: [mia, ben, dan][n % 3], id: 100 + n, title: `New ${n}`, url: `https://${n}.example` }))
    for (const { id, url } of all) await place.world.put('Bookmark', { ...old, id, url })
    const ask = asks(place).bookmark
    const answers = await Promise.all(all.map(({ me, id, title }) => ask(me, { id, newTitle: title })))
    const rows = (await state(place.world)).tables.Bookmark
    all.forEach(({ me, id, title, url }, n) => {
      assert.deepEqual(answers[n].answer, me === mia ? { kind: 'Worked', fields: { id, title, url } } : me === ben ? refused : notFound, `request ${n}`)
      assert.deepEqual(rows[n], { ...old, id, url, title: me === mia ? title : 'Old' }, `row ${n}`)
    })
  }],

  ['a visitor is told to sign in before anything is read', async (place) => {
    await fill(place.world)
    for (const id of [article, 21]) assert.deepEqual(await asks(place).bookmark(nobody, { id }), { answer: signedOut, reads: 0, saves: [] })
  }],

  ['who owns another team has no right through this one', async (place) => {
    await fill(place.world)
    await place.world.put('Team', { id: 11, owner: dan })
    const ask = asks(place).bookmark
    assert.deepEqual((await ask(dan)).answer, notFound)
    assert.deepEqual((await ask(cleo)).answer, refused)
  }],

  // updateNote has two fields to save.
  ['the owner changes both fields of a note, and nobody else does', async (place) => {
    for (const [me, answer] of [[mia, { kind: 'Worked', fields: { id: note, title: 'New', body: '' } }], [dan, notFound], [nobody, signedOut]] as const) {
      await place.world.put('Note', longNote)
      assert.deepEqual((await asks({ ...place }).note(me, {}, { request: `both ${me}` })).answer, answer, `person ${me}`)
      assert.deepEqual(await first(place.world, 'Note'), me === mia ? { ...longNote, title: 'New', body: '' } : longNote)
    }
  }],

  ['a note whose other field changed meanwhile is read again', async (place) => {
    await place.world.put('Note', longNote)
    assert.deepEqual(await asks(place).note(mia, {}, { meanwhile: () => place.world.put('Note', { ...longNote, body: 'Longer' }) }), { answer: { kind: 'Worked', fields: { id: note, title: 'New', body: '' } }, reads: 2, saves: [CHANGED, SAVED] })
  }],

  ['a text keeps to the limits of its type, counted in characters', async (place) => {
    const ask = asks(place).note
    for (const [newTitle, kind] of [['', 'Failed'], ['x'.repeat(256), 'Worked'], ['x'.repeat(257), 'Failed'], ['\u{1F600}'.repeat(256), 'Worked']]) {
      await place.world.put('Note', longNote)
      assert.equal((await ask(mia, { newTitle })).answer.kind, kind, `${[...newTitle].length} characters`)
    }
  }],

  // updateDraft gives back the title that was there before, and its writer may change a title only when they may read it too.
  ['a draft is changed by whoever may both read and change it, and the old title comes back', async (place) => {
    const ask = asks(place).draft
    for (const [reviewer, writer, me, answer] of [
      [ben, ben, mia, { kind: 'Worked', fields: { title: 'Old' } }], [dan, dan, dan, { kind: 'Worked', fields: { title: 'Old' } }], [ben, dan, dan, notFound], [ben, dan, ben, refused],
    ] as const) {
      await place.world.put('Draft', { ...oldDraft, reviewer, writer })
      assert.deepEqual((await ask(me)).answer, answer, `person ${me}`)
      assert.equal(await titleOf(place.world, 'Draft'), answer.kind === 'Worked' ? 'New' : 'Old', `person ${me}`)
    }
  }],

  ['who may no longer read the row saves nothing, also when they may still change it', async (place) => {
    const mine = { ...oldDraft, reviewer: dan, writer: dan }
    await place.world.put('Draft', mine)
    assert.deepEqual(await asks(place).draft(dan, 'updateDraft', {}, { meanwhile: () => place.world.put('Draft', { ...mine, reviewer: null }) }), { answer: notFound, reads: 2, saves: [CHANGED] })
    assert.equal(await titleOf(place.world, 'Draft'), 'Old')
  }],

  ['a field that was not read can change in between, and whoever may change it still replaces it', async (place) => {
    await place.world.put('Draft', { ...oldDraft, writer: ben })
    const came = await asks(place).draft(mia, 'setsUnseen', { one: 'One' }, { meanwhile: () => place.world.put('Draft', { ...oldDraft, writer: ben, mark: 'Theirs' }) })
    assert.deepEqual(came, { answer: { kind: 'Worked', fields: { title: 'Old' } }, reads: 1, saves: [SAVED] })
    assert.equal((await first(place.world, 'Draft')).mark, 'One')
  }],

  ['a change from small to capital letters in between is noticed', async (place) => {
    await place.world.put('Draft', oldDraft)
    assert.deepEqual(await asks(place).draft(mia, 'updateDraft', {}, { meanwhile: () => place.world.put('Draft', { ...oldDraft, title: 'OLD' }) }), { answer: { kind: 'Worked', fields: { title: 'OLD' } }, reads: 2, saves: [CHANGED, SAVED] })
  }],

  ['a stored value of a wrong type never comes out, and only who may read the row learns of it', async (place) => {
    const ask = asks(place).draft
    for (const wrong of [{ title: '' }, { title: 'x'.repeat(257) }, { reviewer: 'mia' }, { reviewer: -1 }, { reviewer: 1.5 }]) {
      await place.world.put('Draft', { ...oldDraft, reviewer: dan, writer: dan, ...wrong })
      for (const [me, answer] of [[nobody, signedOut], [mia, { kind: 'Failed', says: 'Failed to read the draft.' }], [ben, notFound]] as const) assert.deepEqual((await ask(me, 'readDraft')).answer, answer, JSON.stringify(wrong))
    }
  }],

  ['who may read a wrong value and not change it is refused, and who may change it learns that it failed', async (place) => {
    await place.world.put('Draft', { ...oldDraft, reviewer: ben, writer: dan, title: '' })
    for (const [me, answer] of [[nobody, signedOut], [dan, notFound], [ben, refused], [mia, { kind: 'Failed', says: 'Failed to save the draft.' }]] as const) {
      assert.deepEqual(await asks(place).draft(me), { answer, reads: me === nobody ? 0 : 1, saves: [] })
      assert.equal(await titleOf(place.world, 'Draft'), '')
    }
  }],

  ['the runner and the engine agree on bookmarks, whoever owns, belongs and asks', async (place) => {
    const { world } = place
    const ask = asks(place).bookmark
    const shared: Shared[] = []
    for (const me of [ana, nobody]) for (const owner of [mia, ana]) for (const boss of [null, mia, ana]) for (const role of ['none', 'reader', 'editor']) for (const there of [true, false]) {
      if (boss === null && role !== 'none') continue
      for (const [table, id] of [['Bookmark', article], ['TeamMember', 1], ['Team', design]] as const) await world.drop(table, id)
      const rows = [...person('mia'), ...person('ana')]
      if (boss !== null) {
        await world.put('Team', { id: design, owner: boss })
        rows.push(`const design = new Team { owner: ${people.get(boss)}.id, name: "Design" }`, 'save design')
      }
      if (role !== 'none') {
        await world.put('TeamMember', member(1, ana, role))
        rows.push(`save new TeamMember { team: design.id, user: ana.id, role: TeamRole.${role} }`)
      }
      rows.push(`const row = new Bookmark { owner: ${people.get(owner)}.id, ${boss === null ? '' : 'team: design.id, '}url: "https://a.example", title: "Old" }`, 'save row')
      if (there) await world.put('Bookmark', { ...old, owner, team: boss === null ? null : design })
      else rows.push('remove row')
      const { tables } = await state(world)
      const came = (await ask(me)).answer
      const now = (await state(world)).tables
      // All but the title is as it was, and the runner is asked for that title.
      const title = now.Bookmark[0]?.title
      assert.deepEqual(now, { ...tables, Bookmark: tables.Bookmark.map((row) => ({ ...row, title })) })
      shared.push({
        title: `Case ${shared.length + 1}`, id: article, rows, asker: people.get(me)!, asks: 'updateBookmark(row.id, "New")', came,
        holds: [there ? `expect read Bookmark where { id: row.id } == row with { title: ${literal(title)} }` : 'expect read Bookmark where { id: row.id } == Nothing'],
      })
    }
    assert.equal(shared.length, 56)
    agree('bookmarks', shared)
  }],

  ['the runner and the engine agree on drafts, whoever owns, reads, writes and asks', async (place) => {
    const ask = asks(place).draft
    const shared: Shared[] = []
    for (const me of [ana, nobody]) for (const owner of [mia, ana]) for (const reviewer of [null, mia, ana]) for (const writer of [null, mia, ana]) {
      const row = { ...oldDraft, owner, reviewer, writer }
      await place.world.put('Draft', row)
      const came = (await ask(me)).answer
      const { title, ...rest } = await first(place.world, 'Draft')
      assert.deepEqual({ ...rest, title: 'Old' }, row)
      shared.push({
        title: `Case ${shared.length + 1}`, id: draft,
        rows: [...person('mia'), ...person('ana'), `const row = new Draft { owner: ${people.get(owner)}.id, ${reviewer === null ? '' : `reviewer: ${people.get(reviewer)}.id, `}${writer === null ? '' : `writer: ${people.get(writer)}.id, `}title: "Old" }`, 'save row'],
        asker: people.get(me)!, asks: 'updateDraft(row.id, "New")', came, holds: [`expect read Draft where { id: row.id } == row with { title: ${literal(title)} }`],
      })
    }
    assert.equal(shared.length, 36)
    agree('drafts', shared)
  }],

  ['the runner and the engine agree on notes, with both fields and every kind of text', async (place) => {
    const ask = asks(place).note
    const shared: Shared[] = []
    for (const me of [mia, ana, nobody]) for (const [title, body] of [['New', ''], ['Old', 'Long'], ['\u{1F600} é', 'two\u00a0words'], ['x'.repeat(256), 'y']]) {
      await place.world.put('Note', longNote)
      const came = (await ask(me, { newTitle: title, newBody: body })).answer
      const now = await first(place.world, 'Note')
      assert.equal(now.owner, mia)
      shared.push({
        title: `Case ${shared.length + 1}`, id: note, rows: [...person('mia'), ...person('ana'), 'const row = new Note { owner: mia.id, title: "Old", body: "Long" }', 'save row'],
        asker: people.get(me)!, asks: `updateNote(row.id, ${literal(title)}, ${literal(body)})`, came, holds: [`expect read Note where { id: row.id } == row with { title: ${literal(now.title)}, body: ${literal(now.body)} }`],
      })
    }
    agree('notes', shared)
  }],

  ['the runner and the engine agree on a procedure that only reads', async (place) => {
    const ask = asks(place).draft
    const shared: Shared[] = []
    for (const me of [ana, nobody]) for (const owner of [mia, ana]) for (const reviewer of [null, mia, ana]) for (const there of [true, false]) {
      const rows = [...person('mia'), ...person('ana'), `const row = new Draft { owner: ${people.get(owner)}.id, ${reviewer === null ? '' : `reviewer: ${people.get(reviewer)}.id, `}writer: ana.id, title: "Old" }`, 'save row']
      await place.world.put('Draft', { ...oldDraft, owner, reviewer, writer: ana })
      if (!there) { await place.world.drop('Draft', draft); rows.push('remove row') }
      const before = await state(place.world)
      const came = await ask(me, 'readDraft')
      assert.deepEqual(came.saves, [])
      assert.deepEqual(await state(place.world), before)
      shared.push({ title: `Case ${shared.length + 1}`, id: draft, rows, asker: people.get(me)!, asks: 'readDraft(row.id)', came: came.answer, holds: [`expect read Draft where { id: row.id } == ${there ? 'row' : 'Nothing'}`] })
    }
    assert.equal(shared.filter(({ came }) => came.kind === 'Worked').length, 4)
    assert.deepEqual(await place.world.requests(), [])
    agree('drafts', shared)
  }],

  ['the runner and the engine agree on forms that no app needs', async (place) => {
    const ask = asks(place).draft
    const shared: Shared[] = []
    const answers = {
      setsTwoRows: [{ kind: 'Worked', fields: { title: 'Two' } }, 'One'], setsAndForgets: [{ kind: 'Worked', fields: { title: 'One' } }, 'Old'], savesAndHides: [notFound, 'One'],
      givesTheId: [{ kind: 'Worked', fields: { id: draft } }, 'Old'], givesTheKind: [{ kind: 'Worked', fields: { kind: 'Odd' } }, 'Old'], setsUnseen: [{ kind: 'Worked', fields: { title: 'Old' } }, 'Old'], neverLooks: [notFound, 'Old'],
    } as const
    for (const [procedure, [answer, title]] of Object.entries(answers)) for (const me of [mia, ana, nobody]) {
      await place.world.put('Draft', { ...oldDraft, writer: mia, kind: 'Odd' })
      const came = (await ask(me, procedure, { one: 'One' })).answer
      assert.deepEqual(came, me === mia ? answer : me === ana ? notFound : signedOut, procedure)
      const now = await first(place.world, 'Draft')
      assert.equal(now.title, me === mia ? title : 'Old', procedure)
      assert.equal(now.mark, me === mia && procedure === 'setsUnseen' ? 'One' : null)
      shared.push({
        title: `Case ${shared.length + 1}`, id: draft, rows: [...person('mia'), ...person('ana'), 'const row = new Draft { owner: mia.id, writer: mia.id, title: "Old", kind: "Odd" }', 'save row'],
        asker: people.get(me)!, asks: procedure === 'neverLooks' ? 'neverLooks("One", row.id, "Two")' : `${procedure}(row.id, "One", "Two")`, came,
        holds: [`expect read Draft where { id: row.id } == row with { title: ${literal(now.title)}, mark: ${now.mark === null ? 'Nothing' : literal(now.mark)} }`],
      })
    }
    agree('forms', shared)
  }],

  ['a save as wide as the check allows goes through, with the longest names, in the runner and the engine', async ({ world }) => {
    await wide(world, `W${'x'.repeat(63)}`, 32, (start, i) => `${start}${'x'.repeat(61)}${String(i).padStart(2, '0')}`)
  }],
]

// That a wrong id, answer or row is noticed when both are compared. It needs no tool.
export const comparesRightly = () => {
  const right: Shared = { title: 'Case', id: article, rows: [...person('mia'), 'const row = new Bookmark { owner: mia.id, url: "https://a.example", title: "Old" }', 'save row'], asker: 'mia', asks: 'updateBookmark(row.id, "New")', came: worked as Answer, holds: ['expect read Bookmark where { id: row.id } == row with { title: "New" }'] }
  agree('bookmarks', [right])
  const fails = { asks: 'updateBookmark(row.id, "")', came: failed as Answer, holds: ['expect read Bookmark where { id: row.id } == row'] }
  // No test in roleplay can hold a text that is too short, so no failure goes through the runner. Its text is compared all the same.
  const source = written(readFileSync(here('../../testdata/engine/bookmarks/bookmarks.roleplay'), 'utf8'))
  assert.ok(source({ ...right, ...fails }).includes('expect answer == Failed'))
  assert.throws(() => source({ ...right, ...fails, came: { kind: 'Failed', says: 'Failed to read the bookmark.' } }), assert.AssertionError)
  for (const wrong of [{ came: workedWith({ id: 21 }) as Answer }, { came: workedWith({ title: 'Old' }) as Answer }, { came: notFound as Answer }, { holds: ['expect read Bookmark where { id: row.id } == row'] }]) {
    assert.throws(() => agree('bookmarks', [{ ...right, ...wrong }]), assert.AssertionError, JSON.stringify(wrong))
  }
}
