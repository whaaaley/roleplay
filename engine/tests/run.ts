// Runs four programs in the engine, in Cloudflare's own runtime on this computer, with its local D1, and holds each tool to the promises of the hooks.
// Miniflare comes from the project that MINIFLARE_FROM names. Ends with 0 when all hold.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { cpSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { createRequire, stripTypeScriptTypes } from 'node:module'
import { after, before, beforeEach, test } from 'node:test'
import { d1 } from '../hooks/database.ts'
import { readFile } from '../hooks/file.ts'
import { ask as askApp, start as startApp } from '../hooks/drive.ts'
import type { Value } from '../hooks/interface.ts'
import { broken, stepped } from './broken.ts'
import { faults, memory } from './memory.ts'
import { promises, type World } from './promises.ts'

const here = (path: string) => new URL(path, import.meta.url)
const from = process.env.MINIFLARE_FROM
assert(from, 'MINIFLARE_FROM names no project')
const { Miniflare, convertV4MiniflareOptions } = createRequire(`${from}/`)('miniflare')

const script = (path: string) => ({ type: 'ESModule', path, contents: stripTypeScriptTypes(readFileSync(here(`../${path}`), 'utf8')) })
const mf = new Miniflare(convertV4MiniflareOptions({
  modules: [
    script('tests/worker.ts'),
    script('tests/broken.ts'),
    script('hooks/drive.ts'),
    script('hooks/database.ts'),
    script('hooks/interface.ts'),
    script('hooks/file.ts'),
    { type: 'CompiledWasm', path: 'tests/engine.wasm', contents: readFileSync(here('../build/engine.wasm')) },
    { type: 'Data', path: 'tests/bookmarks.program', contents: readFileSync(here('../build/bookmarks.program')) },
    { type: 'Data', path: 'tests/drafts.program', contents: readFileSync(here('../build/drafts.program')) },
    { type: 'Data', path: 'tests/forms.program', contents: readFileSync(here('../build/forms.program')) },
    { type: 'Data', path: 'tests/notes.program', contents: readFileSync(here('../build/notes.program')) },
  ],
  compatibilityDate: '2026-12-01',
  // Or it asks Cloudflare where this computer is, and keeps the answer in a file.
  cf: false,
  d1Databases: ['DB'],
}))

const [mia, ana, ben, cleo, dan, nobody] = [1, 2, 3, 4, 5, 0]
const design = 10
const article = 20
let db: D1Database
let number = 0

const lines = (sql: string) => sql.split(';').map((line) => line.trim()).filter((line) => line !== '')
const run = async (sql: string) => { for (const line of lines(sql)) await db.prepare(line).run() }
const stored = async () => JSON.stringify(await Promise.all(['team', 'teamMember', 'bookmark'].map(async (table) => (await db.prepare(`SELECT * FROM ${table} ORDER BY id`).all()).results)))
const title = async () => (await db.prepare('SELECT title FROM bookmark WHERE id = ?').bind(article).first<{ title: string }>())?.title
const requests = async () => (await db.prepare('SELECT number FROM request ORDER BY number').all<{ number: string }>()).results.map((row) => row.number)
type Came = { answer: { kind: string }; reads: number; saves: number[] }
const trace = async (me: number, more: Record<string, unknown> = {}): Promise<Came> => {
  const body = JSON.stringify({ me, id: article, title: 'New', request: `r${++number}`, ...more })
  const response = await mf.dispatchFetch('http://localhost', { method: 'POST', body })
  assert.equal(response.status, 200, await response.clone().text())
  return response.json()
}
const ask = async (me: number, more: Record<string, unknown> = {}) => (await trace(me, more)).answer
const [saved, changed, unknown] = [0, 1, 2]

before(async () => {
  db = await mf.getD1Database('DB')
  await run(readFileSync(here('./schema.sql'), 'utf8'))
})
after(() => mf.dispose())
const start = () => run(`
  DELETE FROM bookmark; DELETE FROM teamMember; DELETE FROM team; DELETE FROM request;
  INSERT INTO team (id, owner) VALUES (${design}, ${cleo});
  INSERT INTO teamMember (id, team, user, role) VALUES (1, ${design}, ${ana}, 'editor'), (2, ${design}, ${ben}, 'reader');
  INSERT INTO bookmark (id, owner, team, url, title) VALUES (${article}, ${mia}, ${design}, 'https://a.example', 'Old')`)
beforeEach(start)

// The text behind `fails` of updateBookmark.
const failed = { kind: 'Failed', says: 'Failed to save the bookmark.' }
const refused = { kind: 'Refused', says: 'You may not do this.' }
const worked = { kind: 'Worked', fields: { id: article, title: 'New', url: 'https://a.example' } }
const workedWith = (more: Record<string, unknown>) => ({ ...worked, fields: { ...worked.fields, ...more } })

test('each person gets the answer that docs/tests.md gives them', async () => {
  for (const [me, answer] of [[mia, worked], [ana, worked], [ben, refused], [cleo, refused], [dan, { kind: 'NotFound' }], [nobody, { kind: 'SignedOut' }]] as const) {
    await run(`UPDATE bookmark SET title = 'Old'`)
    assert.deepEqual(await ask(me), answer, `person ${me}`)
    assert.equal(await title(), answer === worked ? 'New' : 'Old', `person ${me}`)
  }
})

test('a bookmark that is not there is not found', async () => {
  assert.deepEqual(await ask(mia, { id: 21 }), { kind: 'NotFound' })
})

test('only the title changes', async () => {
  const before = JSON.parse(await stored())
  await ask(mia)
  before[2][0].title = 'New'
  assert.deepEqual(JSON.parse(await stored()), before)
})

test('an editor who loses the role between reading and saving changes nothing', async () => {
  for (const meanwhile of [`DELETE FROM teamMember WHERE id = 1`, `UPDATE bookmark SET team = NULL`, `DELETE FROM bookmark`]) {
    await run(`DELETE FROM bookmark; INSERT INTO bookmark (id, owner, team, url, title) VALUES (${article}, ${mia}, ${design}, 'https://a.example', 'Old')`)
    await run(`DELETE FROM teamMember WHERE id = 1; INSERT INTO teamMember (id, team, user, role) VALUES (1, ${design}, ${ana}, 'editor')`)
    assert.deepEqual(await ask(ana, { meanwhile }), { kind: 'NotFound' }, meanwhile)
    assert.notEqual(await title(), 'New', meanwhile)
  }
})

test('an editor who becomes a reader meanwhile is refused', async () => {
  assert.deepEqual(await ask(ana, { meanwhile: `UPDATE teamMember SET role = 'reader' WHERE id = 1` }), refused)
  assert.equal(await title(), 'Old')
})

test('a row replaced by another with the same id counts as changed', async () => {
  assert.deepEqual(await ask(ana, { meanwhile: `INSERT OR REPLACE INTO teamMember (id, team, user, role) VALUES (1, ${design}, ${ana}, 'reader')` }), refused)
  assert.deepEqual(await ask(mia, { meanwhile: `INSERT OR REPLACE INTO bookmark (id, owner, team, url, title) VALUES (${article}, ${dan}, ${design}, 'https://a.example', 'Old')` }), { kind: 'NotFound' })
  assert.equal(await title(), 'Old')
  assert.deepEqual(await requests(), [])
})

test('an editor whose bookmark is replaced gets the address of the new one', async () => {
  const meanwhile = `INSERT OR REPLACE INTO bookmark (id, owner, team, url, title) VALUES (${article}, ${dan}, ${design}, 'https://b.example', 'Old')`
  await run(`UPDATE teamMember SET role = 'editor'`)
  assert.deepEqual(await trace(ana, { meanwhile }), { answer: workedWith({ url: 'https://b.example' }), reads: 2, saves: [changed, saved] })
})

test('a team that is gone gives no right, before the read or after it', async () => {
  const meanwhile = `DELETE FROM team`
  assert.deepEqual(await trace(ana, { meanwhile }), { answer: { kind: 'NotFound' }, reads: 2, saves: [changed] })
  assert.deepEqual(await ask(ana), { kind: 'NotFound' })
  assert.equal(await title(), 'Old')
})

test('a change that takes no right away is waited out', async () => {
  assert.deepEqual(await trace(mia, { meanwhile: `UPDATE bookmark SET url = 'https://b.example'` }), { answer: workedWith({ url: 'https://b.example' }), reads: 2, saves: [changed, saved] })
  assert.equal(await title(), 'New')
})

test('what only gives a right may change while the right still holds', async () => {
  await run(`INSERT INTO team (id, owner) VALUES (11, ${cleo}); INSERT INTO teamMember (id, team, user, role) VALUES (3, 11, ${ana}, 'editor')`)
  for (const meanwhile of [`UPDATE team SET owner = owner + 1`, `INSERT OR REPLACE INTO teamMember (id, team, user, role) VALUES (9, ${design}, ${ana}, 'editor')`, `UPDATE bookmark SET team = 11`, `UPDATE bookmark SET owner = ${ana}, team = NULL`]) {
    assert.deepEqual(await trace(ana, { meanwhile, times: 3 }), { answer: worked, reads: 1, saves: [saved] }, meanwhile)
    await run(`UPDATE bookmark SET title = 'Old'`)
  }
})

test('a new title in between is seen before it is replaced', async () => {
  assert.deepEqual(await trace(ana, { meanwhile: `UPDATE bookmark SET title = 'Theirs'` }), { answer: worked, reads: 2, saves: [changed, saved] })
})

test('after three tries it fails, and only a save that worked leaves its number', async () => {
  const meanwhile = `UPDATE bookmark SET url = url || '!'`
  assert.deepEqual(await trace(mia, { meanwhile, times: 2, request: 'works' }), { answer: workedWith({ url: 'https://a.example!!' }), reads: 3, saves: [changed, changed, saved] })
  assert.deepEqual(await requests(), ['works'])
  await run(`UPDATE bookmark SET title = 'Old'`)
  assert.deepEqual(await trace(mia, { meanwhile, times: 3, request: 'fails' }), { answer: failed, reads: 3, saves: [changed, changed, changed] })
  assert.equal(await title(), 'Old')
  assert.deepEqual(await requests(), ['works'])
})

test('when the reply to a save gets lost, nobody says that it failed', async () => {
  assert.deepEqual(await trace(mia, { breaks: 'reply' }), { answer: { kind: 'NotKnown' }, reads: 1, saves: [unknown] })
  assert.equal(await title(), 'New')
})

test('when the database is away before a save is sent, it failed and nothing is written', async () => {
  const before = await stored()
  for (const breaks of ['read', 'save']) assert.deepEqual(await ask(mia, { breaks }), failed, breaks)
  assert.equal(await stored(), before)
  assert.deepEqual(await requests(), [])
})

test('an id that JavaScript could take for its neighbor is turned away', async () => {
  const large = '9007199254740992'
  await run(`INSERT INTO bookmark (id, owner, url, title) VALUES (${large}, ${mia}, 'https://c.example', 'Old')`)
  for (const more of [{ id: 9007199254740992 }, { me: 9007199254740992 }, { id: -1 }, { id: 1.5 }]) assert.deepEqual(await ask(mia, more), failed, JSON.stringify(more))
  assert.deepEqual((await db.prepare(`SELECT title FROM bookmark`).all<{ title: string }>()).results.map((row) => row.title), ['Old', 'Old'])

  // Stored ones that large never reach JavaScript as an id. They give nobody else a right, and take none from an editor.
  await run(`UPDATE bookmark SET owner = 9007199254740993 WHERE id = ${article}`)
  assert.deepEqual(await ask(dan), { kind: 'NotFound' })
  assert.deepEqual(await ask(ana), worked)
})

test('a stored text of another type fails for who may save it, and nobody else learns of it', async () => {
  for (const change of [`UPDATE bookmark SET url = x'00'`, `UPDATE bookmark SET title = x'00'`]) {
    await start()
    await run(change)
    const before = await stored()
    for (const me of [mia, ana]) assert.deepEqual(await trace(me), { answer: failed, reads: 1, saves: [] }, change)
    assert.deepEqual(await ask(ben), refused)
    for (const me of [dan, nobody]) assert.deepEqual(await trace(me), await trace(me, { id: 21 }), `${change} for ${me}`)
    assert.equal(await stored(), before, change)
    assert.deepEqual(await requests(), [], change)
  }
})

test('a stored id or role of another type gives nobody a right', async () => {
  for (const [change, me] of [
    [`UPDATE bookmark SET owner = '0x1', team = NULL`, mia], [`UPDATE bookmark SET team = '0xa'`, ana], [`UPDATE team SET owner = '0x4'`, cleo], [`UPDATE teamMember SET role = x'00'`, ana],
  ] as const) {
    await start()
    await run(change)
    const before = await stored()
    assert.deepEqual(await trace(me), { answer: { kind: 'NotFound' }, reads: 1, saves: [] }, change)
    assert.equal(await stored(), before, change)
  }
})

test('an input of another type is turned away before anything is read', async () => {
  for (const request of [null, 7]) assert.deepEqual(await trace(mia, { request }), { answer: failed, reads: 0, saves: [] }, String(request))
  for (const title of [123, null, ['New']]) assert.deepEqual(await trace(mia, { title }), { answer: failed, reads: 0, saves: [] }, String(title))
  assert.equal(await title(), 'Old')
})

test('a request number writes once, and coming back it is only not known', async () => {
  await ask(mia, { request: 'same' })
  for (const more of [{ title: 'New' }, { title: 'Newer' }]) assert.deepEqual(await ask(mia, { request: 'same', ...more }), { kind: 'NotKnown' })
  assert.equal(await title(), 'New')
  assert.deepEqual(await requests(), ['same'])
})

test('a request number that comes back is looked at only when it gets as far as saving', async () => {
  await ask(ana, { request: 'same' })
  await run(`UPDATE teamMember SET role = 'reader'`)
  assert.deepEqual(await trace(ana, { request: 'same' }), { answer: refused, reads: 1, saves: [] })
  await run(`DELETE FROM bookmark`)
  assert.deepEqual(await trace(ana, { request: 'same' }), { answer: { kind: 'NotFound' }, reads: 1, saves: [] })
})

test('fifty requests at once each get their own answer', async () => {
  const all = Array.from({ length: 50 }, (_, n) => ({ me: [mia, ben, dan][n % 3], id: 100 + n, title: `New ${n}`, url: `https://${n}.example` }))
  for (const { id, url } of all) await run(`INSERT INTO bookmark (id, owner, team, url, title) VALUES (${id}, ${mia}, ${design}, '${url}', 'Old')`)
  const answers = await Promise.all(all.map(({ me, id, title }) => ask(me, { id, title })))
  const rows = (await db.prepare('SELECT id, owner, team, url, title FROM bookmark WHERE id >= 100 ORDER BY id').all()).results
  all.forEach(({ me, id, title, url }, n) => {
    assert.deepEqual(answers[n], me === mia ? { kind: 'Worked', fields: { id, title, url } } : me === ben ? refused : { kind: 'NotFound' }, `request ${n}`)
    assert.deepEqual(rows[n], { id, owner: mia, team: design, url, title: me === mia ? title : 'Old' }, `row ${n}`)
  })
})

// The promises of the interface, held by D1 and by the rows in memory. A tool with a fault has to fail at least one.
const program = (name: string) => readFile(new Uint8Array(readFileSync(here(`../build/${name}.program`))).buffer)
const files = { bookmarks: program('bookmarks'), drafts: program('drafts'), notes: program('notes') }
const called = (table: string) => table.charAt(0).toLowerCase() + table.slice(1)
const inD1 = async (): Promise<World> => {
  await run('DELETE FROM bookmark; DELETE FROM teamMember; DELETE FROM team; DELETE FROM draft; DELETE FROM note; DELETE FROM request')
  return {
    hooks: d1(db),
    broken: (when) => d1(broken(db, when)),
    // Behind the look at the tables, behind the number, and behind the fields.
    halfway: [1, 2, 3].map((behind) => d1(broken(db, { behind }))),
    stepped: (step) => d1(stepped(db, step)),
    // D1 takes a batch as one, so nobody ever waits for one that is half sent.
    blocked: () => new Promise(() => {}),
    patience: 10_000,
    put: async (table, row) => { await db.prepare(`INSERT OR REPLACE INTO ${called(table)} (${Object.keys(row).join(', ')}) VALUES (${Object.keys(row).map(() => '?').join(', ')})`).bind(...Object.values(row)).run() },
    drop: async (table, id) => { await db.prepare(`DELETE FROM ${called(table)} WHERE id = ?`).bind(id).run() },
    rows: async (table) => (await db.prepare(`SELECT * FROM ${called(table)}`).all<Record<string, Value>>()).results.map((row) => ({ ...row })),
    requests,
  }
}
for (const [says, holds] of promises) {
  test(`D1: ${says}`, async () => holds(await inD1(), files))
  test(`in memory: ${says}`, () => holds(memory(), files))
}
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

// What follows is about updateNote, a program with two fields to save, in the same engine.
const note = 30
const noteRow = () => db.prepare('SELECT * FROM note').first()
const startNote = () => run(`DELETE FROM note; INSERT INTO note (id, owner, title, body) VALUES (${note}, ${mia}, 'Old', 'Long')`)
const askNote = (me: number, more: Record<string, unknown> = {}) => trace(me, { procedure: 'updateNote', id: note, body: '', ...more })

test('the owner changes both fields of a note, and nobody else does', async () => {
  for (const [me, answer] of [[mia, { kind: 'Worked', fields: { id: note, title: 'New', body: '' } }], [dan, { kind: 'NotFound' }], [nobody, { kind: 'SignedOut' }]] as const) {
    await startNote()
    assert.deepEqual((await askNote(me)).answer, answer, `person ${me}`)
    assert.deepEqual(await noteRow(), { id: note, owner: mia, title: me === mia ? 'New' : 'Old', body: me === mia ? '' : 'Long' })
  }
})

test('a note whose other field changed meanwhile is read again', async () => {
  await startNote()
  assert.deepEqual(await askNote(mia, { meanwhile: `UPDATE note SET body = 'Longer'` }), { answer: { kind: 'Worked', fields: { id: note, title: 'New', body: '' } }, reads: 2, saves: [changed, saved] })
})

test('a visitor is told to sign in before anything is read', async () => {
  for (const id of [article, 21]) assert.deepEqual(await trace(nobody, { id }), { answer: { kind: 'SignedOut' }, reads: 0, saves: [] })
})

test('a text keeps to the limits of its type, counted in characters', async () => {
  for (const [title, kind] of [['', 'Failed'], ['x'.repeat(256), 'Worked'], ['x'.repeat(257), 'Failed'], ['\u{1F600}'.repeat(256), 'Worked']]) {
    await startNote()
    assert.equal((await askNote(mia, { title })).answer.kind, kind, `${[...title].length} characters`)
  }
})

test('who owns another team has no right through this one', async () => {
  await run(`INSERT INTO team (id, owner) VALUES (11, ${dan})`)
  assert.deepEqual(await ask(dan), { kind: 'NotFound' })
  assert.deepEqual(await ask(cleo), refused)
})

// updateDraft gives back the title that was there before, and its writer may change a title only when they may read it too.
const draft = 40
const startDraft = (reviewer: number, writer: number) => run(`DELETE FROM draft; INSERT INTO draft (id, owner, reviewer, writer, title) VALUES (${draft}, ${mia}, ${reviewer}, ${writer}, 'Old')`)
const askDraft = (me: number, more: Record<string, unknown> = {}) => trace(me, { procedure: 'updateDraft', id: draft, ...more })
const draftTitle = async () => (await db.prepare('SELECT title FROM draft').first<{ title: string }>())?.title

test('a draft is changed by whoever may both read and change it, and the old title comes back', async () => {
  for (const [reviewer, writer, me, answer] of [
    [ben, ben, mia, { kind: 'Worked', fields: { title: 'Old' } }], [dan, dan, dan, { kind: 'Worked', fields: { title: 'Old' } }], [ben, dan, dan, { kind: 'NotFound' }], [ben, dan, ben, refused],
  ] as const) {
    await startDraft(reviewer, writer)
    assert.deepEqual((await askDraft(me)).answer, answer, `person ${me}`)
    assert.equal(await draftTitle(), answer.kind === 'Worked' ? 'New' : 'Old', `person ${me}`)
  }
})

test('who may no longer read the row saves nothing, also when they may still change it', async () => {
  await startDraft(dan, dan)
  assert.deepEqual(await askDraft(dan, { meanwhile: 'UPDATE draft SET reviewer = NULL' }), { answer: { kind: 'NotFound' }, reads: 2, saves: [changed] })
  assert.equal(await draftTitle(), 'Old')
})

test('what is changed in the file after the start changes nothing in the engine', async () => {
  const bytes = new Uint8Array(readFileSync(here('../build/bookmarks.program'))).buffer
  const app = startApp(new WebAssembly.Module(readFileSync(here('../build/engine.wasm'))), bytes)
  const sets: unknown[] = []
  const hooks = { read: async () => ({ there: true, facts: 1, row: [article, 'Old', 'https://a.example'] }), save: async (...given: unknown[]) => { sets.push(given[4]); return saved } }
  const asks = () => askApp(app, hooks, 'updateBookmark', mia, { id: article, newTitle: 'New' }, 'r')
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

// The same requests go through the runner. What the engine answered and left behind is written as tests in roleplay, and the runner has to pass them all.
type Shared = { title: string; id: number; rows: string[]; asker: string; asks: string; came: Record<string, unknown>; holds: string[] }
// The runner gives its rows other ids, so each id that came back is held against the one it has to be before it gets its name in the test.
const field = (name: string, value: unknown, id: number): string => {
  if (name === 'id') { assert.equal(value, id, 'the engine gave another id'); return 'row.id' }
  if (name === 'reviewer') return value === null ? 'Nothing' : `${people.get(value as number)}.id`
  return value === null ? 'Nothing' : literal(value)
}
const literal = (value: unknown) => JSON.stringify(value)
// A test in roleplay can't ask for the text of a failure, so it is held against the one in the program here.
const written = (text: string) => ({ title, id, rows, asker, asks, came, holds }: Shared): string => {
  const { kind, says, fields } = came as { kind: string; says?: string; fields: Record<string, unknown> }
  if (kind === 'Failed') assert.equal(says, text.split(`procedure ${asks.split('(')[0]}(`)[1]?.match(/fails: "(.*)"/)?.[1], 'the engine failed with another text')
  const answer = kind === 'Refused' ? `Refused ${literal(says)}` : kind !== 'Worked' ? kind : `{ ${Object.entries(fields).map(([name, value]) => `${name}: ${field(name, value, id)}`).join(', ')} }`
  return [`test ${literal(title)}`, ...rows, '', `const answer = ${asker} asks ${asks}`, `expect answer == ${answer}`, ...holds].map((line, n) => (n === 0 || line === '' ? line : `  ${line}`)).join('\n')
}
const person = (name: string) => [`const ${name} = new User { name: ${literal(name)} }`, `save ${name}`]
const agree = (program: string, file: string, shared: Shared[]) => {
  const folder = new URL(`../build/agree/${program}/`, import.meta.url)
  rmSync(folder, { recursive: true, force: true })
  mkdirSync(folder, { recursive: true })
  cpSync(here(`../../testdata/engine/${program}`), folder, { recursive: true })
  const text = readFileSync(new URL(file, folder), 'utf8')
  writeFileSync(new URL(file, folder), `${text}\n${shared.map(written(text)).join('\n\n')}\n`)
  const came = spawnSync(here('../../build/roleplay').pathname, ['test', folder.pathname], { encoding: 'utf8' })
  assert.match(came.stdout, new RegExp(`\\n${shared.length + text.split('\ntest "').length - 1} passed, 0 failed`), came.stdout.split('\n').filter((line) => !line.includes('passed:')).join('\n').slice(0, 3000) + came.stderr)
}
test('a wrong id, answer or row is noticed when both are compared', () => {
  const right: Shared = { title: 'Case', id: article, rows: [...person('mia'), 'const row = new Bookmark { owner: mia.id, url: "https://a.example", title: "Old" }', 'save row'], asker: 'mia', asks: 'updateBookmark(row.id, "New")', came: worked, holds: ['expect read Bookmark where { id: row.id } == row with { title: "New" }'] }
  agree('bookmarks', 'bookmarks.roleplay', [right])
  const fails = { asks: 'updateBookmark(row.id, "")', came: failed, holds: ['expect read Bookmark where { id: row.id } == row'] }
  // No test in roleplay can hold a text that is too short, so no failure goes through the runner. Its text is compared all the same.
  const source = written(readFileSync(here('../../testdata/engine/bookmarks/bookmarks.roleplay'), 'utf8'))
  assert.ok(source({ ...right, ...fails }).includes('expect answer == Failed'))
  assert.throws(() => source({ ...right, ...fails, came: { kind: 'Failed', says: 'Failed to read the bookmark.' } }), assert.AssertionError)
  for (const wrong of [{ came: workedWith({ id: 21 }) }, { came: workedWith({ title: 'Old' }) }, { came: { kind: 'NotFound' } }, { holds: ['expect read Bookmark where { id: row.id } == row'] }]) {
    assert.throws(() => agree('bookmarks', 'bookmarks.roleplay', [{ ...right, ...wrong }]), assert.AssertionError, JSON.stringify(wrong))
  }
})
const people = new Map([[mia, 'mia'], [ana, 'ana'], [nobody, 'visitor']])

test('the runner and the engine agree on bookmarks, whoever owns, belongs and asks', async () => {
  const shared: Shared[] = []
  for (const me of [ana, nobody]) for (const owner of [mia, ana]) for (const boss of [null, mia, ana]) for (const role of ['none', 'reader', 'editor']) for (const there of [true, false]) {
    if (boss === null && role !== 'none') continue
    await run('DELETE FROM bookmark; DELETE FROM teamMember; DELETE FROM team')
    const rows = [...person('mia'), ...person('ana')]
    if (boss !== null) {
      await run(`INSERT INTO team (id, owner) VALUES (${design}, ${boss})`)
      rows.push(`const design = new Team { owner: ${people.get(boss)}.id, name: "Design" }`, 'save design')
    }
    if (role !== 'none') {
      await run(`INSERT INTO teamMember (id, team, user, role) VALUES (1, ${design}, ${ana}, '${role}')`)
      rows.push(`save new TeamMember { team: design.id, user: ana.id, role: TeamRole.${role} }`)
    }
    rows.push(`const row = new Bookmark { owner: ${people.get(owner)}.id, ${boss === null ? '' : 'team: design.id, '}url: "https://a.example", title: "Old" }`, 'save row')
    await run(`INSERT INTO bookmark (id, owner, team, url, title) VALUES (${article}, ${owner}, ${boss === null ? 'NULL' : design}, 'https://a.example', 'Old')`)
    if (!there) { await run('DELETE FROM bookmark'); rows.push('remove row') }
    const was = JSON.parse(await stored())
    const came = await ask(me)
    const now = JSON.parse(await stored())
    // All but the title is as it was, and the runner is asked for that title.
    const title = now[2][0]?.title
    if (there) was[2][0].title = title
    assert.deepEqual(now, was)
    shared.push({
      title: `Case ${shared.length + 1}`, id: article, rows, asker: people.get(me)!, asks: 'updateBookmark(row.id, "New")', came,
      holds: [there ? `expect read Bookmark where { id: row.id } == row with { title: ${literal(title)} }` : 'expect read Bookmark where { id: row.id } == Nothing'],
    })
  }
  assert.equal(shared.length, 56)
  agree('bookmarks', 'bookmarks.roleplay', shared)
})

test('the runner and the engine agree on drafts, whoever owns, reads, writes and asks', async () => {
  const shared: Shared[] = []
  for (const me of [ana, nobody]) for (const owner of [mia, ana]) for (const reviewer of [null, mia, ana]) for (const writer of [null, mia, ana]) {
    await run(`DELETE FROM draft; INSERT INTO draft (id, owner, reviewer, writer, title) VALUES (${draft}, ${owner}, ${reviewer ?? 'NULL'}, ${writer ?? 'NULL'}, 'Old')`)
    const { answer: came } = await askDraft(me)
    assert.deepEqual(await db.prepare('SELECT id, owner, reviewer, writer FROM draft').first(), { id: draft, owner, reviewer, writer })
    shared.push({
      title: `Case ${shared.length + 1}`, id: draft,
      rows: [...person('mia'), ...person('ana'), `const row = new Draft { owner: ${people.get(owner)}.id, ${reviewer === null ? '' : `reviewer: ${people.get(reviewer)}.id, `}${writer === null ? '' : `writer: ${people.get(writer)}.id, `}title: "Old" }`, 'save row'],
      asker: people.get(me)!, asks: 'updateDraft(row.id, "New")', came,
      holds: [`expect read Draft where { id: row.id } == row with { title: ${literal(await draftTitle())} }`],
    })
  }
  assert.equal(shared.length, 36)
  agree('drafts', 'drafts.roleplay', shared)
})

test('the runner and the engine agree on notes, with both fields and every kind of text', async () => {
  const shared: Shared[] = []
  for (const me of [mia, ana, nobody]) for (const [title, body] of [['New', ''], ['Old', 'Long'], ['\u{1F600} é', 'two\u00a0words'], ['x'.repeat(256), 'y']]) {
    await startNote()
    const { answer: came } = await askNote(me, { title, body })
    const now = (await noteRow())! as { title: string; body: string; owner: number }
    assert.equal(now.owner, mia)
    shared.push({
      title: `Case ${shared.length + 1}`, id: note, rows: [...person('mia'), ...person('ana'), 'const row = new Note { owner: mia.id, title: "Old", body: "Long" }', 'save row'],
      asker: people.get(me)!, asks: `updateNote(row.id, ${literal(title)}, ${literal(body)})`, came,
      holds: [`expect read Note where { id: row.id } == row with { title: ${literal(now.title)}, body: ${literal(now.body)} }`],
    })
  }
  agree('notes', 'notes.roleplay', shared)
})

test('the runner and the engine agree on a procedure that only reads', async () => {
  const shared: Shared[] = []
  for (const me of [ana, nobody]) for (const owner of [mia, ana]) for (const reviewer of [null, mia, ana]) for (const there of [true, false]) {
    await run(`DELETE FROM draft; INSERT INTO draft (id, owner, reviewer, writer, title) VALUES (${draft}, ${owner}, ${reviewer ?? 'NULL'}, ${ana}, 'Old')`)
    const rows = [...person('mia'), ...person('ana'), `const row = new Draft { owner: ${people.get(owner)}.id, ${reviewer === null ? '' : `reviewer: ${people.get(reviewer)}.id, `}writer: ana.id, title: "Old" }`, 'save row']
    if (!there) { await run('DELETE FROM draft'); rows.push('remove row') }
    const before = JSON.stringify((await db.prepare('SELECT * FROM draft').all()).results)
    const came = await askDraft(me, { procedure: 'readDraft' })
    assert.deepEqual(came.saves, [])
    assert.equal(JSON.stringify((await db.prepare('SELECT * FROM draft').all()).results), before)
    shared.push({ title: `Case ${shared.length + 1}`, id: draft, rows, asker: people.get(me)!, asks: 'readDraft(row.id)', came: came.answer, holds: [`expect read Draft where { id: row.id } == ${there ? 'row' : 'Nothing'}`] })
  }
  assert.equal(shared.filter(({ came }) => came.kind === 'Worked').length, 4)
  assert.deepEqual(await requests(), [])
  agree('drafts', 'drafts.roleplay', shared)
})

test('a field that was not read can change in between, and whoever may change it still replaces it', async () => {
  await run(`DELETE FROM draft; INSERT INTO draft (id, owner, writer, title) VALUES (${draft}, ${mia}, ${ben}, 'Old')`)
  const came = await askDraft(mia, { procedure: 'setsUnseen', title: 'One', body: 'Two', meanwhile: `UPDATE draft SET mark = 'Theirs'` })
  assert.deepEqual(came, { answer: { kind: 'Worked', fields: { title: 'Old' } }, reads: 1, saves: [saved] })
  assert.equal((await db.prepare('SELECT mark FROM draft').first<{ mark: string }>())?.mark, 'One')
})

test('a stored value of a wrong type never comes out, and only who may read the row learns of it', async () => {
  const wrong = { kind: 'Failed', says: 'Failed to read the draft.' }
  for (const change of [`title = x'00'`, `title = ''`, `title = '${'x'.repeat(257)}'`, 'reviewer = 9007199254740993', `reviewer = 'mia'`, 'reviewer = -1', 'reviewer = 1.5']) {
    await startDraft(dan, dan)
    await run(`UPDATE draft SET ${change}`)
    assert.deepEqual((await askDraft(nobody, { procedure: 'readDraft' })).answer, { kind: 'SignedOut' }, change)
    assert.deepEqual((await askDraft(mia, { procedure: 'readDraft' })).answer, wrong, change)
    assert.deepEqual((await askDraft(ben, { procedure: 'readDraft' })).answer, { kind: 'NotFound' }, change)
  }
})

test('who may read a wrong value and not change it is refused, and who may change it learns that it failed', async () => {
  await startDraft(ben, dan)
  await run(`UPDATE draft SET title = ''`)
  for (const [me, answer] of [[nobody, { kind: 'SignedOut' }], [dan, { kind: 'NotFound' }], [ben, refused], [mia, { kind: 'Failed', says: 'Failed to save the draft.' }]] as const) {
    assert.deepEqual(await askDraft(me), { answer, reads: me === nobody ? 0 : 1, saves: [] })
    assert.equal(await draftTitle(), '')
  }
})

test('nothing is saved where the table of the requests is another one, or other rows could change too', async () => {
  const other = (columns: string) => `DROP TABLE request; CREATE TABLE request (${columns})`
  const back = other('number TEXT PRIMARY KEY NOT NULL, holds INTEGER NOT NULL')
  for (const [change, undo] of [
    [other('number TEXT PRIMARY KEY NOT NULL, holds INTEGER'), back], [other('number TEXT PRIMARY KEY NOT NULL, holds INTEGER NOT NULL ON CONFLICT IGNORE'), back], [other('number TEXT NOT NULL, holds INTEGER NOT NULL'), back],
    [`CREATE UNIQUE INDEX one ON draft (title); CREATE TABLE _cforeign (title TEXT REFERENCES draft (title) ON UPDATE CASCADE); INSERT INTO _cforeign VALUES ('Old')`, 'DROP TABLE _cforeign; DROP INDEX one'],
    [`ALTER TABLE draft ADD COLUMN mirror TEXT AS (title)`, 'ALTER TABLE draft DROP COLUMN mirror'],
    ['CREATE TRIGGER more AFTER UPDATE ON draft BEGIN SELECT 1', 'DROP TRIGGER more'],
  ]) {
    await startDraft(dan, dan)
    if (change.startsWith('CREATE TRIGGER')) await db.prepare(`${change}; END`).run()
    else await run(change)
    try {
      assert.deepEqual(await askDraft(mia), { answer: { kind: 'Failed', says: 'Failed to save the draft.' }, reads: 1, saves: [] }, change)
      assert.equal(await draftTitle(), 'Old')
    } finally {
      await run(undo)
    }
  }
  assert.equal((await askDraft(mia)).answer.kind, 'Worked')
})

test('the runner and the engine agree on forms that no app needs', async () => {
  const shared: Shared[] = []
  const answers = {
    setsTwoRows: [{ kind: 'Worked', fields: { title: 'Two' } }, 'One'], setsAndForgets: [{ kind: 'Worked', fields: { title: 'One' } }, 'Old'], savesAndHides: [{ kind: 'NotFound' }, 'One'],
    givesTheId: [{ kind: 'Worked', fields: { id: draft } }, 'Old'], givesTheKind: [{ kind: 'Worked', fields: { kind: 'Odd' } }, 'Old'], setsUnseen: [{ kind: 'Worked', fields: { title: 'Old' } }, 'Old'], neverLooks: [{ kind: 'NotFound' }, 'Old'],
  } as const
  for (const [procedure, [answer, title]] of Object.entries(answers)) for (const me of [mia, ana, nobody]) {
    await run(`DELETE FROM draft; INSERT INTO draft (id, owner, writer, title, kind) VALUES (${draft}, ${mia}, ${mia}, 'Old', 'Odd')`)
    const came = await askDraft(me, { procedure, title: 'One', body: 'Two' })
    assert.deepEqual(came.answer, me === mia ? answer : { kind: me === ana ? 'NotFound' : 'SignedOut' }, procedure)
    assert.equal(await draftTitle(), me === mia ? title : 'Old', procedure)
    const mark = (await db.prepare('SELECT mark FROM draft').first<{ mark: string | null }>())!.mark
    assert.equal(mark, me === mia && procedure === 'setsUnseen' ? 'One' : null)
    shared.push({
      title: `Case ${shared.length + 1}`, id: draft, rows: [...person('mia'), ...person('ana'), 'const row = new Draft { owner: mia.id, writer: mia.id, title: "Old", kind: "Odd" }', 'save row'],
      asker: people.get(me)!, asks: procedure === 'neverLooks' ? 'neverLooks("One", row.id, "Two")' : `${procedure}(row.id, "One", "Two")`, came: came.answer,
      holds: [`expect read Draft where { id: row.id } == row with { title: ${literal(await draftTitle())}, mark: ${mark === null ? 'Nothing' : literal(mark)} }`],
    })
  }
  agree('forms', 'forms.roleplay', shared)
})

test('a change from small to capital letters in between is noticed, also where the column takes them for the same', async () => {
  await run(`ALTER TABLE draft RENAME TO kept; CREATE TABLE draft (id INTEGER PRIMARY KEY, owner INTEGER NOT NULL, reviewer INTEGER, writer INTEGER, title TEXT NOT NULL COLLATE NOCASE)`)
  try {
    await startDraft(dan, dan)
    assert.deepEqual(await askDraft(mia, { meanwhile: `UPDATE draft SET title = 'OLD'` }), { answer: { kind: 'Worked', fields: { title: 'OLD' } }, reads: 2, saves: [changed, saved] })
  } finally {
    await run('DROP TABLE draft; ALTER TABLE kept RENAME TO draft')
  }
})

test('a procedure with a long text in it is read, and a file that is too large is not', async () => {
  const words = new Uint32Array(new Uint8Array(readFileSync(here('../build/drafts.program'))).buffer)
  const fails = 'Failed to save the draft.'
  const at = words.findIndex((_, i) => words[i] === fails.length && String.fromCodePoint(...words.subarray(i + 1, i + 1 + fails.length)) === fails)
  const longer = (length: number) => Uint32Array.from([...words.subarray(0, at), length, ...Array.from({ length }, () => 0x1f600), ...words.subarray(at + 1 + fails.length)]).buffer
  const module = new WebAssembly.Module(readFileSync(here('../build/engine.wasm')))
  const most = 262144 - (words.length - fails.length)
  const app = startApp(module, longer(most))
  assert.equal(app.file.procedure('updateDraft')?.fails, '\u{1F600}'.repeat(most))
  const hooks = { read: async () => ({ there: true, facts: 1, row: ['Old', null] }), save: async () => saved }
  assert.deepEqual(await askApp(app, hooks, 'readDraft', mia, { id: draft }, 'r'), { kind: 'Worked', fields: { reviewer: null, title: 'Old' } })
  assert.throws(() => startApp(module, longer(most + 1)), RangeError)
})

// A table with so many texts and teams. The editors of the first half of the teams may read, those of the second half may edit, and each text asks for other teams. What the runner says about it is held against the engine.
const wide = async (table: string, count: number, named: (start: string, i: number) => string) => {
  const folder = new URL('../build/agree/wide/', import.meta.url)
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
  const source = `// a table as wide as it gets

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
`
  writeFileSync(new URL('wide.roleplay', folder), source)
  const roleplay = (...words: string[]) => spawnSync(here('../../build/roleplay').pathname, words, { encoding: 'utf8' })
  const file = new URL('../build/wide.program', import.meta.url)
  const made = roleplay('build', folder.pathname, file.pathname)
  assert.equal(made.status, 0, made.stdout.slice(0, 2000) + made.stderr.slice(0, 2000))
  assert.match(roleplay('test', folder.pathname).stdout, new RegExp(`\\n${cases.length} passed, 0 failed`))

  const app = startApp(new WebAssembly.Module(readFileSync(here('../build/engine.wasm'))), new Uint8Array(readFileSync(file)).buffer)
  const name = `"${table.charAt(0).toLowerCase()}${table.slice(1)}"`
  const values = (value: string) => Object.fromEntries(texts.map((text) => [text, value]))
  await run(`INSERT INTO team (id, owner) VALUES (12, ${mia}); CREATE TABLE ${name} (id INTEGER PRIMARY KEY, owner INTEGER NOT NULL, ${all.map(({ text, team }) => `${team} INTEGER, ${text} TEXT NOT NULL`).join(', ')})`)
  try {
    for (const missing of cases) {
      await run(`DELETE FROM ${name}; INSERT INTO ${name} (id, owner, ${all.flatMap(({ text, team }) => [team, text]).join(', ')}) VALUES (1, ${mia}, ${all.map((_, i) => `${i === missing ? 12 : design}, 'Old'`).join(', ')})`)
      const answer = await askApp(app, d1(db), 'widen', ana, { id: 1, one: 'New' }, `${table} ${missing}`)
      assert.deepEqual(answer, missing < 0 ? { kind: 'Worked', fields: values('Old') } : missing < half ? { kind: 'NotFound' } : refused, `without team ${missing}`)
      const teams = Object.fromEntries(all.map(({ team }, i) => [team, i === missing ? 12 : design]))
      const { results } = await db.prepare(`SELECT * FROM ${name}`).all()
      assert.deepEqual(results.map((row) => ({ ...row })), [{ id: 1, owner: mia, ...teams, ...values(missing < 0 ? 'New' : 'Old') }])
    }
  } finally {
    await run(`DROP TABLE ${name}; DELETE FROM team WHERE id = 12`)
  }
}

test('a save as wide as the check allows goes through, with the longest names, in the runner and the engine', async () => {
  await wide(`W${'x'.repeat(63)}`, 32, (start, i) => `${start}${'x'.repeat(61)}${String(i).padStart(2, '0')}`)
})

test('a table can have a name that the glue uses inside of a statement', async () => {
  for (const table of ['Seen', 'R', 'X', 'M', 'Facts', 'F0', 'Select']) await wide(table, 2, (start, i) => `${start}${i}`)
})

test('the database takes no trigger or table that only one connection would see', async () => {
  for (const sql of ['CREATE TEMP TRIGGER more AFTER UPDATE ON draft BEGIN SELECT 1; END', 'CREATE TEMP TABLE draft (id INTEGER)', `ATTACH ':memory:' AS other`]) {
    await assert.rejects(db.prepare(sql).run(), /not authorized|SQLITE_AUTH/, sql)
  }
})
