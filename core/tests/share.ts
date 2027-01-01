// Runs the second trial, `sendShare`, in Cloudflare's own runtime on this computer, with its local D1, and holds the hooks to their promises.
// Miniflare comes from the project that MINIFLARE_FROM names. Ends with 0 when all hold.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { createRequire, stripTypeScriptTypes } from 'node:module'
import { after, before, beforeEach, test } from 'node:test'

const here = (path: string) => new URL(path, import.meta.url)
const from = process.env.MINIFLARE_FROM
assert(from, 'MINIFLARE_FROM names no project')
const { Miniflare, convertV4MiniflareOptions } = createRequire(`${from}/`)('miniflare')

const script = (path: string) => ({ type: 'ESModule', path, contents: stripTypeScriptTypes(readFileSync(here(`../${path}`), 'utf8')) })
const mf = new Miniflare(convertV4MiniflareOptions({
  modules: [
    script('tests/shareWorker.ts'),
    script('hooks/shareDrive.ts'),
    script('hooks/shareDatabase.ts'),
    script('hooks/database.ts'),
    { type: 'CompiledWasm', path: 'tests/sendShare.wasm', contents: readFileSync(here('../build/sendShare.wasm')) },
  ],
  compatibilityDate: '2026-12-01',
  // Or it asks Cloudflare where this computer is, and keeps the answer in a file.
  cf: false,
  d1Databases: ['DB'],
}))

const [mia, ana, ben, dan, nobody] = [1, 2, 3, 5, 0]
const article = 20
let db: D1Database
let number = 0

const lines = (sql: string) => sql.split(';').map((line) => line.trim()).filter((line) => line !== '')
const run = async (sql: string) => { for (const line of lines(sql)) await db.prepare(line).run() }
const rows = async <T>(sql: string) => (await db.prepare(sql).all<T>()).results
type Share = { bookmark: number; sender: number; receiver: number; message: string }
const shares = () => rows<Share>('SELECT bookmark, sender, receiver, message FROM share ORDER BY receiver')
const notes = () => rows<Share & { title: string; url: string }>('SELECT receiver, bookmark, title, url, message FROM note ORDER BY receiver')
const requests = async () => (await rows<{ number: string }>('SELECT number FROM request ORDER BY number')).map((row) => row.number)

type Came = { answer: { kind: string; text?: string }; reads: number; saves: number[] }
const trace = async (me: number, friends: number[], more: Record<string, unknown> = {}): Promise<Came> => {
  const body = JSON.stringify({ me, id: article, friends, message: 'Look', request: `r${++number}`, ...more })
  const response = await mf.dispatchFetch('http://localhost', { method: 'POST', body })
  assert.equal(response.status, 200, await response.clone().text())
  return response.json()
}
const ask = async (me: number, friends: number[], more: Record<string, unknown> = {}) => (await trace(me, friends, more)).answer
const [saved, changed, unknown] = [0, 1, 2]

const start = () => run(`
  DELETE FROM note; DELETE FROM share; DELETE FROM bookmark; DELETE FROM friend; DELETE FROM user; DELETE FROM request;
  INSERT INTO user (id, fullAccount) VALUES (${mia}, 1), (${ana}, 1), (${ben}, 1), (${dan}, 1);
  INSERT INTO friend (id, owner, other) VALUES (1, ${mia}, ${ana}), (2, ${ana}, ${mia}), (3, ${mia}, ${ben}), (4, ${ben}, ${mia}), (5, ${dan}, ${ana}), (6, ${ana}, ${dan});
  INSERT INTO bookmark (id, owner, url, title) VALUES (${article}, ${mia}, 'https://a.example', 'Old')`)
before(async () => {
  db = await mf.getD1Database('DB')
  await run(readFileSync(here('./share.sql'), 'utf8'))
})
beforeEach(start)
after(() => mf.dispose())

const done = { kind: 'Done' }
const notFound = { kind: 'NotFound' }
const noFriend = { kind: 'Refused', text: 'You can share only with your friends.' }
const notAllowed = { kind: 'Refused', text: 'You may not do this.' }
const share = (receiver: number, message = 'Look') => ({ bookmark: article, sender: mia, receiver, message })
const note = (receiver: number, more = {}) => ({ receiver, bookmark: article, title: 'Old', url: 'https://a.example', message: 'Look', ...more })
const nothingWritten = async (why?: string) => assert.deepEqual([await shares(), await notes(), await requests()], [[], [], []], why)

test('each friend gets a share and a message', async () => {
  assert.deepEqual(await ask(mia, [ben, ana]), done)
  assert.deepEqual(await shares(), [share(ana), share(ben)])
  assert.deepEqual(await notes(), [note(ana), note(ben)])
})

test('one who is no friend stops all of it, wherever they stand', async () => {
  for (const friends of [[dan], [ana, dan], [dan, ana], [ana, dan, ben], [mia], [ana, 99]]) {
    assert.deepEqual(await ask(mia, friends), noFriend, String(friends))
    await nothingWritten(String(friends))
  }
})

test('a friendship in the other direction only does not count', async () => {
  await run(`DELETE FROM friend WHERE id = 1`)
  assert.deepEqual(await ask(mia, [ana]), noFriend)
  await nothingWritten()
})

test('only the owner of the bookmark shares it, and nobody else learns that it is there', async () => {
  for (const me of [ana, dan, nobody]) assert.deepEqual(await ask(me, [mia]), notFound, `person ${me}`)
  assert.deepEqual(await ask(mia, [ana], { id: 21 }), notFound)
  await nothingWritten()
})

test('without a full account it is refused by the table', async () => {
  await run(`UPDATE user SET fullAccount = 0 WHERE id = ${mia}`)
  assert.deepEqual(await ask(mia, [ana]), notAllowed)
  assert.deepEqual(await ask(mia, [dan]), noFriend)
  await nothingWritten()
})

test('who has the bookmark already keeps the share as it was, and hears of it again', async () => {
  await run(`INSERT INTO share (id, bookmark, sender, receiver, message, readAt) VALUES (7, ${article}, ${mia}, ${ben}, 'Before', 5)`)
  assert.deepEqual(await ask(mia, [ana, ben]), done)
  assert.deepEqual(await shares(), [share(ana), share(ben, 'Before')])
  assert.deepEqual(await rows('SELECT id, readAt FROM share WHERE receiver = 3'), [{ id: 7, readAt: 5 }])
  assert.deepEqual(await notes(), [note(ana), note(ben)])
})

test('a friend who is named twice counts once', async () => {
  assert.deepEqual(await ask(mia, [ana, ben, ana]), done)
  assert.deepEqual(await notes(), [note(ana), note(ben)])
})

test('fifty friends fit, and none or fifty-one do not', async () => {
  const many = Array.from({ length: 51 }, (_, n) => 100 + n)
  await run(`INSERT INTO user (id, fullAccount) VALUES ${many.map((id) => `(${id}, 0)`).join(', ')}`)
  await run(`INSERT INTO friend (owner, other) VALUES ${many.map((other) => `(${mia}, ${other})`).join(', ')}`)
  for (const friends of [[], many]) assert.deepEqual(await ask(mia, friends), { kind: 'Failed' }, `${friends.length} friends`)
  await nothingWritten()
  assert.deepEqual(await ask(mia, many.slice(0, 50)), done)
  assert.deepEqual(await shares(), many.slice(0, 50).map((receiver) => share(receiver)))
  assert.deepEqual(await notes(), many.slice(0, 50).map((receiver) => note(receiver)))
  assert.deepEqual(await ask(mia, [...many.slice(0, 49), dan]), noFriend)
})

test('what takes the right away between reading and writing stops all of it', async () => {
  for (const [meanwhile, answer] of [
    [`DELETE FROM friend WHERE owner = ${mia} AND other = ${ben}`, noFriend],
    [`UPDATE bookmark SET owner = ${dan}`, notFound],
    [`DELETE FROM bookmark`, notFound],
    [`INSERT OR REPLACE INTO bookmark (id, owner, url, title) VALUES (${article}, ${dan}, 'https://a.example', 'Old')`, notFound],
    [`UPDATE user SET fullAccount = 0`, notAllowed],
    [`DELETE FROM friend WHERE ${ben} IN (owner, other); DELETE FROM user WHERE id = ${ben}`, noFriend],
    [`DELETE FROM bookmark; DELETE FROM friend WHERE ${mia} IN (owner, other); DELETE FROM user WHERE id = ${mia}`, notFound],
  ] as const) {
    await start()
    assert.deepEqual(await trace(mia, [ana, ben], { meanwhile }), { answer, reads: 2, saves: [changed] }, meanwhile)
    await nothingWritten(meanwhile)
  }
})

test('what changes without taking the right away is read again', async () => {
  for (const [meanwhile, more] of [
    [`UPDATE bookmark SET title = 'Newer'`, { title: 'Newer' }],
    [`UPDATE bookmark SET url = 'https://b.example'`, { url: 'https://b.example' }],
    [`INSERT OR REPLACE INTO friend (id, owner, other) VALUES (9, ${mia}, ${ana})`, {}],
  ] as const) {
    await start()
    assert.deepEqual(await trace(mia, [ana], { meanwhile }), { answer: done, reads: 2, saves: [changed, saved] }, meanwhile)
    assert.deepEqual(await notes(), [note(ana, more)], meanwhile)
  }
})

test('what has nothing to do with it starts nothing again', async () => {
  assert.deepEqual(await trace(mia, [ana], { meanwhile: `DELETE FROM friend WHERE other = ${ben}` }), { answer: done, reads: 1, saves: [saved] })
})

test('after three tries it fails with nothing written', async () => {
  const meanwhile = `UPDATE bookmark SET title = title || '!'`
  assert.deepEqual(await trace(mia, [ana], { meanwhile, times: 3 }), { answer: { kind: 'Failed' }, reads: 3, saves: [changed, changed, changed] })
  await nothingWritten()
})

test('shares and messages are stored together or not at all', async () => {
  assert.deepEqual(await trace(mia, [ana], { breaks: 'middle' }), { answer: { kind: 'NotKnown' }, reads: 1, saves: [unknown] })
  await nothingWritten()
})

test('when the reply gets lost, nobody says that it failed', async () => {
  assert.deepEqual(await trace(mia, [ana], { breaks: 'reply' }), { answer: { kind: 'NotKnown' }, reads: 1, saves: [unknown] })
  assert.deepEqual([await shares(), await notes()], [[share(ana)], [note(ana)]])
})

test('when the database is away before anything is sent, it failed and nothing is written', async () => {
  for (const breaks of ['read', 'save']) assert.deepEqual(await ask(mia, [ana], { breaks }), { kind: 'Failed' }, breaks)
  await nothingWritten()
})

test('a request number sends once', async () => {
  await ask(mia, [ana], { request: 'same' })
  assert.deepEqual(await ask(mia, [ana, ben], { request: 'same' }), { kind: 'NotKnown' })
  assert.deepEqual([await shares(), await notes()], [[share(ana)], [note(ana)]])
})

test('nobody who is needed can be removed', async () => {
  for (const line of [`DELETE FROM user WHERE id = ${ben}`, `UPDATE friend SET other = 99 WHERE id = 3`, `UPDATE bookmark SET owner = '0x1'`]) await assert.rejects(run(line), /FOREIGN KEY/, line)
})

test('an id that JavaScript could take for its neighbor is turned away', async () => {
  for (const friends of [[ana, 9007199254740992], [-1], [1.5]]) assert.deepEqual(await ask(mia, friends), { kind: 'Failed' }, String(friends))
  await run(`UPDATE friend SET id = 9007199254740993 WHERE id = 1`)
  assert.deepEqual(await trace(mia, [ana]), { answer: { kind: 'Failed' }, reads: 1, saves: [] })
  await nothingWritten()
})

test('a message stays in the queue when its bookmark is replaced or removed', async () => {
  await ask(mia, [ana, ben])
  await run(`INSERT OR REPLACE INTO bookmark (id, owner, url, title) VALUES (${article}, ${mia}, 'https://a.example', 'Old'); DELETE FROM bookmark`)
  assert.deepEqual([await shares(), await notes()], [[], [note(ana), note(ben)]])
})

test('an input of another type is turned away', async () => {
  for (const more of [{ message: 123 }, { message: null }, { message: ['Look'] }, { friends: 2 }, { friends: ['2'] }, { me: '1' }, { id: '20' }, { request: null }, { request: 7 }]) {
    assert.deepEqual(await trace(mia, [ana], more), { answer: { kind: 'Failed' }, reads: 0, saves: [] }, JSON.stringify(more))
    await nothingWritten(JSON.stringify(more))
  }
})

test('a broken bookmark fails for its owner, and is not found by anyone else, like one that is not there', async () => {
  for (const change of [`UPDATE bookmark SET url = x'00'`, `UPDATE bookmark SET title = x'00'`, `INSERT INTO user (id, fullAccount) VALUES (9007199254740993, 1); UPDATE bookmark SET owner = 9007199254740993`]) {
    await start()
    await run(change)
    assert.deepEqual(await trace(mia, [ana]), { answer: change.includes('owner') ? notFound : { kind: 'Failed' }, reads: 1, saves: [] }, change)
    for (const me of [ana, dan, nobody]) assert.deepEqual(await trace(me, [mia]), await trace(me, [mia], { id: 21 }), `${change} for ${me}`)
    await nothingWritten(change)
  }
  await run(`DELETE FROM bookmark; DELETE FROM user WHERE id > 100`)
})

test('requests at once each keep their own list', async () => {
  const all = Array.from({ length: 30 }, (_, n) => ({ id: 100 + n, friends: n % 3 === 0 ? [ana, ben] : n % 3 === 1 ? [ben] : [ana, dan], message: `Look ${n}` }))
  for (const { id } of all) await run(`INSERT INTO bookmark (id, owner, url, title) VALUES (${id}, ${mia}, 'https://${id}.example', 'Title ${id}')`)
  const answers = await Promise.all(all.map(({ id, friends, message }) => ask(mia, friends, { id, message })))
  assert.deepEqual(answers, all.map((_, n) => (n % 3 === 2 ? noFriend : done)))
  const wanted = all.flatMap(({ id, friends, message }, n) => (n % 3 === 2 ? [] : friends.map((receiver) => ({ bookmark: id, sender: mia, receiver, message }))))
  assert.deepEqual(await rows('SELECT bookmark, sender, receiver, message FROM share ORDER BY bookmark, receiver'), wanted)
  assert.deepEqual(await rows('SELECT bookmark, receiver, title, url, message FROM note ORDER BY bookmark, receiver'), wanted.map(({ bookmark, receiver, message }) => ({ bookmark, receiver, title: `Title ${bookmark}`, url: `https://${bookmark}.example`, message })))
})
