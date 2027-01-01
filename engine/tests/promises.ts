// The promises of hooks/interface.ts as tests that take any tool. No database is named here.
// Each one gets a world with nothing in it. It fails when the tool breaks the promise.
import assert from 'node:assert/strict'
import type { File, Procedure } from '../hooks/file.ts'
import { CHANGED, type Found, held, type Hooks, SAVED, UNKNOWN, type Value } from '../hooks/interface.ts'

type Row = Record<string, Value>
export type World = Readonly<{
  hooks: Hooks
  // The same tool on a connection that breaks: at the read, at the save before it is sent, or at the reply to a save that was stored.
  broken: (when: 'read' | 'save' | 'reply') => Hooks
  // Puts a row there in one step, in place of the one with its id. Tables and fields are called as in the program.
  put: (table: string, row: Row) => Promise<void>
  drop: (table: string, id: number) => Promise<void>
  rows: (table: string) => Promise<Row[]>
  requests: () => Promise<string[]>
}>

// The programs of testdata/engine that the promises are tried with.
export type Files = Readonly<{ bookmarks: File; drafts: File }>

const [mia, ana, ben, cleo, dan] = [1, 2, 3, 4, 5]
const design = 10
const article = 20
const url = 'https://a.example'
const old = { id: article, owner: mia, team: design, url, title: 'Old' }
const other = { ...old, id: 21, title: 'Other' }
const member = (id: number, user: number, role: string) => ({ id, team: design, user, role })
// A letter outside of the first 65,536, one that is put together from two, and one that SQL would take for its own.
const odd = `\u{1F600} e\u0301 '"?1 \n`

const fill = async ({ put }: World) => {
  await put('Team', { id: design, owner: cleo })
  await put('TeamMember', member(1, ana, 'editor'))
  await put('TeamMember', member(2, ben, 'reader'))
  await put('Bookmark', old)
  await put('Bookmark', other)
}

// updateBookmark of testdata/engine/bookmarks, and what it does by name.
const named = ({ hooks }: World, { bookmarks: file }: Files) => {
  const procedure = file.procedure('updateBookmark')!
  const { fields, facts } = procedure.table
  const at = (name: string) => fields.findIndex((field) => field.name === name)
  // The fields behind `pick` are read by name, so that no test rests on their order.
  const value = ({ row }: Found, name: string) => row[procedure.pick.indexOf(at(name))]
  const about = ({ of, field, name }: Procedure['table']['facts'][number]) => of === 'holds' ? fields[field].name : of === 'through' ? `${fields[field].name}.${name}` : `${name}(${fields[field].name})`
  return {
    value,
    read: (me: number, id = article, by = hooks) => by.read(file, procedure, me, id),
    // Who somebody is to the row, in words.
    who: (found: Found) => facts.filter((_, i) => found.facts & (1 << i)).map(about).sort(),
    save: (me: number, found: Found, title: string, request: string, by = hooks) => by.save(file, procedure, me, article, [[at('title'), title]], held(procedure, found), request),
  }
}

const bookmarks = async ({ rows }: World) => (await rows('Bookmark')).sort((a, b) => Number(a.id) - Number(b.id))

// What happens between a read and its save, and what the save then has to come to.
type Between = readonly [what: string, me: number, does: (world: World) => Promise<void>]
const stops: Between[] = [
  ['another title', mia, ({ put }) => put('Bookmark', { ...old, title: 'Theirs' })],
  ['the same title in capital letters', mia, ({ put }) => put('Bookmark', { ...old, title: 'OLD' })],
  ['a space behind the title', mia, ({ put }) => put('Bookmark', { ...old, title: 'Old ' })],
  ['another address, which is read and not saved', mia, ({ put }) => put('Bookmark', { ...old, url: 'https://b.example' })],
  ['the row is gone', mia, ({ drop }) => drop('Bookmark', article)],
  ['the row belongs to somebody else', mia, ({ put }) => put('Bookmark', { ...old, owner: dan })],
  ['the editor is no member any more', ana, ({ drop }) => drop('TeamMember', 1)],
  ['the editor may only read', ana, ({ put }) => put('TeamMember', member(1, ana, 'reader'))],
  ['the row is in no team', ana, ({ put }) => put('Bookmark', { ...old, team: null })],
  ['the team is gone', ana, ({ drop }) => drop('Team', design)],
]
const passes: Between[] = [
  ['nothing', mia, async () => {}],
  ['a role in another row', ana, async ({ drop, put }) => { await drop('TeamMember', 1); await put('TeamMember', member(9, ana, 'editor')) }],
  ['the editor owns the row now', ana, ({ put }) => put('Bookmark', { ...old, owner: ana, team: null })],
  ['another row', mia, ({ put }) => put('Bookmark', { ...other, title: 'Theirs' })],
]

export const promises: readonly (readonly [says: string, holds: (world: World, files: Files) => Promise<void>])[] = [
  ['a read brings the values as they are stored', async (world, files) => {
    await fill(world)
    const { read, value } = named(world, files)
    for (const title of ['Old', odd, 'x'.repeat(256)]) {
      await world.put('Bookmark', { ...old, title })
      const found = await read(mia)
      assert.equal(found.there, true)
      assert.deepEqual([value(found, 'id'), value(found, 'title'), value(found, 'url')], [article, title, url])
    }
  }],

  ['a read says that no row is there, and nothing more', async (world, files) => {
    await fill(world)
    assert.deepEqual(await named(world, files).read(mia, 22), { there: false, facts: 0, row: [] })
  }],

  ['a read brings a value of a wrong type without a word about it', async (world, files) => {
    await fill(world)
    const { read, value, who } = named(world, files)
    await world.put('Bookmark', { ...old, title: '' })
    const found = await read(dan)
    assert.deepEqual([found.there, value(found, 'title'), who(found)], [true, '', []])
  }],

  ['a read says who somebody is to the row', async (world, files) => {
    await fill(world)
    const { read, who } = named(world, files)
    for (const [me, is] of [[mia, ['owner']], [ana, ['editor(team)']], [ben, ['reader(team)']], [cleo, ['team.owner']], [dan, []]] as const) assert.deepEqual(who(await read(me)), is, `person ${me}`)
    await world.put('TeamMember', member(3, mia, 'reader'))
    assert.deepEqual(who(await read(mia)), ['owner', 'reader(team)'])
    await world.drop('Team', design)
    assert.deepEqual(who(await read(mia)), ['owner'])
    for (const me of [ana, ben, cleo]) assert.deepEqual(who(await read(me)), [], `person ${me} without the team`)
  }],

  ['a read is from one moment, the values and the facts', async (world, files) => {
    await fill(world)
    const { read, value, who } = named(world, files)
    const both = [{ ...old, owner: mia, title: 'A', url: 'A' }, { ...old, owner: dan, title: 'B', url: 'B' }]
    await world.put('Bookmark', both[0])
    const turns = async () => { for (let n = 1; n <= 60; n++) await world.put('Bookmark', both[n % 2]) }
    const looks = async () => {
      for (let n = 0; n < 60; n++) {
        const found = await read(mia)
        const title = value(found, 'title')
        assert.deepEqual([value(found, 'url'), who(found)], [title, title === 'A' ? ['owner'] : []])
      }
    }
    await Promise.all([turns(), looks(), looks()])
  }],

  ['a save stores its fields and its number, and nothing else', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    for (const [n, title] of ['New', odd, 'x'.repeat(256)].entries()) {
      assert.equal(await save(mia, await read(mia), title, `r${n}`), SAVED)
      assert.deepEqual(await bookmarks(world), [{ ...old, title }, other])
    }
    assert.deepEqual(await world.rows('Team'), [{ id: design, owner: cleo }])
    assert.equal((await world.rows('TeamMember')).length, 2)
    assert.deepEqual((await world.requests()).sort(), ['r0', 'r1', 'r2'])
  }],

  ...stops.map(([what, me, does]) => [`a save stops, and nothing is written: ${what}`, async (world: World, files: Files) => {
    await fill(world)
    const { read, save } = named(world, files)
    const found = await read(me)
    await does(world)
    const before = await bookmarks(world)
    assert.equal(await save(me, found, 'New', 'r'), CHANGED)
    assert.deepEqual(await bookmarks(world), before)
    assert.deepEqual(await world.requests(), [])
  }] as const),

  ...passes.map(([what, me, does]) => [`a save goes through: ${what}`, async (world: World, files: Files) => {
    await fill(world)
    const { read, save } = named(world, files)
    const found = await read(me)
    await does(world)
    const before = await bookmarks(world)
    assert.equal(await save(me, found, 'New', 'r'), SAVED)
    assert.deepEqual(await bookmarks(world), before.map((row) => row.id === article ? { ...row, title: 'New' } : row))
  }] as const),

  ['a save asks for the right to read and the right to change', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    for (const me of [ben, cleo, dan]) assert.equal(await save(me, await read(me), 'New', `r${me}`), CHANGED, `person ${me}`)
    assert.deepEqual(await bookmarks(world), [old, other])
    assert.deepEqual(await world.requests(), [])
  }],

  ['a save stops for who may still change the row and no longer read it', async (world, { drafts }) => {
    const draft = { id: 40, owner: mia, reviewer: dan, writer: dan, title: 'Old', mark: null, kind: null }
    const procedure = drafts.procedure('updateDraft')!
    const title = procedure.table.fields.findIndex(({ name }) => name === 'title')
    const save = (found: Found, request: string) => world.hooks.save(drafts, procedure, dan, 40, [[title, 'New']], held(procedure, found), request)
    await world.put('Draft', draft)
    const found = await world.hooks.read(drafts, procedure, dan, 40)
    await world.put('Draft', { ...draft, reviewer: null })
    assert.equal(await save(found, 'r'), CHANGED)
    assert.equal((await world.rows('Draft'))[0].title, 'Old')
    await world.put('Draft', draft)
    assert.equal(await save(found, 'r'), SAVED)
  }],

  ['of two saves that read the same, one goes through', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    for (let n = 0; n < 20; n++) {
      const found = await read(mia)
      const titles = [`One ${n}`, `Two ${n}`]
      const came = await Promise.all(titles.map((title) => save(mia, found, title, title)))
      assert.deepEqual([...came].sort(), [SAVED, CHANGED])
      assert.equal((await bookmarks(world))[0].title, titles[came.indexOf(SAVED)])
    }
  }],

  ['a request number saves once', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    assert.equal(await save(mia, await read(mia), 'New', 'same'), SAVED)
    assert.equal(await save(mia, await read(mia), 'Newer', 'same'), UNKNOWN)
    assert.equal((await bookmarks(world))[0].title, 'New')
    // Both read `New` and store it again, so nothing but the number can stop the second.
    const found = await read(mia)
    const came = await Promise.all([1, 2, 3].map(() => save(mia, found, 'New', 'twin')))
    assert.deepEqual([...came].sort(), [SAVED, UNKNOWN, UNKNOWN])
    assert.deepEqual((await world.requests()).sort(), ['same', 'twin'])
  }],

  ['a read that breaks throws', async (world, files) => {
    await fill(world)
    await assert.rejects(named(world, files).read(mia, article, world.broken('read')))
  }],

  ['a save that breaks before it is sent writes nothing, and says neither that it saved nor that something changed', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    const came = await save(mia, await read(mia), 'New', 'r', world.broken('save')).catch(() => 'threw')
    assert.ok(came === 'threw' || came === UNKNOWN, `it said ${came}`)
    assert.deepEqual(await bookmarks(world), [old, other])
    assert.deepEqual(await world.requests(), [])
  }],

  ['a save whose reply gets lost is not known', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    assert.equal(await save(mia, await read(mia), 'New', 'r', world.broken('reply')).catch(() => 'threw'), UNKNOWN)
    assert.equal((await bookmarks(world))[0].title, 'New')
  }],
]
