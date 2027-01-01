// The promises of hooks/interface.ts as tests that take any tool. No database is named here.
// Each one gets a world with nothing in it. It fails when the tool breaks the promise.
import assert from 'node:assert/strict'
import { isDeepStrictEqual } from 'node:util'
import type { File, Procedure } from '../hooks/file.ts'
import { CHANGED, FAILED, type Found, held, type Hooks, SAVED, UNKNOWN, type Value } from '../hooks/interface.ts'

type Row = Record<string, Value>
export type World = Readonly<{
  hooks: Hooks
  // The same tool on a connection that breaks: at the read, at the save before it is sent, or at the reply to a save that was stored.
  broken: (when: 'read' | 'save' | 'reply') => Hooks
  // The same tool, breaking once a save has begun: one for each part that it writes by itself, such as the number or a field.
  halfway: readonly Hooks[]
  // The same tool, which waits for `step` in front of everything it sends to its database. What the database takes as one counts as one.
  stepped: (step: () => Promise<void>) => Hooks
  // Settles once the database says that a change waits for a transaction of the tool. Never, where no change can wait for one.
  blocked: () => Promise<void>
  // How many milliseconds a change may take, until the test fails.
  patience: number
  // Puts a row there in one step, in place of the one with its id, and is done once it is stored. Tables and fields are called as in the program.
  put: (table: string, row: Row) => Promise<void>
  drop: (table: string, id: number) => Promise<void>
  rows: (table: string) => Promise<Row[]>
  requests: () => Promise<string[]>
  // Makes a table that can hold such a row, for a program that only one test has. What comes back takes it away again.
  make: (table: string, row: Row) => Promise<() => Promise<void>>
}>

// The programs of testdata/engine that the promises are tried with.
export type Files = Readonly<{ bookmarks: File; drafts: File; notes: File }>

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
  await put('Note', note)
  await put('Note', { ...note, id: 31 })
  await put('Draft', { id: 41, owner: mia, reviewer: ben, writer: ana, title: 'Old', mark: null, kind: null })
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

// All that is stored, in one order. What a save may change is then said in full.
export type State = { tables: Record<string, Row[]>; requests: string[] }
export const state = async ({ rows, requests }: World): Promise<State> => {
  const all = ['Team', 'TeamMember', 'Bookmark', 'Draft', 'Note'].map(async (table) => [table, (await rows(table)).sort((a, b) => Number(a.id) - Number(b.id))])
  return { tables: Object.fromEntries(await Promise.all(all)), requests: (await requests()).sort() }
}
const after = ({ tables, requests }: State, table: string, id: number, sets: Row, request: string): State => ({
  tables: { ...tables, [table]: tables[table].map((row) => row.id === id ? { ...row, ...sets } : row) },
  requests: [...requests, request].sort(),
})

// updateNote sets two fields. Where a save of it breaks, both are stored with the number, or none of it is.
const note = { id: 30, owner: mia, title: 'Old', body: 'Long' }
const noted = ({ notes: file }: Files, hooks: Hooks) => {
  const procedure = file.procedure('updateNote')!
  const at = (name: string) => procedure.table.fields.findIndex((field) => field.name === name)
  return {
    read: () => hooks.read(file, procedure, mia, note.id),
    save: (found: Found, title: string, body: string, request: string) => hooks.save(file, procedure, mia, note.id, [[at('title'), title], [at('body'), body]], held(procedure, found), request),
  }
}

// Lets `change` in front of the one thing with this place that a tool sends. The tool goes on once the change is stored, or the database says that it waits for the tool. If neither comes, or the change is still not stored once the tool is done, the test fails.
const cutsIn = ({ blocked, patience }: World, place: number, change: () => Promise<void>) => {
  let sent = 0
  let came: Promise<void> | undefined
  let went: 'stored' | 'waiting' | undefined
  const soon = async <T>(what: Promise<T>): Promise<T> => {
    let late: NodeJS.Timeout | undefined
    const never = new Promise<never>((_, fails) => { late = setTimeout(() => fails(new Error('it never came')), patience) })
    return Promise.race([what, never]).finally(() => clearTimeout(late))
  }
  return {
    step: async () => {
      if (sent++ !== place) return
      came = change()
      went = await soon(Promise.race([came.then(() => 'stored' as const), blocked().then(() => 'waiting' as const)]))
    },
    // Whether there was such a place, and whether the change was stored before the tool went on. A tool may have swallowed the error above, so it is asked for here. The change is through after this.
    done: async () => {
      assert.ok(came === undefined || went !== undefined, 'the change was neither stored nor waiting, so nothing was tried')
      await soon(came ?? Promise.resolve()).catch((cause) => assert.fail(`the change is still not stored: ${cause}`))
      return { more: came !== undefined, stored: went === 'stored' }
    },
  }
}

// What a save comes to where it may break. When it throws, nobody can tell.
const told = (save: Promise<number>): Promise<number> => save.catch(() => UNKNOWN)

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
      const before = await state(world)
      assert.equal(await save(mia, await read(mia), title, `r${n}`), SAVED)
      assert.deepEqual(await state(world), after(before, 'Bookmark', article, { title }, `r${n}`))
    }
  }],

  ['a save stores two fields', async (world, files) => {
    await fill(world)
    const { read, save } = noted(files, world.hooks)
    const before = await state(world)
    assert.equal(await save(await read(), 'New', '', 'r'), SAVED)
    assert.deepEqual(await state(world), after(before, 'Note', note.id, { title: 'New', body: '' }, 'r'))
  }],

  ['a save that breaks halfway stores all of it or nothing', async (world, files) => {
    await fill(world)
    assert.notEqual(world.halfway.length, 0)
    for (const [n, hooks] of world.halfway.entries()) {
      const { read, save } = noted(files, hooks)
      const before = await state(world)
      const came = await told(save(await read(), `New ${n}`, `Body ${n}`, `r${n}`))
      const now = await state(world)
      const all = after(before, 'Note', note.id, { title: `New ${n}`, body: `Body ${n}` }, `r${n}`)
      assert.ok(came === FAILED || came === UNKNOWN, `it said ${came}`)
      assert.deepEqual(now, came === UNKNOWN && now.requests.includes(`r${n}`) ? all : before)
    }
  }],

  ...stops.map(([what, me, does]) => [`a save stops, and nothing is written: ${what}`, async (world: World, files: Files) => {
    await fill(world)
    const { read, save } = named(world, files)
    const found = await read(me)
    await does(world)
    const before = await state(world)
    assert.equal(await save(me, found, 'New', 'r'), CHANGED)
    assert.deepEqual(await state(world), before)
  }] as const),

  ...passes.map(([what, me, does]) => [`a save goes through: ${what}`, async (world: World, files: Files) => {
    await fill(world)
    const { read, save } = named(world, files)
    const found = await read(me)
    await does(world)
    const before = await state(world)
    assert.equal(await save(me, found, 'New', 'r'), SAVED)
    assert.deepEqual(await state(world), after(before, 'Bookmark', article, { title: 'New' }, 'r'))
  }] as const),

  ['a save asks for the right to read and the right to change', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    const before = await state(world)
    for (const me of [ben, cleo, dan]) assert.equal(await save(me, await read(me), 'New', `r${me}`), CHANGED, `person ${me}`)
    assert.deepEqual(await state(world), before)
  }],

  ['a save stops for who may still change the row and no longer read it', async (world, { drafts }) => {
    await fill(world)
    const draft = { id: 40, owner: mia, reviewer: dan, writer: dan, title: 'Old', mark: null, kind: null }
    const procedure = drafts.procedure('updateDraft')!
    const title = procedure.table.fields.findIndex(({ name }) => name === 'title')
    const save = (found: Found, request: string) => world.hooks.save(drafts, procedure, dan, 40, [[title, 'New']], held(procedure, found), request)
    await world.put('Draft', draft)
    const found = await world.hooks.read(drafts, procedure, dan, 40)
    await world.put('Draft', { ...draft, reviewer: null })
    const before = await state(world)
    assert.equal(await save(found, 'r'), CHANGED)
    assert.deepEqual(await state(world), before)
    await world.put('Draft', draft)
    assert.equal(await save(found, 'r'), SAVED)
  }],

  ['of two saves that read the same, one goes through', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    for (let n = 0; n < 20; n++) {
      const found = await read(mia)
      const before = await state(world)
      const titles = [`One ${n}`, `Two ${n}`]
      const came = await Promise.all(titles.map((title) => save(mia, found, title, title)))
      assert.deepEqual([...came].sort(), [SAVED, CHANGED])
      const title = titles[came.indexOf(SAVED)]
      assert.deepEqual(await state(world), after(before, 'Bookmark', article, { title }, title))
    }
  }],

  ...([
    ['the row changes', mia, ({ put }) => put('Bookmark', { ...old, owner: dan, title: 'B', url: 'B' })],
    ['the row goes', mia, ({ drop }) => drop('Bookmark', article)],
    ['the row comes', mia, ({ put }) => put('Bookmark', old)],
    ['a role is lost', ana, ({ drop }) => drop('TeamMember', 1)],
    ['the team goes', cleo, ({ drop }) => drop('Team', design)],
  ] as readonly Between[]).map(([what, me, change]) => [`whoever gets in front of a part of a read, it is still from one moment: ${what}`, async (world: World, files: Files) => {
    for (let place = 0, more = true; more; place++) {
      await fill(world)
      if (what === 'the row comes') await world.drop('Bookmark', article)
      const { read } = named(world, files)
      const before = await read(me)
      const cut = cutsIn(world, place, () => change(world))
      const found = await read(me, article, world.stepped(cut.step))
      const { stored, ...was } = await cut.done()
      more = was.more
      assert.notEqual(place + Number(more), 0, 'the tool never waits')
      // All of it, the presence too, is as it was before the change or as it is behind it. Only behind it, if the change was stored before the tool sent anything.
      const now = await read(me)
      if (more) assert.notDeepEqual(now, before)
      assert.ok((place === 0 && stored ? [now] : [before, now]).some((whole) => isDeepStrictEqual(found, whole)), `in front of part ${place + 1} it brought ${JSON.stringify(found)}`)
    }
  }] as const),

  ...([
    ['a new title', ({ put }) => put('Bookmark', { ...old, title: 'Theirs' })],
    ['a role that is lost', ({ put }) => put('TeamMember', member(1, ana, 'reader'))],
  ] as readonly (readonly [string, (world: World) => Promise<void>])[]).map(([what, change]) => [`whoever gets in front of a part of a save, it looks and stores in one step: ${what}`, async (world: World, files: Files) => {
    for (let place = 0, more = true; more; place++) {
      await fill(world)
      const { read, save } = named(world, files)
      const found = await read(ana)
      // What is stored once the change is in, unless it still has to wait for the tool.
      let then: State | undefined
      const cut = cutsIn(world, place, async () => { await change(world); then = await state(world) })
      const request = `r${place}`
      const came = await save(ana, found, 'New', request, world.stepped(cut.step))
      more = (await cut.done()).more
      assert.notEqual(place + Number(more), 0, 'the tool never waits')
      const late = then === undefined || then.requests.includes(request)
      assert.equal(came, late ? SAVED : CHANGED, `in front of part ${place + 1}`)
      // Nothing of the save may come after the change.
      if (then !== undefined) assert.deepEqual(await state(world), then)
    }
  }] as const),


  ['a request number saves once', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    assert.equal(await save(mia, await read(mia), 'New', 'same'), SAVED)
    const before = await state(world)
    assert.equal(await save(mia, await read(mia), 'Newer', 'same'), UNKNOWN)
    assert.deepEqual(await state(world), before)
    // Both read `New` and store it again, so nothing but the number can stop the second.
    const found = await read(mia)
    const came = await Promise.all([1, 2, 3].map(() => save(mia, found, 'New', 'twin')))
    assert.deepEqual([...came].sort(), [SAVED, UNKNOWN, UNKNOWN])
    assert.deepEqual(await state(world), { ...before, requests: ['same', 'twin'] })
  }],

  ['a read that breaks throws', async (world, files) => {
    await fill(world)
    await assert.rejects(named(world, files).read(mia, article, world.broken('read')))
  }],

  ['a save that breaks before it is sent writes nothing, and says that it failed', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    const before = await state(world)
    assert.equal(await told(save(mia, await read(mia), 'New', 'r', world.broken('save'))), FAILED)
    assert.deepEqual(await state(world), before)
  }],

  ['a save whose reply gets lost is not known, and its number saves no second time', async (world, files) => {
    await fill(world)
    const { read, save } = named(world, files)
    const before = await state(world)
    assert.equal(await told(save(mia, await read(mia), 'New', 'r', world.broken('reply'))), UNKNOWN)
    const stored = after(before, 'Bookmark', article, { title: 'New' }, 'r')
    assert.deepEqual(await state(world), stored)
    assert.equal(await save(mia, await read(mia), 'Newer', 'r'), UNKNOWN)
    assert.deepEqual(await state(world), stored)
  }],
]
