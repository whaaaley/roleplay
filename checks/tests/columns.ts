// Tries in SQLite what docs/migrations.md says about it: a table others point to can't be rebuilt, columns can be changed one by one with their rules taken off first, a break undoes all of it, a file that ran does nothing the second time, only one release is at work, and a version that may not answer writes nothing.
// Each try says what has to be there afterwards.
import assert from 'node:assert/strict'
import { DatabaseSync } from 'node:sqlite'
import { test } from 'node:test'

type Row = Record<string, string | number | null>
type Batch = [steps: string[], end: string]
type Want = { action?: string; start?: string; refuses?: string[]; later?: Batch[] } & { rows?: Record<string, Row[] | undefined> }

const WORKS = 'works'
const rule = (when: string, holds: string) => `CREATE TRIGGER note_size_${when} BEFORE ${when} ON note WHEN (new.size ${holds}) IS NOT 1 BEGIN SELECT RAISE(ABORT, 'always'); END`
const ALWAYS = ['INSERT', 'UPDATE'].map((when) => rule(when, '> 0'))
const tables = (action: string) => `CREATE TABLE person(id INTEGER PRIMARY KEY);
CREATE TABLE note(id INTEGER PRIMARY KEY, title TEXT, size INTEGER, owner INTEGER REFERENCES person(id));
CREATE UNIQUE INDEX note_title ON note(title);
${ALWAYS.join(';')};
CREATE TABLE part(id INTEGER PRIMARY KEY, note INTEGER REFERENCES note(id) ${action});
CREATE TABLE release(history TEXT, serves TEXT, beside TEXT, name TEXT, step TEXT, until INTEGER, place INTEGER);
CREATE TABLE stop(why NOT NULL);
CREATE TABLE which(uses TEXT, name TEXT, step TEXT);
CREATE TABLE cut(at INTEGER, turn INTEGER);
CREATE TABLE click(number INTEGER PRIMARY KEY);
INSERT INTO person VALUES(5);
INSERT INTO note VALUES(1,'long',3,5),(2,'short',4,NULL);
INSERT INTO part VALUES(7,1);
INSERT INTO release VALUES('one','old',NULL,NULL,NULL,NULL,NULL);`
const NOTES: Row[] = [{ id: 1, title: 'long', size: 3, owner: 5 }, { id: 2, title: 'short', size: 4, owner: null }]
const PARTS: Row[] = [{ id: 7, note: 1 }]

const all = (db: DatabaseSync, sql: string): Row[] => db.prepare(sql).all().map((row) => ({ ...row }) as Row)

// Every table with its rows, and what else the database was told.
const allOf = (db: DatabaseSync) => ({
  rows: Object.fromEntries(all(db, "SELECT name FROM sqlite_schema WHERE type = 'table'").map(({ name }) => [name, all(db, `SELECT * FROM ${name} ORDER BY 1`)])),
  told: all(db, 'SELECT type, name, sql FROM sqlite_schema ORDER BY type, name'),
})

// Runs the steps as one batch, and says how that ended. One that fails is undone.
const batch = (db: DatabaseSync, steps: string[]): string => {
  try {
    for (const step of ['BEGIN', 'PRAGMA defer_foreign_keys=ON', ...steps, 'COMMIT']) db.exec(step)
    return WORKS
  } catch (error) {
    if (db.isTransaction) db.exec('ROLLBACK')
    return String(error)
  }
}

// Runs the steps, and then each batch in later. If one fails, all has to be as before it. At the end these rows have to be there and no others, and each write in refuses has to fail.
const run = (name: string, steps: string[], end = WORKS, { action = '', start = '', refuses = [], later = [], rows = {} }: Want = {}) => test(name, () => {
  const db = new DatabaseSync(':memory:')
  db.exec(tables(action) + start)
  for (const [one, want] of [[steps, end] as Batch, ...later]) {
    const before = allOf(db)
    const came = batch(db, one)
    assert.ok(came.includes(want), `it should end with ${want}: ${came}`)
    if (came !== WORKS) assert.deepEqual(allOf(db), before, 'it failed, and something is different')
  }
  if (end !== WORKS && !later.length) return
  const left = allOf(db).rows
  for (const [table, want] of Object.entries({ note: NOTES, part: PARTS, ...rows })) assert.deepEqual(left[table], want, table)
  assert.deepEqual(all(db, 'PRAGMA foreign_key_check'), [], 'something points nowhere')
  // 19 is what SQLite says for a rule that was broken, in the last eight bits.
  for (const write of refuses) assert.throws(() => db.exec(write), (error: Error & { errcode?: number }) => ((error.errcode ?? 0) & 255) === 19, write)
})

const change = (to: (row: Row) => Row): Row[] => NOTES.map((row) => ({ ...row, ...to(row) }))
const without = (gone: string): Row[] => NOTES.map((row) => Object.fromEntries(Object.entries(row).filter(([field]) => field !== gone)))
const BUILD = ['CREATE TABLE next(id INTEGER PRIMARY KEY, title TEXT, size INTEGER, owner INTEGER)', 'INSERT INTO next SELECT * FROM note', 'DROP TABLE note', 'ALTER TABLE next RENAME TO note']
const OFF = ['DROP INDEX note_title', 'DROP TRIGGER note_size_INSERT', 'DROP TRIGGER note_size_UPDATE']
const UNIQUE = 'CREATE UNIQUE INDEX note_title ON note(title)'
const ON = [UNIQUE, ...ALWAYS]
const TEXT = [UNIQUE, ...['INSERT', 'UPDATE'].map((when) => rule(when, "<> ''"))]
const BAD = ['UPDATE note SET size = NULL WHERE id = 1', "INSERT INTO note(id, title) VALUES(3, 'none')", 'UPDATE note SET title = (SELECT title FROM note WHERE id = 2) WHERE id = 1']
const TYPE = ['ALTER TABLE note ADD COLUMN next TEXT', 'UPDATE note SET next = CAST(size AS TEXT)', 'ALTER TABLE note DROP COLUMN size', 'ALTER TABLE note RENAME COLUMN next TO size']
const SWAP = "UPDATE note SET title = CASE id WHEN 1 THEN 'short' ELSE 'long' END"
const look = (holds: string, table = 'release') => `INSERT INTO stop SELECT CASE WHEN (SELECT ${holds} FROM ${table}) THEN 1 END`
const guard = (version: string) => look(`'${version}' IN (serves, beside)`)

run('built anew', BUILD, 'FOREIGN KEY')
run('built anew, and the database removes parts', BUILD, WORKS, { action: 'ON DELETE CASCADE', rows: { part: [] } })
run('built anew, and the database clears fields', BUILD, WORKS, { action: 'ON DELETE SET NULL', rows: { part: [{ id: 7, note: null }] } })
run('cut', ['UPDATE note SET title = substr(title, 1, 2)'], WORKS, { rows: { note: change(({ title }) => ({ title: String(title).slice(0, 2) })) } })
run('cut, and two become the same', ["UPDATE note SET title = ''"], 'UNIQUE')
run('another type, with a rule on the field', TYPE, 'error in trigger')
run('another type, with the rules off and on again', [...OFF, ...TYPE, ...TEXT], WORKS, { refuses: [...BAD, "UPDATE note SET size = '' WHERE id = 1"], rows: { note: change(({ size }) => ({ size: String(size) })) } })
run('take away a field that is unique', ['ALTER TABLE note DROP COLUMN title'], 'error in index')
run('take away a field that is unique, with the rules off and on again', [...OFF, 'ALTER TABLE note DROP COLUMN title', ...ALWAYS], WORKS, { refuses: BAD.slice(0, 1), rows: { note: without('title') } })
run('swap two that are unique', [SWAP], 'UNIQUE')
run('swap two that are unique, with the rules off and on again', [...OFF, SWAP, ...ON], WORKS, { refuses: [...BAD, 'UPDATE note SET size = 0'], rows: { note: change(({ id }) => ({ title: id === 1 ? 'short' : 'long' })) } })
run('take a reference away', ['ALTER TABLE note DROP COLUMN owner'], WORKS, { rows: { note: without('owner') } })
run('a new reference', ['ALTER TABLE note ADD COLUMN writer INTEGER REFERENCES person(id)', 'UPDATE note SET writer = owner'], WORKS, { rows: { note: change(({ owner }) => ({ writer: owner })) } })
run('another name', ['ALTER TABLE note RENAME TO page'], WORKS, { rows: { note: undefined, page: NOTES } })
run('another name, and still pointed to', ['ALTER TABLE note RENAME TO page', 'DELETE FROM page WHERE id = 1'], 'FOREIGN KEY')
run('a rule holds for each write', ['UPDATE note SET size = 0'], 'always')
run('a rule holds for nothing as well', ['UPDATE note SET size = NULL'], 'always')
run('a rule holds for a new row without a value', ["INSERT INTO note(id, title) VALUES(3, 'none')"], 'always')
run("the rules are put on, and a row doesn't fit", [...OFF, 'UPDATE note SET size = NULL WHERE id = 2', ...ON, 'INSERT INTO stop SELECT NULL FROM note WHERE (size > 0) IS NOT 1'], 'NOT NULL')

const WRITE = "UPDATE note SET title = 'x' WHERE id = 1"
const WRITTEN = change(({ id, title }) => ({ title: id === 1 ? 'x' : title }))
run('a version that may answer writes', [guard('old'), WRITE], WORKS, { rows: { note: WRITTEN } })
run('a version that may not answer writes', [guard('new'), WRITE], 'NOT NULL')
run('a break in the last line', [...OFF, ...TYPE, 'DELETE FROM part', "UPDATE release SET history = 'two'", 'INSERT INTO stop VALUES(NULL)'], 'NOT NULL')

// The row that says how things stand. Each step of a release looks for its own name and how far it is, and changes the row in the same batch. Times are seconds.
type Release = { name?: string; step?: string; place?: number }
const row = (history: string, serves: string | null, { name, step, place }: Release = {}): Row[] => [{ history, serves, beside: null, name: name ?? null, step: step ?? null, until: null, place: place ?? null }]
const at = (name: string, step: string, { serves = 'NULL', until = 'NULL', history = 'one' } = {}) => `UPDATE release SET history = '${history}', serves = ${serves}, name = '${name}', step = '${step}', until = ${until};`
const take = (name: string) => [look('name IS NULL'), `UPDATE release SET name = '${name}', step = 'begun'`]
const ask = (name: string, now: number) => [look(`name IS '${name}' AND step = 'closed' AND serves IS NULL`), `UPDATE release SET step = 'asks', until = ${now + 60}`]
const place = (name: string, now: number) => [look(`name IS '${name}' AND step = 'asks' AND ${now} < until`), "UPDATE release SET step = 'place', place = until - 60, until = NULL"]
const aside = (old: string, name: string, now: number) => [look(`name IS '${old}' AND step = 'asks' AND ${now} >= until`), `UPDATE release SET name = '${name}', step = 'aside', until = NULL`]
const live = (name: string, version: string, history: string) => [look(`name IS '${name}' AND history = '${history}'`), `UPDATE release SET serves = '${version}', step = 'open'`]
const done = (name: string) => [look(`name IS '${name}' AND step = 'open'`), 'UPDATE release SET name = NULL, step = NULL']
// A whole file: its first line, what it does, and the new history as its last line.
const file = (name: string) => [look(`name IS '${name}' AND step = 'place' AND history = 'one' AND serves IS NULL`), ...OFF, "UPDATE note SET title = title || '!'", ...ON, "UPDATE release SET history = 'two', step = 'ran'"]
const LONGER = change(({ title }) => ({ title: `${title}!` }))
const READY = at('A', 'place')
const FAILS = 'NOT NULL'

run('a file runs', file('A'), WORKS, { start: READY, refuses: BAD, rows: { note: LONGER, release: row('two', null, { name: 'A', step: 'ran' }) } })
run('the same file a second time', file('A'), WORKS, { start: READY, later: [[file('A'), FAILS]], rows: { note: LONGER, release: row('two', null, { name: 'A', step: 'ran' }) } })
run('the same file a second time, by a release that has the place', file('A'), WORKS, { start: READY, later: [[[at('B', 'place', { history: 'two' })], WORKS], [file('B'), FAILS]], rows: { note: LONGER, release: row('two', null, { name: 'B', step: 'place' }) } })
run('a file breaks in its last line and runs again', [...file('A'), 'INSERT INTO stop VALUES(NULL)'], FAILS, { start: READY, later: [[file('A'), WORKS]], rows: { note: LONGER, release: row('two', null, { name: 'A', step: 'ran' }) } })
run('a file, and the app is open', file('A'), FAILS, { start: at('A', 'place', { serves: "'old'" }) })
run("a file, and the place isn't known", file('A'), FAILS, { start: at('A', 'asks', { until: '60' }) })
run('a file of a release that was pushed aside', file('A'), FAILS, { start: at('B', 'place') })
run('two releases want the row', take('A'), WORKS, { later: [[take('B'), FAILS]], rows: { release: row('one', 'old', { name: 'A', step: 'begun' }) } })
run('a second one comes while the first asks for the place', ask('A', 0), WORKS, { start: at('A', 'closed'), later: [[take('B'), FAILS], [place('A', 5), WORKS]], rows: { release: row('one', null, { name: 'A', step: 'place', place: 0 }) } })
run('a release dies while it asks for the place', ask('A', 0), WORKS, { start: at('A', 'closed'), later: [[aside('A', 'B', 59), FAILS], [place('A', 60), FAILS], [aside('A', 'B', 60), WORKS], [place('A', 61), FAILS], [live('B', 'old', 'one'), WORKS], [done('B'), WORKS]], rows: { release: row('one', 'old') } })
run('after going back, the old release wakes up', place('A', 200), FAILS, { start: at('A', 'asks', { until: '60' }), later: [[ask('A', 200), FAILS], [file('A'), FAILS], [take('C'), FAILS], [aside('A', 'G', 200), WORKS], [aside('A', 'H', 200), FAILS], [place('A', 201), FAILS], [file('A'), FAILS]], rows: { release: row('one', null, { name: 'G', step: 'aside' }) } })
const close = (name: string, now: number) => [look(`name IS NULL AND ${now} - place < 23 * 3600`), `UPDATE release SET name = '${name}', step = 'back', serves = NULL`]
run('going back, too late and in time', close('G', 23 * 3600), FAILS, { start: "UPDATE release SET place = 0, history = 'two', serves = 'new';", later: [[close('G', 23 * 3600 - 1), WORKS], [[guard('new'), WRITE], FAILS]], rows: { release: row('two', null, { name: 'G', step: 'back', place: 0 }) } })
const over = (old: string, name: string, now: number) => [look(`name IS '${old}' AND step = 'ran' AND serves IS NULL AND ${now} - place < 23 * 3600`), `UPDATE release SET name = '${name}', step = 'back'`]
const PLACED = 'UPDATE release SET place = 0;'
run("going back when the new version doesn't go live", close('G', 60), FAILS, { start: at('A', 'ran', { history: 'two' }) + PLACED, later: [[over('B', 'G', 60), FAILS], [over('A', 'G', 23 * 3600), FAILS], [over('A', 'G', 60), WORKS], [over('A', 'H', 61), FAILS], [live('A', 'new', 'two'), FAILS], [take('C'), FAILS], [[guard('new'), WRITE], FAILS]], rows: { release: row('two', null, { name: 'G', step: 'back', place: 0 }) } })
run("going back takes over a release whose file didn't run", over('A', 'G', 60), FAILS, { start: READY + PLACED })

// The tiny database that says which one counts. Here it is a table beside the others. That a database is only opened after a decision for it is the order of the steps, which no single statement can show.
const begin = (name: string) => [look('name IS NULL', 'which'), `UPDATE which SET name = '${name}'`]
const next = (old: string, name: string) => [look(`name IS '${old}'`, 'which'), `UPDATE which SET name = '${name}'`]
const decide = (name: string, uses: string, now = 0) => [look(`name IS '${name}' AND step IS NULL AND ${now} < 60`, 'which'), `UPDATE which SET uses = '${uses}', step = 'decided'`]
const free = (name: string) => [look(`name IS '${name}' AND step = 'decided'`, 'which'), 'UPDATE which SET name = NULL, step = NULL']
const OLD = "INSERT INTO which VALUES('old',NULL,NULL);"
const one = (uses: string, name: string, step: string | null = null): Record<string, Row[]> => ({ which: [{ uses, name, step }] })
run('decided for the copy, and then for the old one', begin('G'), WORKS, { start: OLD, later: [[begin('H'), FAILS], [decide('G', 'copy'), WORKS], [decide('G', 'old'), FAILS]], rows: one('copy', 'G', 'decided') })
run('decided for the old one, and then for the copy', begin('G'), WORKS, { start: OLD, later: [[decide('G', 'old'), WORKS], [decide('G', 'copy'), FAILS]], rows: one('old', 'G', 'decided') })
run('a job that was pushed aside decides', begin('G'), WORKS, { start: OLD, later: [[next('G', 'H'), WORKS], [decide('G', 'old'), FAILS], [decide('G', 'copy'), FAILS], [next('G', 'I'), FAILS], [decide('H', 'copy'), WORKS]], rows: one('copy', 'H', 'decided') })
run('a job dies right after it decided, and another command comes', begin('G'), WORKS, { start: OLD, later: [[decide('G', 'old'), WORKS], [begin('C'), FAILS], [next('G', 'H'), WORKS], [decide('H', 'copy'), FAILS], [free('G'), FAILS], [begin('C'), FAILS], [free('H'), WORKS], [begin('C'), WORKS]], rows: one('old', 'C') })
run('the name goes out before anything is decided', begin('G'), WORKS, { start: OLD, later: [[free('G'), FAILS]], rows: one('old', 'G') })
run('a decision that arrives too late', begin('G'), WORKS, { start: OLD, later: [[decide('G', 'copy', 60), FAILS]], rows: one('old', 'G') })

// After going back, numbers from before one moment are refused. That moment is written once for each going back, which has a number of its own. A click brings its number, which is also the second it was drawn in.
const cutoff = (name: string, now: number, turn = 1) => [look(`name IS '${name}' AND serves IS NULL`), `DELETE FROM cut WHERE turn < ${turn}`, `INSERT INTO cut SELECT ${now}, ${turn} WHERE NOT EXISTS (SELECT 1 FROM cut)`]
const openBack = (name: string, version: string, turn = 1) => [look(`name IS '${name}' AND serves IS NULL AND EXISTS (SELECT 1 FROM cut WHERE turn = ${turn})`), `UPDATE release SET serves = '${version}', step = 'open'`]
const click = (number: number) => [guard('old'), look(`${number} >= (SELECT at FROM cut)`), `INSERT INTO click VALUES(${number})`]
const HELD = at('G', 'back')
run('a job dies before it opens the app, and the next one goes on', openBack('G', 'old'), FAILS, { start: HELD, later: [[cutoff('G', 100), WORKS], [cutoff('G', 200), WORKS], [openBack('G', 'old'), WORKS], [click(99), FAILS], [click(150), WORKS]], rows: { cut: [{ at: 100, turn: 1 }], click: [{ number: 150 }] } })
run('a job dies after it opened the app, and somebody has clicked', cutoff('G', 100), WORKS, { start: HELD, later: [[openBack('G', 'old'), WORKS], [click(150), WORKS], [cutoff('G', 200), FAILS], [openBack('G', 'old'), FAILS], [click(150), 'UNIQUE'], [done('G'), WORKS]], rows: { cut: [{ at: 100, turn: 1 }], click: [{ number: 150 }], release: row('one', 'old') } })
run('going back twice, and the first moment came along', openBack('G', 'old', 2), FAILS, { start: `${HELD}INSERT INTO cut VALUES(100, 1);`, later: [[cutoff('G', 200, 2), WORKS], [cutoff('G', 300, 2), WORKS], [openBack('G', 'old', 2), WORKS], [click(150), FAILS], [click(250), WORKS]], rows: { cut: [{ at: 200, turn: 2 }], click: [{ number: 250 }] } })
run('no version goes live, and the going back changes the tables itself', take('C'), FAILS, { start: at('G', 'closed'), later: [[ask('G', 0), WORKS], [place('G', 5), WORKS], [take('C'), FAILS], [file('G'), WORKS], [live('G', 'old', 'one'), FAILS], [live('G', 'mended', 'two'), WORKS], [done('G'), WORKS], [take('C'), WORKS]], rows: { note: LONGER, release: row('two', 'mended', { name: 'C', step: 'begun', place: 0 }) } })
run("a version that isn't the one opened writes, and opens itself", live('B', 'right', 'two'), WORKS, { start: at('B', 'ran', { history: 'two' }), later: [[done('B'), WORKS], [[guard('late'), WRITE], FAILS], [live('A', 'late', 'two'), FAILS], [[guard('right'), WRITE], WORKS]], rows: { note: WRITTEN, release: row('two', 'right') } })
run("a version is opened for tables that aren't there", live('A', 'new', 'two'), FAILS, { start: at('A', 'ran') })
const BOTH = [look("name IS 'A' AND history = 'one'"), "UPDATE release SET beside = 'new', step = 'both'"]
const ONLY = [look("name IS 'A' AND step = 'both'"), 'UPDATE release SET serves = beside, beside = NULL, name = NULL, step = NULL']
run('a release without other tables', take('A'), WORKS, { later: [[[guard('new'), WRITE], FAILS], [BOTH, WORKS], [[guard('old'), WRITE], WORKS], [[guard('new'), WRITE], WORKS], [ONLY, WORKS], [[guard('old'), WRITE], FAILS], [[guard('new'), WRITE], WORKS]], rows: { note: WRITTEN, release: row('one', 'new') } })
