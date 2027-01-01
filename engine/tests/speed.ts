// How long the engine takes to decide, beside the WebAssembly that the first trial made for this one procedure by hand. Neither asks a database here.
import { readFileSync } from 'node:fs'
import { updateBookmark } from '../../core/hooks/drive.ts'
import { ask, start } from '../hooks/drive.ts'

const here = (path: string) => readFileSync(new URL(path, import.meta.url))
const bytes = here('../build/bookmarks.program')
const app = start(new WebAssembly.Module(here('../build/engine.wasm')), new Uint8Array(bytes).buffer)
const { engine, file } = app
const trial = new WebAssembly.Instance(new WebAssembly.Module(here('../build/updateBookmark.wasm'))).exports as unknown as {
  found: (me: bigint, id: bigint, newTitle: number, there: number, owner: bigint, teamOwner: bigint, role: number, url: number) => number[]
}
const { code } = file.procedures.get('updateBookmark')!

const calls = 1_000_000
let sum = 0
const time = (one: (n: number) => number[]): number => {
  const begins = process.hrtime.bigint()
  for (let n = 0; n < calls; n++) sum += one(n)[0]
  return Number(process.hrtime.bigint() - begins) / calls
}
// An owner, an editor, a reader and a stranger by turns.
const byHand = (n: number) => trial.found(BigInt(n % 4 + 1), 20n, 0, 1, 1n, 9n, [0, 2, 1, 0][n % 4], 1)
const inEngine = (n: number) => engine.found(code, 1, [1, 8, 4, 0][n % 4])
const middle = (one: (n: number) => number[]): string => {
  time(one)
  return Array.from({ length: 9 }, () => time(one)).sort((a, b) => a - b)[4].toFixed(0)
}
console.log(`one decision: ${middle(inEngine)} ns in the engine, ${middle(byHand)} ns by hand. By hand it takes four numbers of 64 bits, which cost most of it on the way from JavaScript`)

if (sum === 0) throw new Error('nothing was decided')

// A whole request of the owner, with hooks that answer at once.
const db = {} as D1Database
const requests = 200_000
const whole = async (one: () => Promise<{ kind: string }>): Promise<number> => {
  const begins = process.hrtime.bigint()
  for (let n = 0; n < requests; n++) if ((await one()).kind !== 'Worked') throw new Error('it did not work')
  return Number(process.hrtime.bigint() - begins) / requests
}
const wholeMiddle = async (one: () => Promise<{ kind: string }>): Promise<string> => {
  const all: number[] = []
  for (let n = 0; n < 10; n++) all.push(await whole(one))
  return (all.slice(1).sort((a, b) => a - b)[4] / 1000).toFixed(1)
}
const found = { there: true, facts: 1, row: [20, 'Old', 'https://a.example'] }
const hooks = { read: async () => found, save: async () => 0 }
const facts = { there: true, owner: 1, teamOwner: 9, role: 0, url: 'https://a.example', row: null }
const trialHooks = { readBookmark: async () => facts, saveTitle: async () => 0 }
const inEngineAll = await wholeMiddle(() => ask(app, hooks, db, 'updateBookmark', 1, { id: 20, newTitle: 'New' }, 'r'))
const byHandAll = await wholeMiddle(() => updateBookmark(trial as never, trialHooks, db, 1, 20, 'New', 'r'))
console.log(`one request without a database: ${inEngineAll} µs with the engine, ${byHandAll} µs by hand`)
