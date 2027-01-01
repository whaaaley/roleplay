// Four programs in a Worker, for run.ts. `meanwhile` is SQL that another request would run between the read and the save, `times` how often.
// `breaks` says what goes wrong in the database: the read, the save before it is sent, or the reply of a save that was stored.
import { ask, start, type Hooks } from '../hooks/drive.ts'
import { read, save } from '../hooks/database.ts'
import module from './engine.wasm'
import bookmarks from './bookmarks.program'
import drafts from './drafts.program'
import forms from './forms.program'
import notes from './notes.program'

const others = start(module, drafts)
const odd = start(module, forms)
const apps = {
  setsTwoRows: odd, setsAndForgets: odd, savesAndHides: odd, givesTheId: odd, neverLooks: odd,
  readDraft: others, updateBookmark: start(module, bookmarks), updateDraft: others, updateNote: start(module, notes),
}

type Asked = { procedure?: keyof typeof apps; me: number; id: number; title: string; body?: string; request: string; meanwhile?: string; times?: number; breaks?: 'read' | 'save' | 'reply' }

const broken = (db: D1Database, breaks: Asked['breaks']): D1Database => ({
  prepare: (sql: string) => {
    if ((breaks === 'read' && sql.startsWith('SELECT')) || (breaks === 'save' && sql.startsWith('INSERT'))) throw new Error('the database is away')
    return db.prepare(sql)
  },
  batch: async (statements: D1PreparedStatement[]) => {
    const results = await db.batch(statements)
    if (breaks === 'reply') throw new Error('the reply got lost')
    return results
  },
}) as unknown as D1Database

export default {
  async fetch(request: Request, env: { DB: D1Database }): Promise<Response> {
    const asked = await request.json<Asked>()
    let reads = 0
    // What each save came to, in order.
    const saves: number[] = []
    const hooks: Hooks = {
      read: async (...given) => {
        const found = await read(...given)
        if (asked.meanwhile !== undefined && reads < (asked.times ?? 1)) await env.DB.prepare(asked.meanwhile).run()
        reads++
        return found
      },
      save: async (...given) => {
        const outcome = await save(...given)
        saves.push(outcome)
        return outcome
      },
    }
    const { procedure = 'updateBookmark', me, id, title, body, request: number } = asked
    const came = await ask(apps[procedure], hooks, broken(env.DB, asked.breaks), procedure, me, { id, newTitle: title, newBody: body, one: title, two: body }, number)
    const answer = came.kind === 'Worked' ? { kind: came.kind, ...came.fields } : came
    return Response.json({ answer, reads, saves })
  },
}
