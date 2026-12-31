// The trial in a Worker, for run.ts. `meanwhile` is SQL that another request would run between the read and the save, `times` how often.
// `breaks` says what goes wrong in the database: the read, the save before it is sent, or the reply of a save that was stored.
import { updateBookmark, type Core, type Hooks } from '../hooks/drive.ts'
import { readBookmark, saveTitle } from '../hooks/database.ts'
import module from './updateBookmark.wasm'

const core = new WebAssembly.Instance(module, {}).exports as unknown as Core

type Asked = { me: number; id: number; title: string; request: string; meanwhile?: string; times?: number; breaks?: 'read' | 'save' | 'reply' }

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
      readBookmark: async (db, me, id) => {
        const facts = await readBookmark(db, me, id)
        if (asked.meanwhile !== undefined && reads < (asked.times ?? 1)) await env.DB.prepare(asked.meanwhile).run()
        reads++
        return facts
      },
      saveTitle: async (...given) => {
        const outcome = await saveTitle(...given)
        saves.push(outcome)
        return outcome
      },
    }
    const answer = await updateBookmark(core, hooks, broken(env.DB, asked.breaks), asked.me, asked.id, asked.title, asked.request)
    return Response.json({ answer, reads, saves })
  },
}
