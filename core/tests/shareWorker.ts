// The second trial in a Worker, for share.ts. `meanwhile` is SQL, in one transaction, that another request would run between the read and the save, `times` how often.
// `breaks` says what goes wrong in the database: the read, the save before it is sent, the messages in the middle of it, or the reply of a save that was stored.
import { sendShare, type ShareCore, type ShareHooks } from '../hooks/shareDrive.ts'
import { readShare, saveShares } from '../hooks/shareDatabase.ts'
import module from './sendShare.wasm'

const core = new WebAssembly.Instance(module, {}).exports as unknown as ShareCore

type Asked = { me: number; id: number; friends: number[]; message: string; request: string; meanwhile?: string; times?: number; breaks?: 'read' | 'save' | 'middle' | 'reply' }

const broken = (db: D1Database, breaks: Asked['breaks']): D1Database => ({
  prepare: (sql: string) => {
    if ((breaks === 'read' && sql.startsWith('SELECT')) || (breaks === 'save' && sql.startsWith('INSERT'))) throw new Error('the database is away')
    return db.prepare(breaks === 'middle' ? sql.replace('INTO note (request,', 'INTO note (nowhere,') : sql)
  },
  batch: async (statements: D1PreparedStatement[]) => {
    const results = await db.batch(statements)
    if (breaks === 'reply' && statements.length === 3 && (results[0].meta.changes ?? 0) > 0) throw new Error('the reply got lost')
    return results
  },
}) as unknown as D1Database

export default {
  async fetch(request: Request, env: { DB: D1Database }): Promise<Response> {
    const asked = await request.json<Asked>()
    let reads = 0
    // What each save came to, in order.
    const saves: number[] = []
    const hooks: ShareHooks = {
      readShare: async (...given) => {
        const facts = await readShare(...given)
        if (asked.meanwhile !== undefined && reads < (asked.times ?? 1)) await env.DB.batch(asked.meanwhile.split(';').map((line) => env.DB.prepare(line)))
        reads++
        return facts
      },
      saveShares: async (...given) => {
        const outcome = await saveShares(...given)
        saves.push(outcome)
        return outcome
      },
    }
    const answer = await sendShare(core, hooks, broken(env.DB, asked.breaks), asked.me, asked.id, asked.friends, asked.message, asked.request)
    return Response.json({ answer, reads, saves })
  },
}
