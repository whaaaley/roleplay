// Four programs in a Worker, for run.ts. `meanwhile` is SQL that another request would run between the read and the save, `times` how often.
// `breaks` says what goes wrong in the database: the read, the save before it is sent, or the reply of a save that was stored.
import { d1 } from '../hooks/database.ts'
import { ask, start } from '../hooks/drive.ts'
import type { Hooks } from '../hooks/interface.ts'
import { broken, type Breaks } from './broken.ts'
import module from './engine.wasm'
import bookmarks from './bookmarks.program'
import drafts from './drafts.program'
import forms from './forms.program'
import notes from './notes.program'

const others = start(module, drafts)
const odd = start(module, forms)
const apps = {
  setsTwoRows: odd, setsAndForgets: odd, savesAndHides: odd, givesTheId: odd, givesTheKind: odd, setsUnseen: odd, neverLooks: odd,
  readDraft: others, updateBookmark: start(module, bookmarks), updateDraft: others, updateNote: start(module, notes),
}

type Asked = { procedure?: keyof typeof apps; me: number; id: number; title: string; body?: string; request: string; meanwhile?: string; times?: number; breaks?: Breaks }

export default {
  async fetch(request: Request, env: { DB: D1Database }): Promise<Response> {
    const asked = await request.json<Asked>()
    const tool = d1(broken(env.DB, asked.breaks))
    let reads = 0
    // What each save came to, in order.
    const saves: number[] = []
    const hooks: Hooks = {
      read: async (...given) => {
        const found = await tool.read(...given)
        if (asked.meanwhile !== undefined && reads < (asked.times ?? 1)) await env.DB.prepare(asked.meanwhile).run()
        reads++
        return found
      },
      save: async (...given) => {
        const outcome = await tool.save(...given)
        saves.push(outcome)
        return outcome
      },
    }
    const { procedure = 'updateBookmark', me, id, title, body, request: number } = asked
    const answer = await ask(apps[procedure], hooks, procedure, me, { id, newTitle: title, newBody: body, one: title, two: body }, number)
    return Response.json({ answer, reads, saves })
  },
}
