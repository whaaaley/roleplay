// Carries what the core asks for to the hooks, and their answers back. Each number below is the core's.
// It decides one thing by itself: when a hook throws, nothing was written, and the answer is Failed.
import { exact, type Facts, readBookmark, saveTitle, text } from './database.ts'

export type Core = {
  found: (me: bigint, id: bigint, newTitle: number, there: number, owner: bigint, teamOwner: bigint, role: number, url: number) => [number, bigint, number, number]
  saved: (outcome: number, tries: number) => number
}

export type Hooks = { readBookmark: typeof readBookmark; saveTitle: typeof saveTitle }
export type Answer = { kind: 'NotFound' } | { kind: 'Refused' } | { kind: 'Failed' } | { kind: 'NotKnown' } | { kind: 'Worked'; id: number; title: string; url: string }

// `me` is 0 for a visitor. The core sees each text as its place in `texts`.
const drive = async (core: Core, hooks: Hooks, db: D1Database, me: number, id: number, newTitle: string, request: string): Promise<Answer> => {
  for (let tries = 1; ; tries++) {
    const facts: Facts = await hooks.readBookmark(db, me, id)
    const texts = [newTitle, facts.url]
    const [code, row, title, url] = core.found(BigInt(me), BigInt(id), 0, Number(facts.there), BigInt(facts.owner), BigInt(facts.teamOwner), facts.role, 1)
    if (code === 0) return { kind: 'NotFound' }
    if (code === 1) return { kind: 'Refused' }

    const next = core.saved(await hooks.saveTitle(db, me, Number(row), texts[title], facts, request), tries)
    if (next === 0) return { kind: 'Worked', id: Number(row), title: texts[title], url: texts[url] }
    if (next === 2) return { kind: 'Failed' }
    if (next === 3) return { kind: 'NotKnown' }
  }
}

export const updateBookmark = async (core: Core, hooks: Hooks, db: D1Database, me: number, id: number, newTitle: string, request: string): Promise<Answer> => {
  try {
    return await drive(core, hooks, db, exact(me), exact(id), text(newTitle), text(request))
  } catch {
    return { kind: 'Failed' }
  }
}
