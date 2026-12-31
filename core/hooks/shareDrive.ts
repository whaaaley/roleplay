// Carries what the core of `sendShare` asks for to the hooks, and their answers back. Each number below is the core's.
// It decides one thing by itself: when a hook throws, nothing was written, and the answer is Failed.
import { exact, known, text } from './database.ts'
import { readShare, saveShares, type Share } from './shareDatabase.ts'

export type ShareCore = {
  memory: WebAssembly.Memory
  found: (me: bigint, member: number, id: bigint, message: number, there: number, owner: bigint, title: number, url: number, count: number) => [number, number, number]
  saved: (outcome: number, tries: number) => number
}

export type ShareHooks = { readShare: typeof readShare; saveShares: typeof saveShares }
export type ShareAnswer = { kind: 'NotFound' | 'Done' | 'Failed' | 'NotKnown' } | { kind: 'Refused'; text: string }

// Where the lists lie in the core's memory, and how long one item is.
const FRIENDS = { at: 0, size: 16 }
const SHARES = { at: 1024, size: 32 }

// What the language does with a list before the procedure sees it: a double counts once, and then there are 1 to 50.
const cleaned = (friends: number[]): number[] => {
  const once = [...new Set(friends.map(exact))]
  if (once.length < 1 || once.length > 50) throw new RangeError('there are 1 to 50 friends')
  return once
}

// `me` is 0 for a visitor. All requests share one core. Nothing waits between filling its memory and reading the plan, so no other request gets in between.
const drive = async (core: ShareCore, hooks: ShareHooks, db: D1Database, me: number, id: number, friends: number[], message: string, request: string): Promise<ShareAnswer> => {
  for (let tries = 1; ; tries++) {
    const facts = await hooks.readShare(db, me, id, friends)
    const texts = [message, facts.bookmark?.title ?? '', facts.bookmark?.url ?? '']
    const isFriend = new Set(facts.friendships.map(({ other }) => other))

    const memory = new DataView(core.memory.buffer)
    friends.forEach((friend, n) => {
      memory.setBigInt64(FRIENDS.at + n * FRIENDS.size, BigInt(friend), true)
      memory.setInt32(FRIENDS.at + n * FRIENDS.size + 8, Number(isFriend.has(friend)), true)
    })
    const [code, title, url] = core.found(BigInt(me), Number(facts.member), BigInt(id), 0, Number(facts.bookmark !== null), BigInt(known(facts.bookmark?.owner ?? 0)), 1, 2, friends.length)
    if (code === 0) return { kind: 'NotFound' }
    if (code === 1) return { kind: 'Refused', text: 'You can share only with your friends.' }
    if (code === 2) return { kind: 'Refused', text: 'You may not do this.' }

    const shares = friends.map((_, n): Share => {
      const at = SHARES.at + n * SHARES.size
      return { bookmark: Number(memory.getBigInt64(at, true)), sender: Number(memory.getBigInt64(at + 8, true)), receiver: Number(memory.getBigInt64(at + 16, true)), message: texts[memory.getInt32(at + 24, true)] }
    })
    const next = core.saved(await hooks.saveShares(db, me, id, shares, texts[title], texts[url], facts, request), tries)
    if (next === 0) return { kind: 'Done' }
    if (next === 2) return { kind: 'Failed' }
    if (next === 3) return { kind: 'NotKnown' }
  }
}

export const sendShare = async (core: ShareCore, hooks: ShareHooks, db: D1Database, me: number, id: number, friends: number[], message: string, request: string): Promise<ShareAnswer> => {
  try {
    return await drive(core, hooks, db, exact(me), exact(id), cleaned(friends), text(message), text(request))
  } catch {
    return { kind: 'Failed' }
  }
}
