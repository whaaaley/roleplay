// A tool that somebody gets in front of between its read and its save, and that counts what it is asked.
import { type Hooks, UNKNOWN } from '../hooks/interface.ts'

export type Counts = { reads: number; saves: number[] }

// `meanwhile` is what another request does behind each of the first `times` reads. `saves` is what each save came to, in order, where an error counts as UNKNOWN.
export const counted = (tool: Hooks, meanwhile?: () => Promise<void>, times = 1): { hooks: Hooks; counts: Counts } => {
  const counts: Counts = { reads: 0, saves: [] }
  return {
    counts,
    hooks: {
      read: async (...given) => {
        const found = await tool.read(...given)
        if (meanwhile !== undefined && counts.reads < times) await meanwhile()
        counts.reads++
        return found
      },
      save: async (...given) => {
        try {
          const outcome = await tool.save(...given)
          counts.saves.push(outcome)
          return outcome
        } catch (error) {
          counts.saves.push(UNKNOWN)
          throw error
        }
      },
    },
  }
}
