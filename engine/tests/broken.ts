// A D1 that breaks, and one that others get in front of.
// It breaks at the read, at the save before it is sent, behind a statement of the save, or at the reply of a save that was stored.
export type Breaks = 'read' | 'save' | 'reply' | { behind: number }

export const broken = (db: D1Database, breaks?: Breaks): D1Database => ({
  prepare: (sql: string) => {
    if ((breaks === 'read' && sql.startsWith('SELECT')) || (breaks === 'save' && sql.startsWith('INSERT'))) throw new Error('the database is away')
    return db.prepare(sql)
  },
  batch: async (statements: D1PreparedStatement[]) => {
    // A sum that is too large stops it there, with an error that the hooks know nothing of.
    if (typeof breaks === 'object') return db.batch(statements.toSpliced(breaks.behind, 0, db.prepare('SELECT abs(-9223372036854775807 - 1)')))
    const results = await db.batch(statements)
    if (breaks === 'reply') throw new Error('the reply got lost')
    return results
  },
}) as unknown as D1Database

// `step` runs in front of all that is sent to D1. A batch is sent once, and nobody gets in between its statements.
export const stepped = (db: D1Database, step: () => Promise<void>): D1Database => {
  const real = new WeakMap<object, D1PreparedStatement>()
  const wrapped = (statement: D1PreparedStatement): D1PreparedStatement => {
    const one = {
      bind: (...values: unknown[]) => wrapped(statement.bind(...values)),
      first: async () => { await step(); return statement.first() },
      all: async () => { await step(); return statement.all() },
      run: async () => { await step(); return statement.run() },
    }
    real.set(one, statement)
    return one as unknown as D1PreparedStatement
  }
  return {
    prepare: (sql: string) => wrapped(db.prepare(sql)),
    batch: async (statements: D1PreparedStatement[]) => { await step(); return db.batch(statements.map((one) => real.get(one)!)) },
  } as unknown as D1Database
}
