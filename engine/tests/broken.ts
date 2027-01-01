// A D1 that breaks: the read, the save before it is sent, or the reply of a save that was stored.
export type Breaks = 'read' | 'save' | 'reply'

export const broken = (db: D1Database, breaks?: Breaks): D1Database => ({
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
