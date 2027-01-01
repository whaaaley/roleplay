// Gives what went wrong as a value, so that whoever calls says what follows.
export type SafeSuccess<T> = {
  data: T
  error: null
}

export type SafeError = {
  data: null
  error: Error
}

export type SafeResult<T> = SafeSuccess<T> | SafeError

// Anything can be thrown, so a non-Error is wrapped to give every caller a message and a stack.
const toError = (thrown: unknown): Error => (thrown instanceof Error ? thrown : new Error(String(thrown)))

export const safe = <T>(fn: () => T): SafeResult<T> => {
  try {
    return { data: fn(), error: null }
  } catch (thrown) {
    return { data: null, error: toError(thrown) }
  }
}

export const safeAsync = async <T>(fn: () => Promise<T>): Promise<SafeResult<T>> => {
  try {
    return { data: await fn(), error: null }
  } catch (thrown) {
    return { data: null, error: toError(thrown) }
  }
}
