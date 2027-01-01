// Small helpers to read an example as text, one line or one piece at a time.

export const lines = (text: string): string[] => {
  const all = text.split('\n')
  if (all.at(-1) === '') all.pop()
  return all
}

export const words = (text: string): string[] => text.match(/\w+/g) ?? []
export const groups = (text: string, pattern: RegExp): string[][] => [...text.matchAll(pattern)].map((match) => match.slice(1).map((group) => group ?? ''))
export const firsts = (text: string, pattern: RegExp): string[] => groups(text, pattern).map(([first]) => first)
export const indent = (line: string): number => line.length - line.trimStart().length
export const oneSpace = (line: string): string => line.trim().split(/\s+/).join(' ')
export const whole = (text: string, pattern: string): boolean => new RegExp(`^(?:${pattern})$`).test(text)
export const meet = (one: Set<string>, other: Set<string>): boolean => !one.isDisjointFrom(other)

// A piece of an example as it stands in a message.
export const quote = (text: string): string => {
  const mark = text.includes("'") && !text.includes('"') ? '"' : "'"
  const inside = text.replaceAll('\\', '\\\\').replaceAll('\t', '\\t').replaceAll('\n', '\\n')
  return mark + (mark === "'" ? inside.replaceAll("'", "\\'") : inside) + mark
}

// The code without its comments and texts.
export const plain = (code: string): string => code.replace(/\/\/[^\n]*|"[^"\n]*"/g, ' ')

// What stands between the commas that aren't inside brackets.
export const pieces = (text: string): string[] => {
  const parts = ['']
  let depth = 0
  for (const sign of text) {
    if ('([{'.includes(sign)) depth++
    if (')]}'.includes(sign)) depth--
    if (sign === ',' && depth === 0) parts.push('')
    else parts[parts.length - 1] += sign
  }
  return parts.map((part) => part.trim())
}

// The code with each broken line put together, and without empty lines.
export const logical = (code: string): string => {
  const all: string[] = []
  let open = 0
  for (const line of lines(plain(code))) {
    if (!line.trim()) continue
    if (open > 0) all[all.length - 1] += ` ${line.trim()}`
    else all.push(line.trimEnd())
    open += (line.match(/[[({]/g) ?? []).length - (line.match(/[\])}]/g) ?? []).length
  }
  return `${all.join('\n')}\n`
}

// The parts of a program, each from a line at the left edge to the next one.
export const parts = (code: string): string[] => code.split(/^(?=\S)/m)
