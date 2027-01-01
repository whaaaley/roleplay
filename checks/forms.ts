// The rules on how a line or a block is written. Each function says what is wrong with what it gets.
import { firsts, groups, indent, lines, oneSpace, pieces, quote, whole, words } from './text.ts'

const OPENS = /^(only:$|table|change|can|always|procedure|function|query|if|for|together|test|expect someone|screen|offers)(?:\b|$)/

// Blocks: two spaces further in, only after a line that opens one, and brackets that close in order.
export const layout = (code: string): string[] => {
  const wrong = lines(code).filter((line) => line.includes('\t')).map((line) => `${quote(line.trim())} has a tab`)
  const blocks = [0]
  let stack: string[] = []
  let [may, opens, all] = [false, false, '']
  for (const line of lines(code)) {
    const said = quote(line.trim())
    if (line.trim() && !stack.length) {
      const at = indent(line)
      if (at > blocks.at(-1)!) {
        if (!opens || at !== blocks.at(-1)! + 2) wrong.push(`${said} is further in than it may be`)
        blocks.push(at)
      } else if (opens && !may) wrong.push(`${said} stands where a block should begin`)
      while (at < blocks.at(-1)!) blocks.pop()
      if (at !== blocks.at(-1)) wrong.push(`${said} stands at no open block`)
      opens = false
      all = ''
    }
    for (const sign of line.match(/[\][(){}]/g) ?? []) {
      if ('([{'.includes(sign)) stack.push(sign)
      else if (!stack.length || '([{'.indexOf(stack.pop()!) !== ')]}'.indexOf(sign)) {
        wrong.push(`${said} closes what isn't open`)
        stack = []
      }
    }
    all += ` ${line.trim()}`
    if (line.trim() && !stack.length) {
      opens = OPENS.test(all.trim()) && !/^if \(.*\) return\b/.test(all.trim())
      may = /^function .*\) gives\b/.test(all.trim())
    }
  }
  if (stack.length) wrong.push('a bracket stays open')
  if (opens && !may) wrong.push('a block is missing at the end')
  return wrong
}

const WHERE = String.raw`(?: where \{[^{}]*\})?`
const PROMISE = String.raw`(?:adds [A-Z]\w*${WHERE}(?: limit (?:[2-9]|[1-9]\d+))?|(?:edits|removes) [A-Z]\w*${WHERE})`

// The lines atMost and only on top of a procedure. One promise stands behind only, and several stand below it.
export const promises = (top: string[]): string[] => {
  const wrong: string[] = []
  const at = (word: string) => {
    const found = top.findIndex((line) => line.startsWith(`  ${word}:`))
    return found < 0 ? undefined : found
  }
  const [often, only] = [at('atMost'), at('only')]
  if (often !== undefined && only === undefined) wrong.push('says how often and writes nothing')
  if (often !== undefined && !whole(top[often], String.raw`  atMost: (?:[1-9]\d{0,2}|1000) each (?:minute|hour|day)`)) wrong.push("doesn't say how often in the one form there is")
  if (top.slice(0, only).some((line) => line.startsWith('    '))) wrong.push("has a block on top that isn't under only")
  if (only === undefined) return wrong
  const behind = top[only].slice(7).trim()
  const below = top.slice(only + 1).map((line) => line.trim())
  if (behind && below.length || pieces(behind).length > 1 || below.some((line) => pieces(line).length > 1)) wrong.push('has several promises on one line')
  else if (below.length === 1) wrong.push("has a single promise that doesn't stand behind only")
  else if (!(below.length ? below : [behind]).every((line) => whole(oneSpace(line), PROMISE))) wrong.push("has a promise that isn't adds, edits or removes and a table, with a limit from 2 on behind adds alone")
  return wrong
}

const VALUE = String.raw`(?:[A-Z]\w*\.\w+|true|false|Nothing|me|now)`
const FIELDS: Record<string, string> = { read: String.raw`\w+`, edit: String.raw`\w+(?: to ${VALUE})?`, add: String.raw`\w+ to ${VALUE}` }

// The fields a right names. add and edit can say to which value, and add says it for each.
export const rights = (line: string): string[] => {
  const found = /^    (\w+)(?:\(([^()]*)\))?: /.exec(line)
  if (found?.[2] === undefined) return []
  const [, right, fields] = found
  if (!Object.hasOwn(FIELDS, right)) return [`${quote(line.trim())} names fields, and ${right} is about the whole row`]
  return pieces(fields).every((field) => whole(field, FIELDS[right])) ? [] : [`${quote(line.trim())} doesn't name its fields and values in the form there is`]
}

const COMPARES = /[!=]= Nothing\b|\bNothing [!=]=/
const SIDE = String.raw`[^&|!=<>()]*(?:\{[^{}]*\}[^&|!=<>()]*)*`
const ALONE = `(?:${SIDE}[!=]= Nothing|Nothing [!=]= ${SIDE})`

// Takes the parentheses away that change nothing.
const unwrapped = (line: string): string => {
  while (true) {
    const short = line
      .replace(/(?<!\bif )(?<!\bevery )(?<!\bsum )(?<!\beach )(\w?)\(([^()]*)\)/g, (group: string, before: string, inside: string) => {
        if (inside === 'Nothing') return before + inside
        return COMPARES.test(inside) ? group : before + (/\w$/.test(before) ? '' : 'x')
      })
      .replace(/\(\(([^()]*)\)\)/g, '($1)')
      .replace(/^expect \(([^()]*)\)$/, 'expect $1')
    if (short === line) return line
    line = short
  }
}

// Whether a comparison with Nothing in this line does not stand alone.
export const nothing = (given: string): boolean => {
  const spaced = given.replace(/ *([!=]=) */g, ' $1 ').replace(/\b(if|every|expect|sum|each) *\( */g, '$1 (')
  let line = unwrapped(spaced.replace(/\( +/g, '(').replace(/ +\)/g, ')'))
  for (const start of [...line.matchAll(/every \(/g)].map((found) => found.index + found[0].length).reverse()) {
    let [end, depth] = [start, 1]
    while (end < line.length && depth) {
      if (line[end] === '(') depth++
      if (line[end] === ')') depth--
      end++
    }
    const [items, ...holds] = pieces(line.slice(start, end - 1))
    if (holds.length === 1 && whole(holds[0], `${ALONE}|\\(${ALONE}\\)`)) line = line.slice(0, start) + items + line.slice(end - 1)
  }
  return COMPARES.test(line.replace(new RegExp(`^(?:if \\(${ALONE}\\)(?= return\\b|$)|expect ${ALONE}$)`), ''))
}

// The body of a block: each line below its head that is empty or further in.
export const BODY = String.raw`((?:(?: .*)?(?:\n|$))*)`

// The lines on top of a procedure: who, fails, atMost and only.
export const procedure = (name: string, body: string): string[] => {
  const wrong: string[] = []
  const all = lines(body)
  const found = all.findIndex((line) => !/^(?:  \w+:|    )/.test(line))
  const top = found < 0 ? all.length : found
  const labels = all.flatMap((line) => /^  (\w+):/.exec(line)?.[1] ?? [])
  const order = ['who', 'fails', 'atMost', 'only'].filter((word) => labels.includes(word))
  if (labels.join() !== order.join() || !labels.includes('fails') || all.slice(top).some((line) => /^  \w+:/.test(line))) wrong.push(`${name} needs who, fails, atMost and only on top, in this order`)
  wrong.push(...promises(all.slice(0, top)).map((error) => `${name} ${error}`))
  const touches = /(?<![.\w])(?:read|list|stream|count|save|saveOnce|remove) +[A-Za-z]/.test(body)
  const who = /^\s+who:/m.test(body)
  if (/^\s+gives\b/m.test(body)) wrong.push(`${name} has a gives, and its return names the fields`)
  if (touches && who) wrong.push(`${name} has a who, and its permissions belong on the table`)
  if (!touches && !who) wrong.push(`${name} touches no table and has no who`)
  return wrong
}

// A change of a table: what it loses and keeps stands on top, and it gives a row.
export const change = (name: string, takes: string, body: string): string[] => {
  const wrong: string[] = []
  const all = lines(body)
  const found = all.findIndex((line) => !/^  \w+:/.test(line))
  const labels = all.flatMap((line) => /^  (\w+):/.exec(line)?.[1] ?? [])
  const lost = /^  loses:(.*)$/m.exec(body)
  if (labels.length !== (found < 0 ? all.length : found)) wrong.push('has a line with a colon below its first step')
  if (labels.includes('keeps') && !/^  keeps: newest$/m.test(body)) wrong.push('keeps something else than the newest')
  if (labels.join() !== ['loses', 'keeps'].filter((word) => labels.includes(word)).join()) wrong.push('has other lines on top than loses and keeps, or not in this order')
  if (!whole(takes, String.raw`\w+: \w+`)) wrong.push('takes one old row with its table')
  if (!/\breturn\b/.test(body)) wrong.push('gives no row')
  const canLose = labels.includes('keeps') || /\breturn *\(*Nothing\b/.test(body)
  if (canLose && !lost?.[1].split(',').some((word) => word.trim() === 'rows')) wrong.push("can lose rows, and loses doesn't say so")
  return wrong.map((error) => `the change of ${name} ${error}`)
}

// What an example makes: headers, parameters, fields, constants, items of a list and relations.
export const names = (code: string): string[] => {
  const made = ['id', 'madeAt']
  for (const [head, takes] of groups(code, /\b(?:table|procedure|function|query|screen|part|role|caller|enum|change) (\w+)(?:\(([^)]*)\))?/g)) {
    made.push(head, ...takes.split(',').flatMap((part) => /^\s*(\w+)/.exec(part)?.[1] ?? []))
  }
  for (const body of firsts(code, new RegExp(String.raw`^table \w+\n${BODY}`, 'gm'))) made.push(...firsts(body, /^  (\w+):/gm), ...firsts(body, /\bgroup (\w+)/g))
  for (const body of firsts(code, /\b(?:caller|enum) \w+\s*\{([^}]*)\}/g)) made.push(...words(body))
  for (const line of firsts(code, /^  loses:([^\n]*)/gm)) made.push(...words(line))
  for (const pattern of [/^  gives (\w+):/gm, /\buse (\w+)/g, /^from (\w+) take /gm, /[{,]\s*(\w+):/g, /\bconst (\w+)/g, /\((\w+) of/g]) made.push(...firsts(code, pattern))
  return made
}

