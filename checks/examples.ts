// Holds every example in docs/ to the word lists there: each word is in one, or is a name that the example or its file makes.
import { bare, looks, REQUEST, tests, typed, untyped, walk, works } from './asks.ts'
import { BODY, change, layout, names, nothing, procedure, rights } from './forms.ts'
import { firsts, groups, lines, logical, oneSpace, parts, pieces, plain, quote, words } from './text.ts'

export type Report = Readonly<{ wrong: string[]; used: Map<string, number>; examples: number }>

const BLOCK_IN_BRACES = /^\s*(?:table|can|procedure|function|if|for|together|always|test|expect|query|offers|screen)\b.*\{$/m
const TAKES = /^from (\w+) take \{([^{}]*)\}/
const TABLE = /(?<![.\w])(?:read|list|stream|count|new|partOf|add|edit|(?<=only: )remove) +(?!of\b)[a-z]\w*(?![\w:])/
const RIGHT = /^    (?:read|add|edit|remove|attach)(?:\([^()]*\))?: .*\b[A-Z]/

const isCapital = (name: string) => name[0] !== name[0].toLowerCase()
const small = (name: string) => name[0].toLowerCase() + name.slice(1)
const sorted = (names: Iterable<string>) => [...names].sort()
const firstLine = (code: string) => quote(lines(code)[0])

// What all examples know together, since one may use what another makes.
const gather = (codes: string[], text: string) => {
  const all = codes.map(plain).join('\n')
  const callers = firsts(all, /^caller \w+ *\{([^}]*)\}/gm).flatMap(words)
  const exported = new Map<string, Set<string>>()
  for (const code of codes) {
    // A comment on the first line names the file an example stands for.
    const file = /^\/\/ (\w+)\n/.exec(code)?.[1]
    if (file) exported.set(file, (exported.get(file) ?? new Set()).union(new Set(firsts(plain(code), /^(?:table|enum|role|caller|function) (\w+)/gm))))
  }
  const enums = firsts(all, /^enum (\w+)/gm)
  return {
    shared: new Set([...words(firsts(text, /\| An enum: ([^|]*)\|/g).join(' ')).filter((word) => word !== 'or'), ...codes.flatMap((code) => names(plain(code)))]),
    // A check has a name too: whatever stands in the braces of a caller.
    made: new Set([...firsts(all, /^(?:table|procedure|function|query|role|caller|enum) (\w+)/gm), 'true', 'false', ...callers]),
    functions: [...new Set(firsts(all, /^function (\w+)/gm))],
    enums,
    tables: new Set([...firsts(all, /^(?:table|enum) (\w+)/gm), 'User']).difference(new Set(enums)),
    values: new Set(groups(all, /^enum (\w+) *\{([^}]*)\}/gm).flatMap(([name, inside]) => words(inside).map((value) => `${name}.${value}`))),
    exported,
  }
}
type Known = ReturnType<typeof gather> & { words: Set<string> }

const ofTest = (test: string, known: Known): string[] => {
  const title = quote(lines(test)[0].trim().replace(/ +/g, ' '))
  const steps = walk(test)
  const { found, repeats } = looks(test)
  const given = typed(test)
  const wrong = steps.flatMap(({ line, seen }) => sorted(bare(line.replace(/^( +const) \w+/, '$1')).difference(known.words).difference(known.made).difference(seen)).map((name) => `${quote(name)} is no name in ${title}`))
  wrong.push(...untyped(test).map((name) => `${quote(name)} has no type in ${title}`))
  wrong.push(...steps.flatMap(({ line, people }) => firsts(line, /(\w+) asks\b/g).filter((name) => !people.has(name) && name !== 'visitor' && name !== 'someone').map((name) => `${quote(name)} asks and is no user in ${title}`)))
  wrong.push(...sorted(given.keys()).filter((name) => known.words.has(name)).map((name) => `${quote(name)} is a word of the language in ${title}`))
  const asked = REQUEST.exec(test)
  if (asked && /^ +given /m.test(test.slice(asked.index + asked[0].length))) wrong.push(`a given stands below the first asks in ${title}`)
  const top = lines(logical(test)).slice(1).map((line) => line.startsWith('  given '))
  const onTop = top.lastIndexOf(true) + 1
  if (given.size && (top.slice(0, onTop).includes(false) || onTop !== (test.match(/^ +given /gm) ?? []).length)) wrong.push(`a given doesn't stand on top in ${title}`)
  if (!repeats) wrong.push(`an again has no request above it in ${title}`)
  wrong.push(...(test.match(/^ +given .*\bfails$/gm) ?? []).map((line) => `a tool that fails is written with ! before it, not ${quote(line.trim())}`))
  if (!/\basks\b/.test(test)) wrong.push(...works(test, known.functions).map((error) => `${title} ${error}`))
  else if (given.size && !found) wrong.push(`${title} asks nothing, or holds nothing that came of it against something known`)
  if (given.size) wrong.push(...(test.match(/\bnew \w|\bsave\b|expect someone asks/g) ?? []).map((word) => `${quote(word)} can't stand in ${title}, which is about every case`))
  return wrong
}

// How often a word reads a table in this line, and how often it names the fields.
const reads = (line: string, word: string): [number, number] => {
  const table = String.raw`(?<![.\w])${word} [A-Z]\w*`
  const count = (pattern: string) => (line.match(new RegExp(pattern, 'g')) ?? []).length
  return [count(table), count(String.raw`${table}(?: where \{[^{}]*\})?(?: newest)?(?: limit \w+)? pick \{`)]
}

const ofReading = (part: string): string[] => lines(part).map(oneSpace).flatMap((line) => {
  const wrong: string[] = []
  const isProcedure = part.startsWith('procedure')
  if (/(?<![.\w])stream [A-Za-z]/.test(line)) {
    if (!isProcedure || !/^(?:if \(.*\) )?return stream /.test(line)) wrong.push(`a stream stands only behind return in a procedure, not in ${quote(line)}`)
    if (!/\blimit \w+/.test(line)) wrong.push(`a stream has no limit in ${quote(line)}`)
    if (/^ +only:|(?<![.\w])(?:call|cache|address)(?: +[a-z]| *\()/m.test(part)) wrong.push(`a procedure with a stream writes, or uses call, cache or address, in ${firstLine(part)}`)
  }
  for (const word of ['read', 'list', 'stream']) {
    const [all, named] = reads(line, word)
    if (isProcedure && all !== named) wrong.push(`a ${word} names no fields in ${quote(line)}`)
  }
  if (/^(?:procedure|function|test)/.test(part) && nothing(line)) wrong.push(`a comparison with Nothing doesn't stand alone in ${quote(line)}`)
  return wrong
})

const ofCode = (code: string, known: Known): string[] => {
  const wrong: string[] = []
  if (BLOCK_IN_BRACES.test(logical(code))) wrong.push(`a brace opens a block in ${firstLine(code)}`)
  wrong.push(...layout(plain(code)), ...tests(code).flatMap((test) => ofTest(test, known)))
  const strangers = (plain(code).match(/[A-Za-z_]\w*/g) ?? []).filter((word) => !known.words.has(word) && !known.shared.has(word))
  wrong.push(...strangers.map((word) => `${quote(word)} is in no dictionary and no name, in ${firstLine(code)}`))
  wrong.push(...parts(logical(code)).flatMap(ofReading))
  return [...wrong, ...groups(logical(code), new RegExp(String.raw`^procedure (\w+)[^\n]*\n${BODY}`, 'gm')).flatMap(([name, body]) => procedure(name, body))]
}

// What an example takes from other files under a name of its own.
const takenAs = (code: string) => new Map(groups(plain(code), new RegExp(TAKES.source, 'gm')).flatMap(([, inside]) => groups(inside, /(\w+) *: *(\w+)/g) as [string, string][]))

const ofTaking = (line: string, known: Known): string[] => {
  const [, file, inside] = TAKES.exec(line) ?? []
  if (inside === undefined) return []
  return inside.split(',').map((item) => [item.split(':')[0].trim(), item.split(':').at(-1)!.trim()]).flatMap(([name, old]) => {
    if (!known.exported.get(file)?.has(old)) return [`${file} has no ${quote(old)} to take in ${quote(line.trim())}`]
    return isCapital(name) === isCapital(old) ? [] : [`${quote(name)} begins with the wrong kind of letter in ${quote(line.trim())}`]
  })
}

const ofTable = (part: string, line: string, taken: Map<string, string>, known: Known): string[] => {
  const wrong = rights(line)
  const said = quote(line.trim())
  if (RIGHT.test(line)) wrong.push(`a right goes to a table and not to a field, a role or a caller in ${said}`)
  const fields = /^    \w+\(([^()]*)\): /.exec(line)?.[1] ?? ''
  for (const [field, name, value] of groups(fields, /(\w+) to ([A-Z]\w*)\.(\w+)/g)) {
    const kind = new RegExp(String.raw`^  ${field}: (?:(?:optional|private) )?(\w+)`, 'm').exec(part)?.[1]
    if (!known.values.has(`${taken.get(name) ?? name}.${value}`) || kind !== name) wrong.push(`${name}.${value} is no value ${quote(field)} can have in ${said}`)
  }
  return wrong
}

const ofQuery = (part: string, line: string, taken: Map<string, string>, known: Known): string[] => {
  const wrong: string[] = []
  const said = quote(line.trim())
  if (part.startsWith('query') && line.startsWith('  reads:')) {
    const old = new Set(taken.values())
    wrong.push(...pieces(line.slice(8)).filter((table) => old.has(table) || !known.tables.has(taken.get(table) ?? table)).map((table) => `${quote(table)} is no table in ${said}`))
  }
  if (/^query \w+\([^()]*(?:\([^()]*\)[^()]*)*\) *\S/.test(line)) wrong.push(`a query says gives once for each thing, below its first line, not ${said}`)
  const isGives = part.startsWith('query') && line.startsWith('  gives') && (!/^  gives \w+: /.test(line) || pieces(line).length > 1)
  if (line.startsWith('  gives:') || isGives) wrong.push(`a query says gives once for each thing, without a colon behind it, not ${said}`)
  return wrong
}

// The rules on tables and enums by name, which need to know all of them.
const ofKinds = (code: string, known: Known): string[] => {
  const taken = takenAs(code)
  const either = (names: Iterable<string>) => [...names].map(small).join('|')
  const smallType = new RegExp(String.raw`: *(?:(?:optional|private) +)?(?:${either([...known.tables, ...known.enums])})(?![\w(:])`)
  const smallEnum = new RegExp(String.raw`(?<![.\w])(?:${either(known.enums)})\.\w`)
  const wrong = groups(plain(code), /^(table|enum|change|role|caller|procedure|function|query) (\w+)/gm)
    .filter(([kind, name]) => isCapital(name) !== ['table', 'enum', 'change'].includes(kind))
    .map(([kind, name]) => `${kind} ${name} begins with the wrong kind of letter`)
  for (const part of parts(logical(code))) {
    const isTable = part.startsWith('table')
    for (const line of lines(part)) {
      const hasTypes = /^(?:(?:procedure|function|role|change)\b| +given \w+:)/.test(line) || isTable && /^  \w+:/.test(line)
      const isSmall = TABLE.test(line) || hasTypes && smallType.test(line) || smallEnum.test(line) || part.startsWith('role') && /\bfrom +[a-z]/.test(line)
      if (isSmall) wrong.push(`a table or enum begins with a small letter in ${quote(line.trim())}`)
      if (isTable) wrong.push(...ofTable(part, line, taken, known))
      wrong.push(...ofQuery(part, line, taken, known), ...ofTaking(line, known))
    }
  }
  for (const [name, body] of groups(logical(code), new RegExp(String.raw`^query (\w+)[^\n]*\n${BODY}`, 'gm'))) {
    const given = firsts(body, /^  gives (\w+):/gm)
    if (given.length !== new Set(given).size) wrong.push(`the query ${name} gives the same name twice`)
  }
  return [...wrong, ...groups(logical(code), new RegExp(String.raw`^change (\w+)\(([^)]*)\)[^\n]*\n${BODY}`, 'gm')).flatMap(([name, takes, body]) => change(name, takes, body))]
}

// Checks the pages by their names, such as backend.md.
export const check = (pages: Map<string, string>): Report => {
  // docs/spec.md names each word once more, with its reason. What a word means stands in the other pages.
  const text = [...pages].filter(([page]) => page !== 'spec.md').map(([, held]) => held).join('\n')
  const listed = firsts(text, /^\| `([^`]+)` \| (?!\w+ \|)/gm)
  const wrong = listed.filter((word) => !/^[A-Za-z]+$/.test(word)).map((word) => `docs/: ${quote(word)} isn't one word`)
  wrong.push(...listed.filter((word, at) => listed.indexOf(word) !== at).map((word) => `docs/: ${quote(word)} stands there twice`))
  const files = [...pages].map(([page, held]) => ({ page, codes: firsts(held, /^```lang\n(.*?)^```/gms) }))
  const codes = files.flatMap((file) => file.codes)
  const known: Known = { ...gather(codes, text), words: new Set(listed) }
  const used = new Map(listed.map((word) => [word, 0]))
  for (const word of codes.flatMap((code) => plain(code).match(/[A-Za-z_]\w*/g) ?? [])) if (used.has(word)) used.set(word, used.get(word)! + 1)
  for (const rules of [ofCode, ofKinds]) wrong.push(...files.flatMap(({ page, codes: own }) => own.flatMap((code) => rules(code, known)).map((error) => `${page}: ${error}`)))
  return { wrong: [...new Set(wrong)], used, examples: codes.length }
}
