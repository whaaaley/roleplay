// The rules on the tests in an example: which names a line can use, who asks, and whether an expect holds what came of it.
import { firsts, groups, indent, lines, logical, meet, parts, pieces, plain, quote } from './text.ts'

export const REQUEST = /(?<![.\w])\w+ asks \w+\(|= again$/m
const HOLDS = ['read', 'list', 'count', 'sends', 'asks']
const AND_OR = /&&|\|\|/
const COMPARE = /[!=<>]=|(?<!=)[<>]/

export const tests = (code: string): string[] => parts(plain(code)).filter((part) => part.startsWith('test'))

// The names a test about every case is about, each with its type.
export const typed = (test: string): Map<string, string> => new Map(
  firsts(logical(test), /^ +given (\w+:.*)$/gm).flatMap(pieces).flatMap((piece) => groups(piece, /^(\w+): *(.*)$/g) as [string, string][]),
)

// The entries of a typed given line that have no type.
export const untyped = (test: string): string[] => firsts(logical(test), /^ +given (.*)$/gm)
  .map(pieces)
  .filter((line) => line.some((piece) => /^\w+:/.test(piece)))
  .flatMap((line) => line.filter((piece) => !/^\w+: *\w/.test(piece)))

// The words of a test that name something by themselves: no field, no label, no title.
export const bare = (test: string): Set<string> => new Set(
  test.replace(/\.\w+/g, ' ').replace(/pick \{[^{}]*\}/g, ' ').replace(/\w+:/g, ' ').match(/[A-Za-z_]\w*/g),
)

export type Step = Readonly<{ line: string; seen: Set<string>; people: Set<string> }>

// Each line of a test with the names it can use, and which of them are people. A name made in a block is gone below it.
export const walk = (test: string): Step[] => {
  const blocks = [{ at: 0, seen: new Set<string>(), people: new Set<string>() }]
  return lines(logical(test)).map((line) => {
    const at = indent(line)
    while (at < blocks.at(-1)!.at) blocks.pop()
    if (at > blocks.at(-1)!.at) blocks.push({ at, seen: new Set(), people: new Set() })
    const seen = new Set([...blocks.flatMap((block) => [...block.seen]), ...firsts(line, /\((\w+) of /g)])
    const people = new Set(blocks.flatMap((block) => [...block.people]))
    const inner = blocks.at(-1)!
    for (const [name, kind] of typed(line)) {
      inner.seen.add(name)
      if (kind === 'User') inner.people.add(name)
    }
    const made = /^ +const (\w+) = (.*)$/.exec(line)
    if (made) {
      inner.seen.add(made[1])
      if (made[2].startsWith('new User {') || people.has(made[2])) inner.people.add(made[1])
    }
    return { line, seen, people }
  })
}

// A condition in which each part that has `true` as one of its ways is only `true`.
const settled = (text: string): string => {
  const isTrue = (part: string) => part.split('||').some((way) => way.trim() === 'true')
  while (true) {
    const short = text.replace(/(?<!\w)\(([^()]*)\)/g, (group: string, inside: string) => isTrue(inside) ? 'true' : group)
    if (short === text) return isTrue(text) ? 'true' : text
    text = short
  }
}

// The names that hold what came of the last request, once this line has run.
const after = (line: string, seen: Set<string>): Set<string> => {
  const made = new Set(firsts(line, /^ +const (\w+) =/g))
  if (REQUEST.test(line)) return made.union(new Set(HOLDS))
  if (made.size && meet(bare(line.slice(line.indexOf('=') + 1)), seen)) return seen.union(made)
  return seen.difference(made)
}

// Whether this expect holds one of these names against something else.
const tells = (line: string, given: Set<string>): boolean => {
  if (/^ +expect !?sends\b/.test(line)) return true
  const items = groups(line, /\((\w+) of ([^,]*),/g).filter(([, list]) => meet(bare(list), given)).map(([name]) => name)
  const seen = given.union(new Set(items))
  return settled(line.trim().replace(/^expect/, '')).replace(/every *\((\w+) of [^,]*,/g, ' ').split(AND_OR).some((part) => {
    const sides = part.split(COMPARE)
    return sides.length === 2 && meet(bare(sides[0]), seen) !== meet(bare(sides[1]), seen)
  })
}

// Each way through the ifs has a set of its own: the names that hold what came of its last request. It is empty before the first.
type Ways = Map<string, Set<string>>
const waysOf = (sets: Iterable<Set<string>>): Ways => new Map([...sets].map((set) => [[...set].sort().join(' '), set]))

// Whether an expect of this test holds what came of the request above it against something known without it, and whether each again can have a request to repeat.
// Whether it has one each time depends on the conditions, and is for the compiler.
export const looks = (test: string): { found: boolean; repeats: boolean } => {
  const outside: { at: number; skipped: Ways; names: Set<string> }[] = []
  let ways = waysOf([new Set()])
  let names = new Set<string>()
  let [found, repeats] = [false, true]
  for (const line of lines(logical(test))) {
    const [at, first] = [indent(line), line.trim().split(/\s+/)[0]]
    while (outside.length && at <= outside.at(-1)!.at) {
      const left = outside.pop()!
      names = left.names
      const kept = names.union(new Set(HOLDS))
      ways = waysOf([...left.skipped.values(), ...[...ways.values()].map((way) => way.intersection(kept))])
    }
    if (first === 'if') {
      const holds = settled(line.trim().slice(2).trim()).replace(/^[() ]+|[() ]+$/g, '')
      outside.push({ at, skipped: holds === 'true' ? new Map() : ways, names })
      if (holds === 'false') ways = new Map()
    }
    names = names.union(new Set(firsts(line, /^ +const (\w+) =/g)))
    if (/= again$/.test(line) && ways.size === 1 && ways.has('')) repeats = false
    ways = waysOf([...ways.values()].map((way) => after(line, way)))
    found ||= first === 'expect' && [...ways.values()].some((way) => way.size > 0 && tells(line, way))
  }
  return { found, repeats }
}

const REACHES = /(?<![.\w])(?:new|save|saveOnce|read|list|stream|count|again|sends|someone|visitor|now|me|copyFiles|address)\b(?! *:)/g

// Whether a condition has a true or false that is held against nothing, so that it is settled before the test runs.
const isSettled = (line: string): boolean => {
  let even = line.replace(/\s+/g, ' ')
  while (true) {
    const short = even.replace(/(?<![\w)])( ?)\( ?(true|false) ?\)/g, '$1$2')
    if (short === even) break
    even = short
  }
  return /(?<![!=]= )\b(?:true|false)\b(?! [!=]=)/.test(even.replace(/ ?([!=]=) ?/g, ' $1 '))
}

// What is wrong with a test that asks nothing. It has to hold what a function gives against something that came from none.
export const works = (test: string, functions: string[]): string[] => {
  const calls = new RegExp(String.raw`(?<![.\w])(?:${functions.join('|')})\(`)
  const wrong: string[] = []
  const blocks = [{ at: 0, given: new Set<string>() }]
  let found = false
  for (const line of lines(logical(test)).slice(1)) {
    const [at, first] = [indent(line), line.trim().split(/\s+/)[0]]
    while (at < blocks.at(-1)!.at) blocks.pop()
    if (at > blocks.at(-1)!.at) blocks.push({ at, given: new Set(blocks.at(-1)!.given) })
    const given = blocks.at(-1)!.given
    const isKnown = ['const', 'expect', 'if'].includes(first) || /^ +given \w+: *\w/.test(line)
    if (!isKnown || first === 'if' && !typed(test).size) wrong.push(`is about a function and has ${quote(line.trim())} in it`)
    wrong.push(...(line.match(REACHES) ?? []).map((word) => `is about a function and has ${quote(word)} in it`))
    if (['expect', 'if'].includes(first) && isSettled(line)) wrong.push(`has a true or false of its own in ${quote(line.trim())}`)
    const comesFromOne = (text: string) => calls.test(text) || meet(bare(text), given)
    const made = /^ +const (\w+) = (.*)$/.exec(line)
    if (made && comesFromOne(made[2])) given.add(made[1])
    else if (made) given.delete(made[1])
    if (first !== 'expect') continue
    for (const part of line.trim().replace(/^expect/, '').split(AND_OR)) {
      const sides = part.split(COMPARE).map(comesFromOne)
      found ||= sides.length === 2 && sides[0] !== sides[1]
    }
  }
  return found ? wrong : [...wrong, 'asks nothing, and holds nothing a function gives against something else']
}
