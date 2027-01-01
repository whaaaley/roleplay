// Makes a program of the accepted examples in src/repl/testdata, so that Lean and the engine see each of them: a procedure for each function, and one for each line that works something out.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'

const here = (path: string) => new URL(path, import.meta.url)
const TRANSCRIPTS = ['functions', 'lists']
// What the engine has no calculation for. Each of these needs rows, or a word that a procedure doesn't have.
const NOT_YET = [/\bnew\b/, /\basks\b/, /\bsave\b/, /\b(list|read|count) [A-Z]/, /\b(User|Note)\b/, /\b(ana|ben|notes|people)\b/, /\bof \d+ to\b/]

// Functions that stand alone in the examples, or are called only inside of something else: what goes in, and what comes out.
const ASKED_ELSEWHERE: Record<string, [string, string]> = {
  greeting: ['"Me"', '"Bye Me"'],
  addNote: ['3', '3'],
  loose: ['[-5, 9]', '4'],
  longest: ['["Ana", "Clara", "Ben"]', '"Clara"'],
  doubled: ['[1, 2]', '[{ n: 1, twice: 2 }, { n: 2, twice: 4 }]'],
  some: ['3', '[3]'],
  short: ['"Ana"', 'true'],
}

// A function under the name it has here, and the procedure that asks it with any input.
type Made = { as: string; tries: string; isText: boolean; asked: boolean }
type Entry = { wrote: string[]; says: string[] }

// What stands on the lines without = was typed, and what follows is the answer. A function goes on as long as its lines are indented.
const entries = (text: string): Entry[] => {
  const all: Entry[] = []
  for (const line of text.split('\n')) {
    const last = all.at(-1)
    if (line === '') continue
    if (line.startsWith('=')) last?.says.push(line)
    else if (line.startsWith(' ') && last) last.wrote.push(line)
    else all.push({ wrote: [line], says: [] })
  }
  return all
}

const refused = ({ says }: Entry) => says.some((line) => /^= *\^ /.test(line))
const asks = (name: string, takes: string, consts: string[], is: string) => [`procedure ${name}(${takes})`, '  who: anyone', '  fails: "Failed to work it out."', '', ...consts.map((line) => `  ${line}`), `  return { result: ${is} }`, ''].join('\n')
const test = (name: string, gives: string, is: string) => `test "${name}"\n  expect visitor asks ${name}(${gives}) == { result: ${is} }\n`

// The answer as the example has it, written as a value. A text stands there without its quotes, and a list of sets with one on each line.
const answer = (typed: string, says: string[], isText: boolean): string => {
  const lines = says.map((line) => line.slice(2))
  if (isText) return JSON.stringify(lines[0])
  if (/^(-?\d+|true|false|\[.*\])$/.test(lines[0])) return lines[0]
  if (!lines[0].startsWith('{')) return JSON.stringify(lines[0])
  return /^(first\([^()]*\)|\{)/.test(typed) ? lines[0] : `[${lines.join(', ')}]`
}

// What stands between the first bracket and the one that closes it.
const between = (line: string) => {
  const from = line.indexOf('(')
  let depth = 0
  for (let i = from; i < line.length; i++) {
    if (line[i] === '(') depth++
    if (line[i] === ')' && --depth === 0) return line.slice(from + 1, i)
  }
  return assert.fail(`no end of ${line}`)
}

// Counts on through both files, since a name stands once in a whole program.
let made = 0

const program = (name: string) => {
  // A later function or const takes the place of an earlier one with its name, so each gets a name of its own.
  const functions = new Map<string, Made>()
  const consts = new Map<string, string>()
  const wrote: string[] = []
  const left: string[] = []
  const all: [string, Made][] = []
  let lines = 0
  const now = (text: string) => text.replace(/\b(\w+)\(/g, (whole, called) => functions.has(called) ? `${functions.get(called)!.as}(` : whole)
  for (const entry of entries(readFileSync(here(`../../src/repl/testdata/${name}.txt`), 'utf8'))) {
    if (refused(entry)) continue
    const [first] = entry.wrote
    const text = entry.wrote.join('\n')
    if (/^(table|test|procedure|for|save) /.test(first)) continue
    if (NOT_YET.some((word) => word.test(text))) { left.push(first); continue }
    const isFunction = /^function (\w+)/.exec(first)
    if (isFunction) {
      const one = { as: `${isFunction[1]}${++made}`, tries: `tries${made}${isFunction[1][0].toUpperCase()}${isFunction[1].slice(1)}`, isText: first.includes(') gives text('), asked: false }
      functions.set(isFunction[1], one)
      const takes = between(first)
      // A name of an input stands at the beginning or behind a comma, outside of any bracket.
      const names = [...takes.replace(/[([{][^()[\]{}]*[)\]}]/g, '').replace(/\{.*\}/g, '').matchAll(/(?:^|, )(\w+):/g)].map(([, one]) => one)
      wrote.push(`${now(text)}\n`, asks(one.tries, takes, [], `${one.as}(${names.join(', ')})`))
      all.push([isFunction[1], one])
      lines++
      continue
    }
    // It has no answer, and a test in roleplay can't ask for that. engine/tests/reckoned.ts asks the engine.
    if (entry.says[0]?.endsWith('so it was stopped')) continue
    const isConst = /^const (\w+) = /.exec(first)
    if (isConst) { consts.set(isConst[1], now(text)); continue }
    const [, is, right] = /^expect (.*) == ([^=]*)$/.exec(first) ?? [, first, answer(first, entry.says, functions.get(first.split('(')[0])?.isText ?? false)]
    const name = `line${++made}`
    wrote.push(asks(name, '', [...consts].filter(([one]) => new RegExp(`\\b${one}\\b`).test(is)).map(([, line]) => line), now(is)), test(name, '', right))
    const call = /^(\w+)\(/.exec(is)
    const called = call && functions.get(call[1])
    if (called && !called.asked && is === `${call[1]}(${between(is)})`) {
      called.asked = true
      wrote.push(test(called.tries, between(is), right))
    }
    lines++
  }
  for (const [name, one] of all.filter(([, one]) => !one.asked)) {
    const [gives, is] = ASKED_ELSEWHERE[name] ?? assert.fail(`no example calls ${name}`)
    wrote.push(test(one.tries, gives, is))
  }
  return { text: wrote.join('\n'), lines, left }
}

const folder = here('../build/examples/')
rmSync(folder, { recursive: true, force: true })
mkdirSync(folder, { recursive: true })
for (const name of TRANSCRIPTS) {
  const { text, lines, left } = program(name)
  assert.ok(lines > 20, `only ${lines} examples of ${name}`)
  writeFileSync(new URL(`${name}.roleplay`, folder), text)
  console.log(`${lines} examples of ${name}, and ${left.length} that need rows or a list such as 1 to 9`)
  if (process.argv.includes('--left')) console.log(left.join('\n'))
}

// What a line may say and a procedure may not. Such a line is taken out, and nothing may be refused for another reason.
const ONLY_A_LINE = ['nothing says what would be in', 'only a test compares whole rows, sets and lists']
const reasons = new Map<string, number>()
for (;;) {
  const { status, stdout, stderr } = spawnSync(here('../../build/roleplay').pathname, ['build', folder.pathname, here('../build/examples.program').pathname], { encoding: 'utf8' })
  if (status === 0) break
  const said = `${stdout}${stderr}`
  const at = /(\w+\.roleplay)\n {2}line (\d+)/.exec(said)
  const why = ONLY_A_LINE.find((reason) => said.includes(reason))
  assert.ok(at && why, said)
  const file = new URL(at[1], folder)
  const lines = readFileSync(file, 'utf8').split('\n')
  const from = lines.findLastIndex((line, i) => i < Number(at[2]) && line.startsWith('procedure '))
  assert.match(lines[from], /^procedure line/, said)
  const until = lines.findIndex((line, i) => i > from && line.startsWith('  expect '))
  writeFileSync(file, lines.toSpliced(from, until - from + 1).join('\n'))
  reasons.set(why, (reasons.get(why) ?? 0) + 1)
}
for (const [why, count] of reasons) console.log(`${count} of them no procedure can answer: ${why}`)
