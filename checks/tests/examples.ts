// The examples in docs/ keep to the dictionary, and the check notices when one doesn't.
import assert from 'node:assert/strict'
import { test } from 'node:test'
import { check } from '../examples.ts'
import { pages } from '../pages.ts'
import { type Case, RIGHT, WRONG } from './cases.ts'

const today = pages()
const changed = ([page, old, next]: Case) => {
  const text = today.get(page) ?? ''
  assert.ok(text.includes(old), `${page} no longer holds ${old}`)
  return check(new Map(today).set(page, text.replace(old, () => next))).wrong
}

test('each example in docs/ keeps to the dictionary', () => assert.deepEqual(check(today).wrong, []))

test(`${WRONG.length} mistakes are found`, () => {
  for (const one of WRONG) assert.ok(changed(one).some((error) => error.includes(one[3]!)), `missed in ${one[0]}: ${one[2]}`)
})

test(`${RIGHT.length} right ways are accepted`, () => {
  for (const one of RIGHT) assert.deepEqual(changed(one), [], `refused in ${one[0]}: ${one[2]}`)
})
