// Prints how often the examples in docs/ use each word of the language.
import { check } from './examples.ts'
import { pages } from './pages.ts'

const { used, examples } = check(pages())
for (const [word, times] of used) console.log(`${String(times).padStart(4)} ${word}`)
console.log(`${used.size} words, ${examples} examples, ${[...used.values()].filter((times) => !times).length} words in no example`)
