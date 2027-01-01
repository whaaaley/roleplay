// The pages in docs/, by their names.
import { readdirSync, readFileSync } from 'node:fs'

const docs = new URL('../docs/', import.meta.url)
export const pages = () => new Map(readdirSync(docs).filter((name) => name.endsWith('.md')).sort().map((name) => [name, readFileSync(new URL(name, docs), 'utf8')]))
