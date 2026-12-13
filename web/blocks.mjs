// pnpm run blocks produces a local reference book. Keep this out of the live page.
import { readFileSync, writeFileSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { entries, references } from './blocks-index.mjs'
import { preview } from './blocks-preview.mjs'

const root = dirname(fileURLToPath(import.meta.url))
const read = path => readFileSync(resolve(root, path), 'utf8')
const snapshot = process.argv[2] ? resolve(process.argv[2]) : resolve(root, 'dist/Research-Desk.html')
const output = process.argv[3] ? resolve(process.argv[3]) : resolve(root, 'dist/Research-Blocks.html')
const html = read(snapshot)
if (!html.includes('id="desk-snapshot"') || !html.includes('</body>') || output === snapshot) {
  throw Error('Expected a self-contained snapshot and a separate output file')
}

const files = {}
const examples = entries.map(entry => {
  if (!references[entry.ref]) throw Error('Unknown reference ' + entry.ref)
  const names = entry.files.map(name => {
    const path = name.includes('/') ? name : name.endsWith('.css') ? 'styles/' + name : 'components/' + name + '.tsx'
    files[path] ??= read('src/' + path)
    return path
  })
  return { ...entry, files: names }
})
// file: previews receive an opaque blob: origin. React Router resolves
// relative paths against the window URL, which cannot be a blob URL.
// Only change this module's URL constructor, leaving browser globals intact.
const routerBase = `class URL extends globalThis.URL {
  constructor(input, base) {
    super(input, base === location.href && location.protocol === 'blob:' ? 'https://desk.invalid/' : base)
  }
}
`
const demo = html.replace('<script type="module">', tag => tag + routerBase)
  .replace(/<\/body>\s*<\/html>\s*$/, () => '<script>(' + preview.toString() + ')()</script></body></html>')
const payload = JSON.stringify({ examples, references, files, demo }).replaceAll('<', '\\u003c')
const book = read('blocks.html').replace('<!--BLOCKS_DATA-->', () => payload)
writeFileSync(output, book)
console.log(output, examples.length + ' examples / ' + Object.keys(files).length + ' source files')
