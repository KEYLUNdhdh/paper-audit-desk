// Split a verified live snapshot for static hosting. Research-Desk.html
// remains an independent single-file export.
import { createHash } from 'node:crypto'
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { resolve } from 'node:path'

const dist = resolve(import.meta.dirname, '../dist')
const html = readFileSync(resolve(dist, 'Research-Desk.html'), 'utf8')
const marker = 'id="desk-snapshot">'
const start = html.indexOf(marker) + marker.length
const end = html.indexOf('</script>', start)
const files = JSON.parse(html.slice(start, end))
if (!files['desk-release'] || !files['data/lean.json']) throw Error('A live snapshot is required')
const out = resolve(dist, 'site')
mkdirSync(resolve(out, 'files'), { recursive: true })
let count = 0
for (const [path, text] of Object.entries(files)) {
  if (path !== 'data/lean.json' && path !== 'data/submissions.json' && !path.startsWith('reports/')) continue
  const id = createHash('sha256').update(text).digest('hex')
  writeFileSync(resolve(out, 'files', id + '.txt'), text)
  files[path] = 'sha256:' + id
  count++
}
let index = html.slice(0, start) + JSON.stringify(files).replaceAll('<', '\\u003c') + html.slice(end)
// Keep the portable export self-contained, and serve the original images on
// demand in the hosted version. Hash the source bytes so edits cannot go stale.
for (const name of ['peek.webp', 'side-eye.webp', 'reading.png', 'notes.png']) {
  const image = readFileSync(resolve(import.meta.dirname, '../src/assets/naiwa', name))
  const type = name.split('.').pop()
  const uri = 'data:image/' + type + ';base64,' + image.toString('base64')
  if (!index.includes(uri)) throw Error('Missing original image ' + name)
  const path = 'files/' + createHash('sha256').update(image).digest('hex') + '.' + type
  writeFileSync(resolve(out, path), image)
  index = index.replaceAll(uri, './' + path)
  count++
}
writeFileSync(resolve(out, 'index.html'), index)
console.log('Static website:', Buffer.byteLength(index), 'bytes +', count, 'on-demand files')
