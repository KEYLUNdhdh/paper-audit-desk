// pnpm snapshot creates a portable HTML file from this checkout's public data.
// The regular Vite build and the Pages data sync are independent of this export.
import { existsSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { resolve } from 'node:path'
import { build } from 'vite'
import react from '@vitejs/plugin-react'
import tailwindcss from '@tailwindcss/vite'
import { avatarKey, avatarUrl, githubLogin } from './src/lib/githubAvatar.ts'
import { allowedPath, blobId, nextRelease, publicationTime } from './src/lib/releases.ts'

const root = import.meta.dirname
const repo = resolve(root, '..')
const read = path => readFileSync(resolve(repo, path), 'utf8')
const svg = path => 'data:image/svg+xml;base64,' + Buffer.from(read(path)).toString('base64')
const asJson = value => JSON.stringify(value).replaceAll('<', '\\u003c')
const files = { 'badges/pioneer.svg': svg('badges/pioneer.svg') }
for (const [dir, ext] of [['data', '.json'], ['reports', '.md']]) {
  for (const file of readdirSync(resolve(repo, dir)).filter(name => name.endsWith(ext))) {
    const path = dir + '/' + file
    files[path] = read(path).replace(/^\uFEFF/, '')
    if (ext === '.json') JSON.parse(files[path])
  }
}

// The live build refreshes the embedded fallback without changing data/ or
// reports/ in the working tree. The regular offline export remains local.
if (process.argv.includes('--github')) {
  const local = Object.fromEntries(Object.entries(files).filter(([path]) => allowedPath(path)))
  const hashes = {}
  for (const path in local) hashes[path] = await blobId(Buffer.from(local[path].replaceAll('\r\n', '\n')))
  const release = await nextRelease({ files: local, hashes })
  for (const path of Object.keys(local)) delete files[path]
  Object.assign(files, release.files)
  files['desk-release'] = JSON.stringify(release.hashes)
  files['desk-commit'] = release.revision
  console.log('GitHub data', publicationTime(files), Object.keys(release.hashes).length, 'files')
}

// Include the public participants' thumbnails so opening the file offline
// (or a blocked avatar CDN) doesn't turn every participant into an initial.
async function embedAvatars() {
  const data = key => JSON.parse(files['data/' + key + '.json'])
  const logins = [...new Set([
    ...data('leaderboard').map(row => row.user),
    ...data('badges').map(row => row.user),
    ...Object.keys(data('activity').users ?? {}),
    ...Object.values(data('claims')).flatMap(row => [row.user, ...(row.auditors ?? [])]),
  ].map(githubLogin).filter(Boolean))].sort()
  const pending = [...logins]
  const images = new Map()
  // Bound concurrency and total wait time, even on an offline build machine.
  const deadline = AbortSignal.timeout(25000)
  async function collect() {
    while (pending.length && !deadline.aborted) {
      const login = pending.shift()
      try {
        const response = await fetch(avatarUrl(login), {
          redirect: 'error', signal: AbortSignal.any([deadline, AbortSignal.timeout(8000)]),
        })
        const type = response.headers.get('content-type')?.split(';')[0] ?? ''
        if (!response.ok || !/^image\/(?:png|jpeg|webp|gif)$/.test(type)) {
          await response.body?.cancel()
          continue
        }
        const bytes = Buffer.from(await response.arrayBuffer())
        if (bytes.length && bytes.length <= 256 * 1024) {
          images.set(login, 'data:' + type + ';base64,' + bytes.toString('base64'))
        }
      } catch {
        // An unavailable avatar must never prevent the rest of the export.
      }
    }
  }
  await Promise.all(Array.from({ length: 4 }, collect))
  for (const login of logins) {
    if (images.has(login)) files[avatarKey(login)] = images.get(login)
  }
  console.log('GitHub avatars embedded', images.size + '/' + logins.length)
}
await embedAvatars()

const { output } = await build({
  root, configFile: false, mode: 'snapshot', plugins: [react(), tailwindcss()],
  logLevel: 'error', base: '/paper-audit-desk/',
  build: {
    write: false, assetsInlineLimit: Number.MAX_SAFE_INTEGER,
    cssCodeSplit: false, modulePreload: false, copyPublicDir: false,
    rolldownOptions: { output: { codeSplitting: false } },
  },
})
const chunks = output.filter(asset => asset.type === 'chunk')
const css = output.filter(asset => asset.fileName.endsWith('.css')).map(asset => asset.source).join('\n')
if (chunks.length !== 1 || !css) throw new Error('Expected one script and inline CSS')
const js = chunks[0].code.replaceAll(/<\/script/gi, '<\\/script')
const packages = Object.keys(JSON.parse(read('web/package.json')).dependencies)
const notices = ['LICENSE', 'web/public/SHADCN-LICENSE.md']
for (const pkg of packages) {
  for (const name of ['LICENSE', 'LICENSE.md', 'license', 'LICENSE.txt', 'OFL.txt']) {
    const path = 'web/node_modules/' + pkg + '/' + name
    if (existsSync(resolve(repo, path))) {
      notices.push(path)
      break
    }
  }
}
const licenses = notices.map(path => path + '\n' + read(path))
// Portable HTML also runs at file: URLs and static hosts without a route fallback.
const html = read('web/index.html')
  .replace(/<script>\s*\/\/ 旧地址迁移[\s\S]*?<!-- SEO_HEAD -->/, '')
  .replace('href="icon.svg"', () => 'href="' + svg('web/public/icon.svg') + '"')
  .replace(/<link rel="(?:dns-prefetch|preconnect)"[^>]*>/g, '')
  .replace('</head>', () => '<style>' + css + '</style>\n</head>')
  .replace('<script type="module" src="/src/main.tsx"></script>', () => [
    '<script type="application/json" id="desk-snapshot">' + asJson(files) + '</script>',
    '<script type="module">' + js + '</script>',
    '<script type="application/json" id="licenses">' + asJson(licenses) + '</script>',
  ].join('\n'))
if (!html.includes('id="desk-snapshot"') || /<script[^>]+src=/.test(html)) {
  throw new Error('Check web/index.html entry point')
}
const destination = resolve(root, 'dist/Research-Desk.html')
mkdirSync(resolve(root, 'dist'), { recursive: true })
writeFileSync(destination, html)
console.log('Exported', destination, Buffer.byteLength(html), 'bytes')
