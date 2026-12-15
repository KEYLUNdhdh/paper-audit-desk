import { defineConfig, type Plugin } from 'vite'
import react from '@vitejs/plugin-react'
import tailwindcss from '@tailwindcss/vite'
import { execFileSync } from 'node:child_process'
import { createReadStream, existsSync, statSync } from 'node:fs'
import type { IncomingMessage, ServerResponse } from 'node:http'
import { extname, join, normalize, resolve } from 'node:path'

const ROOT = resolve(import.meta.dirname, '..')
const BASE = '/paper-audit-desk/'

// 本地 dev/preview 从仓库根提供运行时数据与静态内容；构建产物不带 data/，
// 发布分支上的 data/ 由 sync-pages.yml 单独维护。
const CONTENT = ['data', 'reports', 'badges', 'prompt', 'tools', 'join-zh.txt']
const TYPES: Record<string, string> = {
  '.json': 'application/json; charset=utf-8',
  '.md': 'text/markdown; charset=utf-8',
  '.txt': 'text/plain; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.py': 'text/plain; charset=utf-8',
}

// data/lean_web.json 在发布时由 tools/web_data.py 生成（见 sync-pages.yml），仓库里没有。
// 本地按 data/lean.json 的修改时间现生成一次并缓存；python3 不可用时回 404，前端退回 lean.json。
let leanWeb: { mtime: number; body: Buffer } | null = null
function leanWebBody(): Buffer | null {
  const source = join(ROOT, 'data', 'lean.json')
  if (!existsSync(source)) return null
  const mtime = statSync(source).mtimeMs
  if (leanWeb?.mtime === mtime) return leanWeb.body
  try {
    const body = execFileSync('python3', [join(ROOT, 'tools', 'web_data.py'), '-'], { maxBuffer: 1 << 30 })
    leanWeb = { mtime, body }
    return body
  } catch {
    return null
  }
}

function serveContent(req: IncomingMessage, res: ServerResponse, next: () => void) {
  const url = decodeURIComponent((req.url || '').split('?')[0])
  if (!url.startsWith(BASE)) return next()
  const rel = url.slice(BASE.length)
  if (!CONTENT.some((p) => rel === p || rel.startsWith(p + '/'))) return next()
  if (rel === 'data/lean_web.json') {
    const body = leanWebBody()
    res.statusCode = body ? 200 : 404
    res.setHeader('content-type', TYPES['.json'])
    res.setHeader('cache-control', 'no-store')
    res.end(body ?? 'not found')
    return
  }
  const file = normalize(join(ROOT, rel))
  if (!file.startsWith(ROOT) || !existsSync(file) || !statSync(file).isFile()) {
    res.statusCode = 404
    res.end('not found')
    return
  }
  res.setHeader('content-type', TYPES[extname(file)] || 'application/octet-stream')
  res.setHeader('cache-control', 'no-store')
  createReadStream(file).pipe(res)
}

function staticContent(): Plugin {
  return {
    name: 'desk-static-content',
    configureServer(server) { server.middlewares.use(serveContent) },
    configurePreviewServer(server) { server.middlewares.use(serveContent) },
  }
}

export default defineConfig({
  base: BASE,
  // 每次构建一个版本号：本机存的旧数据快照只给同一构建用（见 src/lib/store.ts）。
  define: { __DESK_BUILD__: JSON.stringify(new Date().toISOString()) },
  plugins: [react(), tailwindcss(), staticContent()],
  build: {
    outDir: 'dist',
    sourcemap: false,
    // 报告和 KaTeX 让入口包保持小，页面按路由懒加载
    rollupOptions: {
      output: {
        manualChunks(id: string) {
          if (/node_modules\/(react|react-dom|scheduler)\//.test(id)) return 'react-runtime'
          if (id.includes('node_modules/katex')) return 'katex'
          if (id.includes('node_modules/marked') || id.includes('node_modules/dompurify')) return 'markdown'
          return undefined
        },
      },
    },
  },
})
