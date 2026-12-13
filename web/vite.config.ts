import { defineConfig, type Plugin } from 'vite'
import react from '@vitejs/plugin-react'
import tailwindcss from '@tailwindcss/vite'
import { createReadStream, existsSync, statSync } from 'node:fs'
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

function staticContent(): Plugin {
  return {
    name: 'desk-static-content',
    configureServer(server) {
      server.middlewares.use((req, res, next) => {
        const url = decodeURIComponent((req.url || '').split('?')[0])
        if (!url.startsWith(BASE)) return next()
        const rel = url.slice(BASE.length)
        if (!CONTENT.some((p) => rel === p || rel.startsWith(p + '/'))) return next()
        const file = normalize(join(ROOT, rel))
        if (!file.startsWith(ROOT) || !existsSync(file) || !statSync(file).isFile()) {
          res.statusCode = 404
          res.end('not found')
          return
        }
        res.setHeader('content-type', TYPES[extname(file)] || 'application/octet-stream')
        res.setHeader('cache-control', 'no-store')
        createReadStream(file).pipe(res)
      })
    },
    configurePreviewServer(server) {
      server.middlewares.use((req, res, next) => {
        const url = decodeURIComponent((req.url || '').split('?')[0])
        if (!url.startsWith(BASE)) return next()
        const rel = url.slice(BASE.length)
        if (!CONTENT.some((p) => rel === p || rel.startsWith(p + '/'))) return next()
        const file = normalize(join(ROOT, rel))
        if (!file.startsWith(ROOT) || !existsSync(file) || !statSync(file).isFile()) {
          res.statusCode = 404
          res.end('not found')
          return
        }
        res.setHeader('content-type', TYPES[extname(file)] || 'application/octet-stream')
        res.setHeader('cache-control', 'no-store')
        createReadStream(file).pipe(res)
      })
    },
  }
}

export default defineConfig({
  base: BASE,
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
