/**
 * 构建期 base（GitHub Pages 项目站是 '/paper-audit-desk'，去掉结尾斜杠）。
 * Cloudflare Pages 镜像把同一份产物挂在站点根，所以它只是默认值，不能直接当 basename 用。
 * 注意：vitest 里 import.meta.env.BASE_URL 是 '/'（vite.config 的 base 不参与测试），
 * 所以 base 做成可传参的默认值，单测用真实部署 base 验证，不依赖测试环境的 env。
 */
export const APP_BASE = import.meta.env.BASE_URL.replace(/\/$/, '')

/**
 * BrowserRouter 的 basename：当前地址落在 base 之下（项目站）就用 base；
 * 否则用站点根 ''（Cloudflare 镜像下地址栏是 /join、/user 这类根路径）。
 * 只认 '<base>/' 前缀：'/paper-audit-desk' 这种没有结尾斜杠的地址不算项目站路径。
 */
export function routerBasename(pathname: string, base: string = APP_BASE): string {
  return pathname.startsWith(base + '/') ? base : ''
}

export const dashboardSections = {
  overview: '审计概览', pool: '论文分布', confirmed: '最新 Lean 确认', trend: '提交趋势',
  directions: '方向进度', 'desk-ai': 'AI 待办', 'next-paper': '选一篇论文',
}

export function dashboardSection(search: string, hash: string) {
  const section = new URLSearchParams(search).get('section') || hash.slice(1)
  return Object.hasOwn(dashboardSections, section) ? section : ''
}

// Preserve shared links from when the home page also contained the dashboard.
export function legacyDashboard(search: string, hash: string) {
  const params = new URLSearchParams(search)
  const section = dashboardSection(search, hash)
  if (!section && !params.has('direction') && !params.has('pool')) return null
  if (section) params.set('section', section)
  return '/dashboard?' + params.toString()
}
