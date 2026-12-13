import { describe, expect, it } from 'vitest'
import { APP_BASE, dashboardSection, legacyDashboard, routerBasename } from '../src/lib/router'

// 真实部署的构建期 base：GitHub Pages 项目站挂在 /paper-audit-desk/ 下，Cloudflare 镜像挂在站点根。
// （vitest 里 import.meta.env.BASE_URL 是 '/'，所以这里显式传 base，不依赖测试环境的 env。）
const PAGES_BASE = '/paper-audit-desk'

describe('routerBasename', () => {
  it('项目站子路由用项目站 base', () => {
    expect(routerBasename('/paper-audit-desk/join', PAGES_BASE)).toBe(PAGES_BASE)
  })

  it('项目站根（带结尾斜杠）用项目站 base', () => {
    expect(routerBasename('/paper-audit-desk/', PAGES_BASE)).toBe(PAGES_BASE)
  })

  it('Cloudflare 镜像的根路径子路由不走 base', () => {
    expect(routerBasename('/join', PAGES_BASE)).toBe('')
  })

  it('镜像根路径不走 base', () => {
    expect(routerBasename('/', PAGES_BASE)).toBe('')
  })

  it('没有结尾斜杠的 /paper-audit-desk 不算项目站路径', () => {
    expect(routerBasename('/paper-audit-desk', PAGES_BASE)).toBe('')
  })

  it('同前缀但不是项目站的路径不误判', () => {
    expect(routerBasename(PAGES_BASE + '-x/join', PAGES_BASE)).toBe('')
  })

  it('不传 base 时用构建期 APP_BASE', () => {
    expect(routerBasename(APP_BASE + '/join')).toBe(APP_BASE)
    expect(routerBasename('/join')).toBe('')
  })

  it('APP_BASE 去掉结尾斜杠', () => {
    expect(APP_BASE.endsWith('/')).toBe(false)
  })
})

describe('dashboard deep links', () => {
  it('keeps the introduction and unrelated hashes on the home page', () => {
    expect(legacyDashboard('?section=progress', '')).toBeNull()
    expect(legacyDashboard('', '#journey')).toBeNull()
    expect(legacyDashboard('?v=25', '#purpose')).toBeNull()
    expect(dashboardSection('?section=constructor', '')).toBe('')
  })

  it('moves old paper filters and statistics anchors to the dashboard', () => {
    expect(legacyDashboard('?pool=seq&state=audited', '')).toBe('/dashboard?pool=seq&state=audited')
    expect(legacyDashboard('?direction=nt', '#directions')).toBe('/dashboard?direction=nt&section=directions')
    expect(legacyDashboard('?section=desk-ai', '')).toBe('/dashboard?section=desk-ai')
    expect(dashboardSection('', '#pool')).toBe('pool')
    expect(dashboardSection('?section=trend', '#pool')).toBe('trend')
  })
})
