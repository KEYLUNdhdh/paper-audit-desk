import { Link, Navigate, useLocation } from 'react-router-dom'
import { legacyDashboard } from '../lib/router'

/**
 * 旧静态站的页内锚点（QQ 群、issue 里流通过的地址，如 index.html#bounty）。
 * 入口脚本会先改写已知的 hash；这里再兜一层，避免老地址落到 404。
 */
const LEGACY_ANCHORS: Record<string, string> = {
  bounty: '/results?section=bounty',
  dirs: '/join',
  hunt: '/join',
  branches: '/join',
  steps: '/join',
  tasks: '/join',
  found: '/findings',
}

export default function NotFound() {
  const { pathname, search } = useLocation()
  const anchor = pathname.replace(/^\//, '')
  const legacy = Object.hasOwn(LEGACY_ANCHORS, anchor) ? LEGACY_ANCHORS[anchor] : legacyDashboard(search, '#' + anchor)
  if (legacy) return <Navigate to={legacy} replace />

  return (
    <div className="wrap empty-page">
      <h1 className="display mt-3 text-4xl">找不到这条记录</h1>
      <p className="mt-3 text-sm text-dim">地址可能写错了，或者这条结论已经被撤回。</p>
      <div className="cover-actions">
        <Link className="action-main" to="/">回首页</Link>
        <Link className="action-alt" to="/findings">看问题与证据</Link>
      </div>
    </div>
  )
}
