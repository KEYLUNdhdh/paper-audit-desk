import { History, RefreshCw } from 'lucide-react'
import { live, refresh, usePublicationStatus } from '../lib/live'

export default function UpdateTime({ updated, sync }: {
  updated?: string
  sync?: { status: 'idle' | 'checking' | 'stale'; check: () => Promise<void> }
}) {
  const publication = usePublicationStatus()
  const status = sync?.status ?? publication
  if (!updated) return null
  if (!live && !sync) return <span className="snapshot-time"><History size={15} />更新于 {updated}</span>

  const stale = status === 'stale'
  const title = stale ? '暂时无法同步，保留上次数据。点击重试' : sync
    ? '页面可见时每 15 秒检查审计进展。点击立即检查' : '页面打开时每分钟检查 GitHub 更新。点击立即检查'
  return (
    <button type="button" className="snapshot-time publication-time" title={title}
      aria-label={title + '，数据更新于 ' + updated} aria-busy={status === 'checking'}
      onClick={() => void (sync ? sync.check() : refresh())}>
      <RefreshCw size={15} aria-hidden="true" />
      {stale ? '同步失败 · ' : '更新于 '}{updated}
    </button>
  )
}
