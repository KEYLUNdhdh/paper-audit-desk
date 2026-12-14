import { useEffect, useMemo, useState } from 'react'
import { Search } from 'lucide-react'
import { useData } from '../lib/useData'
import { matrixGroups, states } from '../lib/matrix'
import { overviewSets, type PoolState } from '../lib/stats'
import PoolReader from './PoolReader'
import Drawer from './Drawer'
import ErrorBar from './ErrorBar'

export type LibraryScope = PoolState | 'all' | 'saved' | 'quick'
export type OpenLibrary = (scope: LibraryScope, topic?: string) => void

export function LibraryTrigger({ show }: { show: OpenLibrary }) {
  useEffect(() => {
    function shortcut(event: KeyboardEvent) {
      if (event.defaultPrevented || event.isComposing || event.repeat || event.altKey || event.shiftKey) return
      const modifier = event.ctrlKey || event.metaKey
      if (modifier ? event.key.toLowerCase() !== 'k' : event.key !== '/') return
      if (document.querySelector('dialog[open]') || (event.target instanceof HTMLElement &&
        (event.target.isContentEditable || event.target.closest('input, textarea, select')))) return
      event.preventDefault()
      show(modifier ? 'quick' : 'all')
    }
    window.addEventListener('keydown', shortcut)
    return () => window.removeEventListener('keydown', shortcut)
  }, [show])

  const shortcut = /Mac|iPhone|iPad/.test(navigator.platform) ? '⌘ K' : 'Ctrl K'
  return (
    <button type="button" className="tool-chip library-trigger" aria-haspopup="dialog"
      title={'搜索论文和页面（' + shortcut + '）'} aria-label="搜索论文和页面" aria-keyshortcuts="Control+k Meta+k /"
      onClick={() => show('quick')}>
      <Search size={16} /><span>搜索论文和页面</span><kbd>{shortcut}</kbd>
    </button>
  )
}

// 按需加载审计池，避免其他页面首屏请求整份论文数据。
export default function Library({ scope, topic = '', onClosed }: { scope: LibraryScope; topic?: string; onClosed: () => void }) {
  const { data, error, retry } = useData(['tasks', 'claims', 'overview', 'directions'], ['tasks', 'claims', 'overview', 'directions'])
  const [open, setOpen] = useState(true)
  const [reading, setReading] = useState({
    group: Object.keys(states).indexOf(scope), offset: 0, query: '',
  })
  const matrix = useMemo(() => {
    const { audited, unreviewedOwners } = overviewSets(data.overview)
    return matrixGroups(data.tasks || [], data.claims || {}, audited, data.directions || [], unreviewedOwners)
  }, [data])
  const dialog = { open, onClose: () => setOpen(false), onClosed }
  if (!data.tasks || !data.claims || !data.overview || !data.directions) {
    return <Drawer {...dialog} title="审计池论文">
      {error ? <ErrorBar onRetry={retry} /> : <p role="status">正在载入论文…</p>}
    </Drawer>
  }
  return <PoolReader {...dialog} groups={matrix.status} statuses={matrix.status} topics={matrix.topic}
    tasks={data.tasks} perCell={10} reading={reading} onChange={setReading} quick={scope === 'quick'} paged initialTopic={topic} initialSaved={scope === 'saved'} />
}
