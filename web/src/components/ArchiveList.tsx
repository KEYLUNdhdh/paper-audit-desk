import { useDeferredValue, useMemo, useState } from 'react'
import { useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { num, str, term } from '../lib/format'
import SearchInput from './SearchInput'
import Pagination from './Pagination'
import LedgerRow from './LedgerRow'
import Tag from './Tag'
import Skeleton from './Skeleton'
import ErrorBar from './ErrorBar'
import PaperDrawer from './PaperDrawer'
import { arxivUrl } from '../lib/site'

const FILTERS = [
  ['all', '全部'],
  ['bad', '有问题或历史线索'],
  ['ours', '内部审计'],
  ['peer', '参与者提交'],
] as const

type FilterKey = (typeof FILTERS)[number][0]

/**
 * 旧流程档案：2026-12-10 停收前的 Python 审计和内部审计记录，只读。
 * 挂载时才加载 submissions.json（约 0.9MB），所以「论文」页默认折叠、点开才挂。
 * showList=false 时只挂抽屉：别处用 ?archive=编号 直接打开某篇的旧报告。
 */
export default function ArchiveList({ showList = true }: { showList?: boolean }) {
  const { data, loading, error, retry } = useData(
    ['papers', 'submissions', 'tasks', 'claims', 'overview'],
    ['papers', 'submissions', 'tasks', 'claims'],
  )
  const [params, setParams] = useSearchParams()
  const paperId = params.get('archive')
  const [q, setQ] = useState('')
  const [filter, setFilter] = useState<FilterKey>('all')
  const [page, setPage] = useState(1)
  const deferredQ = useDeferredValue(term(q))

  const rows = useMemo(() => {
    const papers = data.papers || []
    const tasks = data.tasks || []
    const subs = data.submissions || []
    const subsOf: Record<string, typeof subs> = {}
    subs.forEach((s) => { (subsOf[s.paper] ||= []).push(s) })

    const SEV: Record<string, number> = { 实质性: 3, 轻微: 2, 笔误: 1 }
    const peerMap: Record<string, { users: Set<string>; items: Record<string, string> }> = {}
    subs.filter((s) => s.status !== 'rejected' && (s.confirmed || []).length).forEach((s) => {
      const g = (peerMap[s.paper] ||= { users: new Set(), items: {} })
      g.users.add(str(s.user))
      ;(s.confirmed || []).forEach((c) => {
        const old = g.items[str(c.label)]
        if (!old || (SEV[str(c.severity)] || 0) < (SEV[old] || 0)) g.items[str(c.label)] = str(c.severity)
      })
    })
    const peerOf = Object.fromEntries(Object.entries(peerMap).map(([id, g]) => [id, { ...g, users: [...g.users], top: Math.max(0, ...Object.values(g.items).map((v) => SEV[v] || 0)) }]))
    const citeOf: Record<string, number | null> = {}
    ;[...tasks, ...papers].forEach((t) => { if (t.citations != null) citeOf[t.id] = num(t.citations) })

    const taskTitles = new Map(tasks.map((t) => [t.id, str(t.title)]))
    const known = new Set(papers.map((p) => p.id))
    const list = [
      ...papers.map((p) => ({ id: p.id, title: str(p.title), kind: 'ours' as const, paper: p })),
      ...Object.keys(subsOf)
        .filter((id) => !known.has(id) && subsOf[id].some((s) => s.status !== 'rejected'))
        .map((id) => ({ id, title: '', kind: 'peer' as const, paper: undefined })),
    ].map((r) => ({ ...r, title: r.title || taskTitles.get(r.id) || '', cites: citeOf[r.id] ?? null }))
      .sort((a, b) => (b.cites ?? -1) - (a.cites ?? -1))

    const isBad = (r: (typeof list)[number]) => (r.kind === 'ours' && r.paper?.substantive === true || r.paper?.substantive === 'True') || !!peerOf[r.id]
    const tagOf = (r: (typeof list)[number]) => {
      if (r.kind === 'ours' && (r.paper?.substantive === true || r.paper?.substantive === 'True')) return { label: '实质性问题', tone: 'vermilion' as const }
      if (peerOf[r.id]) return { label: '历史线索 · 待 Lean 形式化', tone: 'amber' as const }
      if (r.kind === 'ours') return r.paper?.pending && num(r.paper.pending) > 0
        ? { label: num(r.paper.pending) + ' 条待复核', tone: 'amber' as const }
        : { label: '已审计', tone: 'neutral' as const }
      const ss = (subsOf[r.id] || []).filter((s) => s.status !== 'rejected')
      if (ss.some((s) => s.status === 'needs_check') || data.claims?.[r.id]?.status === 'check') return { label: '等交叉复核', tone: 'amber' as const }
      return ss.some((s) => num(s.fails) > 0) ? { label: 'fail 未获第二人一致', tone: 'neutral' as const } : { label: '未发现问题', tone: 'mineral' as const }
    }
    return { list, isBad, tagOf, subsOf, peerOf }
  }, [data])

  const { list, isBad, tagOf } = rows

  const hits = useMemo(() => {
    const pass = (r: (typeof list)[number]) =>
      filter === 'all' || (filter === 'bad' ? isBad(r) : r.kind === filter)
    return list.filter((r) => pass(r) && (!deferredQ || [r.id, r.title, ...(rows.subsOf[r.id] || []).map((s) => str(s.user))].join(' ').toLowerCase().includes(deferredQ)))
  }, [list, filter, deferredQ, isBad, rows.subsOf])

  const pageSize = 20
  const pages = Math.max(1, Math.ceil(hits.length / pageSize))
  const current = Math.min(page, pages)
  const pageRows = hits.slice((current - 1) * pageSize, current * pageSize)

  const open = (id: string) => {
    setParams((p) => { const n = new URLSearchParams(p); n.set('archive', id); return n }, { replace: false })
  }
  const close = () => {
    setParams((p) => { const n = new URLSearchParams(p); n.delete('archive'); return n }, { replace: true })
  }

  const totalPapers = loading && !data.papers ? '—' : list.length
  const totalSubs = loading && !data.submissions ? '—' : (data.submissions || []).length

  return (
    <div>
      {error && <ErrorBar onRetry={retry} />}
      {showList && (
      <div>
        <p className="mb-4 max-w-3xl text-sm leading-7 text-dim">
          共 <span className="num text-ink">{totalPapers}</span> 篇、<span className="num text-ink">{totalSubs}</span> 份提交，来自 2026-12-10 停收前的 Python 审计。这些结果没有经过 Lean，不算进全站统计。
        </p>
        <div className="flex flex-wrap items-center justify-between gap-3">
          <SearchInput value={q} onChange={(v) => { setQ(v); setPage(1) }} label="搜索旧流程档案" placeholder="搜索论文编号、标题或用户名" className="w-full max-w-md" />
          <div className="grid w-full grid-cols-2 gap-2 sm:flex sm:w-auto sm:flex-wrap">
            {FILTERS.map(([key, label]) => {
              const count = key === 'all' ? list.length : key === 'bad' ? list.filter(isBad).length : list.filter((r) => r.kind === key).length
              return (
                <button
                  key={key}
                  type="button"
                  onClick={() => { setFilter(key); setPage(1) }}
                  aria-pressed={filter === key}
                  className={'inline-flex h-10 items-center gap-1.5 whitespace-nowrap border px-3 text-xs transition-colors ' + (filter === key ? 'border-ink bg-ink text-bg' : 'border-line text-dim hover:border-dim hover:text-ink')}
                >
                  {label} <span className="num opacity-70">{count}</span>
                </button>
              )
            })}
          </div>
        </div>

        <div className="mt-6 hairline" aria-hidden="true" />

        <div className="mt-2">
          {loading && !data.papers ? <Skeleton rows={8} /> : pageRows.length ? (
            <div>
              {pageRows.map((r) => {
                const { title } = r
                return (
                  <LedgerRow
                    key={r.id}
                    id={r.id}
                    title={title}
                    cites={r.cites}
                    titleHref={arxivUrl(r.id)}
                    tail={<Tag tag={tagOf(r)} />}
                    onClick={() => open(r.id)}
                    className="cursor-pointer"
                    action={
                      <button
                        type="button"
                        aria-haspopup="dialog"
                        aria-label={'查看 ' + r.id + ' 的审计报告' + (title ? '《' + title + '》' : '')}
                        onClick={(e) => { e.stopPropagation(); open(r.id) }}
                        className="inline-flex h-9 items-center border border-line px-3 text-xs text-dim transition-colors hover:border-dim hover:text-ink"
                      >
                        报告
                      </button>
                    }
                  />
                )
              })}
            </div>
          ) : (
            <p className="py-10 text-sm text-dim">没有匹配的记录。</p>
          )}
        </div>

        <Pagination page={current} pages={pages} onChange={setPage} total={hits.length} unit="篇" />
      </div>
      )}

      <PaperDrawer
        id={paperId}
        data={{ papers: data.papers || [], tasks: data.tasks || [], claims: data.claims || {}, submissions: data.submissions || [], overview: data.overview }}
        onClose={close}
      />
    </div>
  )
}
