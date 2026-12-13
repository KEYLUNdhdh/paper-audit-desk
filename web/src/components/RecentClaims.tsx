import { useReturning, useVisitState } from '../lib/useVisit'
import { useMemo } from 'react'
import { Link } from 'react-router-dom'
import { useData } from '../lib/useData'
import { fmtInt, relTime } from '../lib/format'
import { useInView } from '../lib/useInView'
import Section from './Section'
import Avatar from './Avatar'
import MathText from './MathText'
import Skeleton from './Skeleton'
import ErrorBar from './ErrorBar'
import Drawer from './Drawer'
import SearchInput from './SearchInput'
import Pagination from './Pagination'
import { userPath } from '../lib/site'
import type { Claim } from '../lib/types'

const PAGE_SIZE = 20

interface ClaimRow {
  id: string
  user: string
  status: string
  at: string
  title: string
  dirName: string
  statusLabel: string
  /** 仅 claimed 有：24 小时租约已用百分比（0–100） */
  leasePct: number | null
}

const STATUS_TONE: Record<string, string> = {
  审计中: 'text-amber',
  交叉复核中: 'text-amber',
  '等另一个人交叉复核，可以领': 'text-amber',
  已审完: 'text-mineral',
}

function statusOf(claim: Claim): string {
  if (claim.status === 'claimed') return claim.check_for ? '交叉复核中' : '审计中'
  if (claim.status === 'check') return '等另一个人交叉复核，可以领'
  if (claim.status === 'done') return '已审完'
  return claim.status || '未知状态'
}

const stamp = (iso: string): number => {
  const t = Date.parse(iso)
  return Number.isFinite(t) ? t : 0
}

const newestFirst = (a: ClaimRow, b: ClaimRow): number => stamp(b.at) - stamp(a.at)

/**
 * 领取记录：先展示 5 条，全部记录进 Drawer 分页。
 * 组件挂载时只渲染 Skeleton；接近视口（useInView，rootMargin 400px）后才 useData，
 * 避免首屏为下方区块拉取 claims/tasks/papers/directions。刻意不加载 submissions.json。
 */
export default function RecentClaims({ ready = true }: { ready?: boolean }) {
  const returning = useReturning()
  // 先等上方榜单/先驱者渲染出最终高度，否则初始页太短会把本区块错判为"接近视口"。
  const [ref, inView] = useInView<HTMLDivElement>('400px', ready)
  return (
    <div ref={ref} data-contents-anchor="" tabIndex={-1} aria-label="领取记录" role="group">
      {inView || returning ? (
        <RecentClaimsBody />
      ) : (
        <Section
          id="claims"
          title="领取记录"
          hint={<span>正在领的和已经交过的 · 领取 24 小时内有效</span>}
        >
          <Skeleton rows={5} height={64} />
        </Section>
      )}
    </div>
  )
}

function RecentClaimsBody() {
  const { data, loading, error, retry } = useData(
    ['claims', 'tasks', 'papers', 'directions', 'overview'],
    ['claims'],
  )
  const [open, setOpen] = useVisitState('claimsOpen', false)
  const [q, setQ] = useVisitState('claimsQ', '')
  const [page, setPage] = useVisitState('claimsPage', 1)

  const rows = useMemo(() => {
    const titles = new Map<string, string>()
    const topics = new Map<string, string>()
    for (const t of data.tasks || []) {
      if (t.title) titles.set(t.id, t.title)
      if (t.topic) topics.set(t.id, t.topic)
    }
    for (const p of data.papers || []) {
      if (p.title) titles.set(p.id, p.title)
      if (p.topic) topics.set(p.id, p.topic)
    }
    const dirNames = new Map((data.directions || []).map((d) => [d.id, d.name || '']))
    const now = Date.now()

    const list: ClaimRow[] = Object.entries(data.claims || {}).map(([id, claim]) => {
      const status = claim.status || ''
      const at = claim.at || ''
      const lease = status === 'claimed' && at ? Math.min(100, Math.max(0, Math.round(((now - stamp(at)) / 86_400_000) * 100))) : null
      return {
        id,
        user: claim.user || claim.auditors?.[0] || 'unknown',
        status,
        at,
        title: titles.get(id) || '',
        dirName: dirNames.get(topics.get(id) || '') || '',
        statusLabel: statusOf(claim),
        leasePct: lease,
      }
    })

    const active = list.filter((r) => r.status === 'claimed' || r.status === 'check').sort(newestFirst)
    const done = list.filter((r) => r.status === 'done').sort(newestFirst)
    const rest = list.filter((r) => r.status !== 'claimed' && r.status !== 'check' && r.status !== 'done').sort(newestFirst)
    return [...active, ...done, ...rest]
  }, [data])

  const hits = useMemo(() => {
    const needle = q.trim().toLowerCase()
    if (!needle) return rows
    return rows.filter((r) =>
      [r.user, r.id, r.title, r.dirName, r.statusLabel].join(' ').toLowerCase().includes(needle),
    )
  }, [rows, q])

  const pages = Math.max(1, Math.ceil(hits.length / PAGE_SIZE))
  const safePage = Math.min(page, pages)
  const pageRows = hits.slice((safePage - 1) * PAGE_SIZE, safePage * PAGE_SIZE)

  const search = (value: string) => {
    setQ(value)
    setPage(1)
  }

  return (
    <Section
      id="claims"
      title="领取记录"
      hint={<span>正在领的和已经交过的 · 领取 24 小时内有效</span>}
      actions={
        rows.length ? (
          <button
            type="button"
            className="link-quiet text-base"
            aria-haspopup="dialog"
            onClick={() => setOpen(true)}
          >
            查看全部 {fmtInt(rows.length)} 条
          </button>
        ) : null
      }
    >
      {error && !data.claims ? <ErrorBar onRetry={retry} /> : null}
      {loading && !data.claims ? <Skeleton rows={5} height={64} /> : null}
      {!loading && !error && rows.length === 0 ? (
        <p className="py-4 text-base text-dim">还没有领取记录。去加入页把论文结论写成 Lean 命题吧。</p>
      ) : null}
      {rows.length > 0 ? (
        <div data-claim-list>{rows.slice(0, 5).map((row) => <ClaimLine key={row.id} row={row} />)}</div>
      ) : null}

      <Drawer open={open} title={`领取记录 · ${fmtInt(rows.length)} 条`} onClose={() => setOpen(false)}
        resetOn={safePage + ':' + q}
        toolbar={<SearchInput
          value={q}
          onChange={search}
          label="搜索领取记录"
          placeholder="搜索用户名、论文编号或标题"
        />}
        footer={<Pagination page={safePage} pages={pages} total={hits.length} unit="条" onChange={setPage} />}
      >
        {pageRows.map((row) => <ClaimLine key={row.id} row={row} />)}
        {hits.length === 0 && <p className="py-3 text-base text-dim">没有匹配的记录。</p>}
      </Drawer>
    </Section>
  )
}

function ClaimLine({ row }: { row: ClaimRow }) {
  return (
    <div data-claim-row data-status={row.status} className="border-b border-line py-3">
      <div className="flex items-start gap-3">
        <Avatar user={row.user} size={26} />
        <div className="min-w-0 flex-1">
          <Link
            state={{ fromList: '领取记录' }}
            to={'/results?paper=' + encodeURIComponent(row.id)}
            className="activity-title flex min-w-0 items-baseline gap-2 hover:underline"
            title={row.title || row.id}
          >
            <span className="num shrink-0 text-xs text-dim">{row.id}</span>
            <span className="min-w-0 truncate text-base">
              <MathText text={row.title || '（标题待补）'} />
            </span>
          </Link>
          <p className="mt-1 text-xs leading-5 text-dim">
            <Link className="whitespace-nowrap hover:text-ink hover:underline" to={userPath(row.user)}>
              @{row.user}
            </Link>
            {row.dirName ? <span className="whitespace-nowrap"> · {row.dirName}</span> : null}
            <span> · </span>
            <span className={'whitespace-nowrap ' + (STATUS_TONE[row.statusLabel] || 'text-dim')}>
              {row.statusLabel}
            </span>
          </p>
        </div>
        <div className="w-16 shrink-0 text-right">
          <span data-rel-time className="num text-xs text-dim" title={row.at}>{relTime(row.at)}</span>
          {row.leasePct !== null ? (
            <div
              role="progressbar"
              aria-valuemin={0}
              aria-valuemax={100}
              aria-valuenow={row.leasePct}
              aria-label={`24 小时租约已用 ${row.leasePct}%`}
              className="ml-auto mt-1.5 h-1 w-16 overflow-hidden bg-line"
            >
              <span className="block h-full bg-amber" style={{ width: row.leasePct + '%' }} />
            </div>
          ) : null}
        </div>
      </div>
    </div>
  )
}
