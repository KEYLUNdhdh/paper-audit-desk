import { useCallback, useDeferredValue, useMemo, useState } from 'react'
import { Link } from 'react-router-dom'
import Section from './Section'
import LedgerRow from './LedgerRow'
import Tag from './Tag'
import Drawer from './Drawer'
import ClaimDrawer from './ClaimDrawer'
import SearchInput from './SearchInput'
import Pagination from './Pagination'
import Skeleton from './Skeleton'
import { fmtInt, term } from '../lib/format'
import { bountyEntries, type BountyEntry } from '../lib/bounty'
import { arxivUrl } from '../lib/site'
import type { Claim, Direction, Task } from '../lib/types'

const PAGE_SIZE = 50

export default function BountyBoard({
  tasks,
  claims,
  audited,
  unreviewedOwners,
  directions,
  hint,
  title = '赏金榜',
  loading = false,
  limit = 5,
}: {
  tasks: Task[]
  claims: Record<string, Claim>
  /** 已审论文（stats 口径），不再列进赏金榜。 */
  audited?: Set<string>
  unreviewedOwners?: ReadonlyMap<string, string>
  directions: Direction[]
  hint: React.ReactNode
  title?: string
  loading?: boolean
  limit?: number
}) {
  const rows = useMemo(() => bountyEntries(tasks, claims, audited, unreviewedOwners),
    [tasks, claims, audited, unreviewedOwners])
  // 默认几行常被「历史线索」占满；知名作者与里程碑论文另起一小块，保证首屏看得到。
  const spot = useMemo(() => rows.slice(limit).filter((r) => r.spotlight).slice(0, limit), [rows, limit])
  const [listOpen, setListOpen] = useState(false)
  const [picked, setPicked] = useState<Task | null>(null)
  const [q, setQ] = useState('')
  const [page, setPage] = useState(1)
  const query = useDeferredValue(term(q))

  const hits = useMemo(() => {
    if (!query) return rows
    return rows.filter((r) => (r.id + ' ' + r.title + ' ' + r.spotlight).toLowerCase().includes(query))
  }, [rows, query])

  const pages = Math.max(1, Math.ceil(hits.length / PAGE_SIZE))
  const current = Math.min(page, pages)
  const pageRows = hits.slice((current - 1) * PAGE_SIZE, current * PAGE_SIZE)

  const openList = useCallback(() => {
    setQ('')
    setPage(1)
    setListOpen(true)
  }, [])
  const closeList = useCallback(() => setListOpen(false), [])
  const closeClaim = useCallback(() => setPicked(null), [])

  return (
    <>
      <Section
        id="bounty"
        title={title}
        hint={hint}
        actions={
          rows.length > limit ? (
            <button type="button" onClick={openList} aria-haspopup="dialog" className="link-quiet text-base">
              查看全部 <span className="num">{fmtInt(rows.length)}</span> 篇
            </button>
          ) : null
        }
      >
        {loading ? (
          <Skeleton rows={limit} />
        ) : rows.length ? (
          <div>
            {rows.slice(0, limit).map((entry) => (
              <BountyLedgerRow key={entry.id} entry={entry} onClaim={setPicked} />
            ))}
            {spot.length > 0 && (
              <details className="bounty-extra">
                <summary>知名作者与里程碑论文 · {spot.length} 篇</summary>
                {spot.map((entry) => (
                  <BountyLedgerRow key={entry.id} entry={entry} onClaim={setPicked} className="ledger-spot" />
                ))}
              </details>
            )}
          </div>
        ) : (
          <p className="py-4 text-sm text-dim">
            待领池空了，去<Link className="link-quiet" to="/community">社区</Link>推荐几篇。
          </p>
        )}
      </Section>

      <Drawer
        open={listOpen}
        label={`赏金榜 · ${fmtInt(rows.length)} 篇`}
        title={
          <>
            赏金榜 · <span className="num">{fmtInt(rows.length)}</span> 篇
          </>
        }
        onClose={closeList}
        resetOn={current + ':' + query}
        toolbar={<SearchInput
          value={q}
          onChange={(v) => {
            setQ(v)
            setPage(1)
          }}
          label="搜索赏金榜"
          placeholder="搜索编号、标题或作者标签"
        />}
        footer={<Pagination page={current} pages={pages} onChange={setPage} total={hits.length} unit="篇" />}
      >
        <p className="mb-1 text-xs leading-6 text-dim">按引用数降序；有历史线索的在行尾标出。</p>
        {pageRows.length ? (
          <div>
            {pageRows.map((entry) => (
              <BountyLedgerRow key={entry.id} entry={entry} onClaim={setPicked} />
            ))}
          </div>
        ) : (
          <p className="py-6 text-sm text-dim">没有匹配的待领论文。</p>
        )}
      </Drawer>

      <ClaimDrawer task={picked} claims={claims} directions={directions} onClose={closeClaim} />
    </>
  )
}

function BountyLedgerRow({
  entry,
  onClaim,
  className,
}: {
  entry: BountyEntry
  onClaim: (task: Task) => void
  className?: string
}) {
  return (
    <LedgerRow
      className={className}
      id={entry.id}
      title={entry.title}
      titleHref={arxivUrl(entry.id)}
      cites={entry.citations}
      tail={
        <>
          {entry.spotlight && <Tag tag={{ label: entry.spotlight, tone: 'spot' }} />}
          <Tag tag={entry.tail} />
        </>
      }
      action={
        <button
          type="button"
          className="whitespace-nowrap border border-line px-2.5 py-1.5 text-xs text-ink transition-colors hover:border-dim hover:bg-surface-2"
          aria-haspopup="dialog"
          aria-label={'领题 prompt：' + entry.id + (entry.title ? ' ' + entry.title : '')}
          title="拿到这题的领题 prompt，交给 AI 形式化"
          onClick={() => onClaim(entry.task)}
        >
          领题 prompt
        </button>
      }
    />
  )
}
