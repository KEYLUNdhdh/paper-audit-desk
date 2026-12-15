import { useVisitState } from '../lib/useVisit'
import { useRowMotion } from '../lib/useRowMotion'
import { useSelectionRail } from '../lib/useSelectionRail'
import { NoMatch } from './Panel'
import { createContext, useContext, useDeferredValue, useMemo, useRef, useState, type CSSProperties } from 'react'
import Drawer from './Drawer'
import { ArrowRight, Check, ChevronDown, CircleCheck, Clock3, Files, List, ScanSearch, Send, Rows3, SlidersHorizontal } from 'lucide-react'
import { Link, useSearchParams } from 'react-router-dom'
import SearchInput from './SearchInput'
import Pagination from './Pagination'
import Skeleton from './Skeleton'
import Tag from './Tag'
import SealBadge from './SealBadge'
import MathText from './MathText'
import PaperLink from './PaperLink'
import { str } from '../lib/format'
import { isLeanDone } from '../lib/desk'
import { arxivUrl, issueUrl, newIssueUrl, userPath } from '../lib/site'
import {
  filterLeanEntries,
  type LeanFilter,
  leanClaimNotices,
  leanFileUrl,
  leanFormEntries,
  leanFormNotices,
  leanKpis,
  leanStatusTag,
  searchLeanEntries,
  type LeanFormEntry,
} from '../lib/lean'
import type { LeanClaim, LeanData, LeanFormSkipped, OwnersData } from '../lib/types'
import { claimOwner, type ClaimOwner } from '../lib/owners'

const PAGE_SIZE = 20
const all = { key: 'all', name: '全部记录', unit: '份', Icon: Files } as const
const filters = [
  { key: 'forms', name: '参与者提交', unit: '份', Icon: Send },
  { key: 'frozen', name: '待证明', unit: '条', Icon: Clock3 },
  { key: 'proved', name: '已证明', unit: '条', Icon: CircleCheck },
  { key: 'done', name: '问题已公示', unit: '条', Icon: ScanSearch },
] as const
const densityKey = 'desk.lean.compact'

/** 命题「谁负责」：后端 data/owners.json（lean_desk.claim_owners），没加载到就不显示。 */
const OwnerCtx = createContext<OwnersData | null>(null)
/** 白话说明和跳过理由（lean_text.json）的状态：还在后台加载，或没取到（带重试）。 */
type TextState = { pending: boolean; retry?: () => void }
const TextCtx = createContext<TextState>({ pending: false })

export default function LeanPropositions({ lean, titles, published, loading = false, emptyPaper, owners, textPending = false, textRetry }: {
  textPending?: boolean
  /** 文字没取到时给的重试；有它就在展开处显示「没取到 · 重试」。 */
  textRetry?: () => void
  emptyPaper?: React.ReactNode
  owners?: OwnersData | null
  lean?: LeanData | null
  titles: Record<string, string>
  published: ReadonlySet<string>
  loading?: boolean
}) {
  const [params, setParams] = useSearchParams()
  const [choosing, setChoosing] = useState(false)
  const q = params.get('paper') ?? params.get('q') ?? ''
  const filter: LeanFilter = filters.find(f => f.key === params.get('filter'))?.key ?? 'all'
  const page = Math.max(1, Math.trunc(Number(params.get('page'))) || 1)
  const sort = params.get('sort') === 'oldest' ? 'oldest' : 'newest'
  const anchor = useRef<HTMLDivElement>(null)
  const [compact, setCompact] = useState(() => {
    try { return localStorage.getItem(densityKey) === '1' } catch { return false }
  })
  const [ledger, captureRows] = useRowMotion(':scope > details', [filter, sort, compact, page].join('-'))
  function chooseDensity(value: boolean) {
    if (value === compact) return
    captureRows()
    setCompact(value)
    try { localStorage.setItem(densityKey, value ? '1' : '0') } catch { /* 本地存储不可用时只保留本次选择 */ }
  }
  function update(changes: Record<string, string>, replace = false) {
    if ('filter' in changes || 'sort' in changes || 'page' in changes) captureRows()
    const next = new URLSearchParams(params)
    next.delete('section')
    next.delete('page')
    for (const [key, value] of Object.entries(changes)) {
      if (value) next.set(key, value)
      else next.delete(key)
    }
    setParams(next, { replace, state: { editingList: true } })
  }

  const rail = useSelectionRail(compact)
  const query = useDeferredValue(q)
  const kpis = useMemo(() => leanKpis(lean), [lean])
  const entries = useMemo(() => leanFormEntries(lean, titles), [lean, titles])
  const formStats = useMemo(() => {
    const map = new Map<string, FormStats>()
    for (const claim of Object.values(lean?.claims || {})) {
      if (!claim.form || str(claim.status) === 'retired') continue
      let rec = map.get(claim.form)
      if (!rec) { rec = { total: 0, proved: 0, frozen: 0 }; map.set(claim.form, rec) }
      rec.total += 1
      if (str(claim.status) === 'proved') rec.proved += 1
      else if (str(claim.status) === 'frozen') rec.frozen += 1
    }
    return map
  }, [lean])
  const filtered = useMemo(() => filterLeanEntries(entries, filter, lean), [entries, filter, lean])
  const hits = useMemo(() => {
    const matches = searchLeanEntries(filtered, query)
    return sort === 'oldest' ? [...matches].sort((a, b) => a.issue - b.issue) : matches
  }, [filtered, query, sort])
  const activeIndex = filters.findIndex(f => f.key === filter)
  const active = filters[activeIndex]
  const ActiveIcon = active?.Icon ?? SlidersHorizontal
  const byClaim = filter !== 'all' && filter !== 'forms'
  const pages = Math.max(1, Math.ceil(hits.length / PAGE_SIZE))
  const current = Math.min(page, pages)
  const pageRows = hits.slice((current - 1) * PAGE_SIZE, current * PAGE_SIZE)

  const textState = useMemo(() => ({ pending: textPending, retry: textRetry }), [textPending, textRetry])
  if (loading && !lean) return <Skeleton rows={5} height={88} />
  return (
    <OwnerCtx.Provider value={owners ?? null}>
    <TextCtx.Provider value={textState}>
    <section id="lean" aria-label="Lean 命题列表" data-density={compact ? 'compact' : 'comfortable'}>
      <button className="phone-filter" type="button" aria-haspopup="dialog" aria-expanded={choosing}
        onClick={() => setChoosing(true)}>
        <ActiveIcon key={filter + '-icon'} size={18} aria-hidden="true" />
        <span>{active?.name ?? '全部记录'}</span>
        <b key={filter}>{active ? kpis[active.key] + ' ' + active.unit : entries.length + ' 份'}</b>
        <ChevronDown size={16} aria-hidden="true" />
      </button>
      <aside className="lean-views" aria-label="筛选记录"
        style={{ '--filter-index': activeIndex + 1, '--filter-count': filters.length + 1 } as CSSProperties}>
        <h2 className="sr-only">提交记录</h2>
        <button type="button" aria-pressed={!active} onClick={() => update({ filter: '' })}>
          <Files size={19} aria-hidden="true" />全部记录 <span>{entries.length} 份</span>
        </button>
        <div role="group" aria-label="Lean 命题读数">
          {filters.map(({ key, name, unit, Icon }) => (
            <div key={key} className="lean-filter">
              {key === 'frozen' && <h2 className="sr-only">按命题状态</h2>}
              <button type="button" aria-pressed={filter === key}
                onClick={() => update({ filter: filter === key ? '' : key })}>
                <Icon size={19} aria-hidden="true" />{name} <span>{kpis[key]} {unit}</span>
              </button>
            </div>
          ))}
        </div>
        <p className="sr-only">以上是全站统计。全部记录包含 AI 第二版和整篇跳过的提交。</p>
      </aside>

      <div className="lean-main">
        <div className="lean-tools">
          <SearchInput value={q} onChange={value => update({ paper: '', q: value }, true)}
            label="搜索 Lean 命题" placeholder="编号、标题、命题或提交者" />
          <select aria-label="按提交编号排序" value={sort}
            onChange={e => update({ sort: e.target.value === 'newest' ? '' : 'oldest' })}>
            <option value="newest">最新提交</option>
            <option value="oldest">最早提交</option>
          </select>
          <div className="density-switch" ref={rail} role="group" aria-label="列表密度">
            <button type="button" aria-label="标准视图" title="标准视图" aria-pressed={!compact} onClick={() => chooseDensity(false)}>
              <Rows3 size={17} />
            </button>
            <button type="button" aria-label="紧凑视图" title="紧凑视图" aria-pressed={compact} onClick={() => chooseDensity(true)}>
              <List size={18} />
            </button>
          </div>
        </div>

        <div ref={ledger} className="lean-ledger">
          <div className="lean-summary" ref={anchor} tabIndex={-1}>
            <span role="status">
              <strong key={filter}>{active?.name ?? '全部记录'}</strong>
              {hits.length} 份{byClaim && ' · ' + hits.reduce((sum, e) => sum + e.claims.length, 0) + ' 条命题'}
            </span>
            {hits.length > 0 && (active || q) && (
              <button type="button" onClick={() => update({ filter: '', paper: '', q: '' })}>清除筛选</button>
            )}
          </div>
          {pageRows.length > 0 && (
            <div className="ledger-labels" aria-hidden="true">
              <span>提交 / arXiv</span><span>论文与提交者</span><span>命题数</span>
            </div>
          )}
          {pageRows.map(entry => (
            <LeanFormRow key={entry.id} entry={entry} lean={lean} byClaim={byClaim} filter={filter}
              stats={formStats.get(entry.id)}
              hasEvidence={published.has(entry.paper) && entry.claims.some(c => isLeanDone(c, lean))} />
          ))}
          {!pageRows.length && (emptyPaper ? (
            <div className="no-match paper-pending">
              {emptyPaper}
              <button type="button" onClick={() => update({ filter: '', paper: '', q: '' })}>清除筛选</button>
            </div>
          ) : entries.length
            ? <NoMatch message="没有匹配的 Lean 命题，请更换关键词或清除筛选。" reset={() => update({ filter: '', paper: '', q: '' })} />
            : <p className="p-6 text-sm text-dim">还没有 Lean 命题。去<Link className="link-quiet" to="/join">加入页</Link>提交第一份形式化。</p>)}
        </div>
        <Pagination page={current} pages={pages} onChange={next => {
          update({ page: next === 1 ? '' : String(next) })
          anchor.current?.focus({ preventScroll: true })
          anchor.current?.scrollIntoView({ block: 'start' })
        }} total={hits.length} unit="份" />
      </div>
      <Drawer open={choosing} title="筛选论文" onClose={() => setChoosing(false)}>
        <div className="paper-options">
          {[all, ...filters].map(({ key, name, unit, Icon }) => (
            <button key={key} type="button" aria-pressed={filter === key}
              onClick={() => {
                if (filter !== key) update({ filter: key === 'all' ? '' : key })
                setChoosing(false)
              }}>
              <span><Icon size={17} aria-hidden="true" />{name}</span>
              <span>{key === 'all' ? entries.length : kpis[key]} {unit}</span>
              {filter === key && <Check size={18} aria-hidden="true" />}
            </button>
          ))}
        </div>
        <p className="paper-option-note">按提交记录统计份数，按 Lean 命题统计条数。</p>
      </Drawer>
    </section>
    </TextCtx.Provider>
    </OwnerCtx.Provider>
  )
}

type FormStats = { total: number; proved: number; frozen: number }

type LeanFormRowProps = {
  entry: LeanFormEntry
  lean?: LeanData | null
  byClaim: boolean
  filter: LeanFilter
  stats?: FormStats
  hasEvidence: boolean
}

function LeanFormRow({ entry, lean, byClaim, filter, stats, hasEvidence }: LeanFormRowProps) {
  // null means never opened. Keep the typeset body through the collapse
  // animation, but don't build every formula and action during navigation.
  const [expanded, setExpanded] = useVisitState<boolean | null>('form:' + entry.id, null)
  // 提交编号是这份形式化在 GitHub 上的提交与讨论；论文号、标题都在 arXiv 原文打开。
  // 三处都 stopPropagation：它们是 <summary> 里的链接，不能被当成「展开/收起」。
  const issueLabel = 'GitHub issue #' + entry.issue + '：这份形式化的提交与讨论'
  const paperLabel = '在 arXiv 打开 ' + entry.paper
  const allProved = !!stats && stats.total > 0 && stats.proved === stats.total
  const inlineSeal = allProved && filter !== 'frozen'
    ? <SealBadge variant="mineral" label="Lean 证毕" inline />
    : filter === 'proved'
      ? <SealBadge variant="mineral" label="Lean 已证" inline />
      : filter === 'frozen'
        ? <SealBadge variant="open" label="待证明" inline />
        : null
  return (
    <details className="group border-b border-line" open={expanded ?? false} onToggle={e => setExpanded(e.currentTarget.open)}>
      <summary>
        <PaperLink id={entry.paper} title={entry.title} titleAttr={entry.title} />
        <span className="lean-meta">
          {entry.issue ? (
            <a
              className="num text-xs text-dim hover:text-ink hover:underline"
              href={issueUrl(entry.issue)}
              target="_blank"
              rel="noreferrer"
              onClick={(e) => e.stopPropagation()}
              title={issueLabel}
              aria-label={issueLabel}
            >
              {entry.id}
            </a>
          ) : (
            <span className="num text-xs text-dim">{entry.id}</span>
          )}
          <a
            className="num text-xs text-dim hover:text-ink hover:underline"
            href={arxivUrl(entry.paper)}
            target="_blank"
            rel="noreferrer"
            onClick={(e) => e.stopPropagation()}
            title={paperLabel}
            aria-label={paperLabel}
          >
            {entry.paper}
          </a>
        </span>
        <span className="lean-author">
          <span className="num">{entry.version}</span>
          {entry.user && <span>@{entry.user}</span>}
          {inlineSeal}
        </span>
        <span className="claim-count">{entry.allSkipped ? '整篇跳过' : entry.claims.length + ' 条命题'}</span>
        <ChevronDown className="lean-chevron" size={16} />
      </summary>

      {expanded === null ? (
        // Keep plain text available to the browser's find-in-page command.
        <span>
          {entry.claims.map(c => [c.id, c.label, c.plain].join(' ')).join(' ')}
          {!byClaim && entry.form.skipped?.map(s => [s.label, s.why].join(' ')).join(' ')}
        </span>
      ) : (
        <ClaimBody entry={entry} lean={lean} byClaim={byClaim} filter={filter} stats={stats} hasEvidence={hasEvidence} />
      )}
    </details>
  )
}

function ClaimBody({ entry, lean, byClaim, filter, stats, hasEvidence }: LeanFormRowProps) {
  const skipped = byClaim ? [] : entry.form.skipped || []
  const notices = leanFormNotices(entry.form, entry.allSkipped)
  const text = useContext(TextCtx)
  const visibleProved = entry.claims.filter(c => str(c.status) === 'proved').length
  const visibleFrozen = entry.claims.filter(c => str(c.status) === 'frozen').length
  const provedCount = stats ? stats.proved : visibleProved
  const frozenCount = stats ? stats.frozen : visibleFrozen
  const totalCount = stats ? stats.total : entry.claims.length
  const showProofStrip = visibleProved > 0 && provedCount > 0 && totalCount > 0
  const showOpenStrip = !showProofStrip && visibleFrozen > 0 && (filter === 'frozen' || !hasEvidence)
  const fullProved = provedCount === totalCount
  const dispFrozen = frozenCount > 0 ? frozenCount : visibleFrozen
  const dispTotal = totalCount > 0 ? totalCount : entry.claims.length
  return (
    <div className="claim-body border-t border-line px-1 py-3">
      {text.pending && <p className="lean-text-pending mb-2 text-xs text-dim" role="status">白话说明和跳过的结论还在加载…</p>}
      {!text.pending && text.retry && (
        <p className="lean-text-failed mb-2 text-xs text-dim" role="status">
          白话说明和跳过的结论没取到。{' '}
          <button type="button" className="link-quiet" onClick={text.retry}>重试</button>
        </p>
      )}
      {hasEvidence && (
        <Link className="claim-evidence" to={'/findings?paper=' + encodeURIComponent(entry.paper)}>
          <SealBadge variant="vermilion" label="证伪" press />
          查看公示证据 <ArrowRight size={15} aria-hidden="true" />
        </Link>
      )}
      {showProofStrip && (
        <div className="pad-proof-strip">
          <SealBadge variant="mineral" label={fullProved ? 'Lean 证毕' : 'Lean 已证'} press />
          <span className="pad-proof-strip-note">
            {fullProved ? (
              <>本份形式化共 <strong>{provedCount}</strong> 条命题已由 Lean 内核证明成立</>
            ) : (
              <>已由 Lean 内核证明 <strong>{provedCount} / {totalCount}</strong> 条命题成立</>
            )}
          </span>
        </div>
      )}
      {showOpenStrip && (
        <div className="pad-open-strip">
          <SealBadge variant="open" label="待证明" />
          <span className="pad-open-strip-note">
            {dispFrozen === dispTotal ? (
              <>本份形式化共 <strong>{dispFrozen}</strong> 条命题已冻结，等待证明或证伪</>
            ) : (
              <>尚有 <strong>{dispFrozen} / {dispTotal}</strong> 条命题已冻结，等待证明或证伪</>
            )}
          </span>
        </div>
      )}
      {entry.allSkipped ? (
        <SkippedList skipped={skipped} />
      ) : (
        <>
          {entry.claims.length ? (
            <ul className="space-y-3">
              {entry.claims.map((claim) => (
                <ClaimRow key={claim.id} claim={claim} lean={lean} />
              ))}
            </ul>
          ) : (
            <p className="text-sm text-dim">这份形式化没有可展示的命题。</p>
          )}
          {skipped.length > 0 && (
            <div className="mt-4">
              <h4 className="mb-1.5 text-xs text-dim">跳过的结论 · {skipped.length} 条</h4>
              <SkippedList skipped={skipped} />
            </div>
          )}
        </>
      )}

      <div className="mt-3 flex flex-wrap items-center gap-x-4 gap-y-2 border-t border-line pt-3 text-sm">
        {!entry.allSkipped && (
          <a className="link-quiet" href={leanFileUrl(entry.id)} target="_blank" rel="noreferrer">Lean 文件 ↗</a>
        )}
        {notices.map((notice) => (
          <a
            key={notice.key}
            className="link-quiet"
            href={newIssueUrl(notice.title, notice.body)}
            target="_blank"
            rel="noreferrer"
            title={notice.title}
          >
            {notice.label}
          </a>
        ))}
        <a className="link-quiet" href={arxivUrl(entry.paper)} target="_blank" rel="noreferrer">论文 ↗</a>
      </div>
    </div>
  )
}

function ClaimRow({ claim, lean }: { claim: LeanClaim; lean?: LeanData | null }) {
  const owner = claimOwner(useContext(OwnerCtx), claim.id)
  return (
    <li className="border-b border-line pb-3 last:border-0 last:pb-0">
      <div className="flex flex-wrap items-baseline gap-x-2 gap-y-1">
        <span className="num shrink-0 text-xs text-ink">{claim.id}</span>
        <span className="min-w-0 flex-1 text-sm leading-6 text-ink">
          <MathText text={str(claim.label)} />
        </span>
        <Tag tag={leanStatusTag(claim, lean)} className="shrink-0" />
      </div>
      {owner && <OwnerLine owner={owner} />}
      {claim.plain && (
        <p className="claim-plain mt-1 text-sm leading-6 text-dim">
          <MathText text={str(claim.plain)} />
        </p>
      )}
      <div className="mt-1 flex flex-wrap items-center gap-x-3 gap-y-1">
        {leanClaimNotices(claim).map((notice) => (
          <a
            key={notice.key}
            className="link-quiet num text-xs"
            href={newIssueUrl(notice.title, notice.body)}
            target="_blank"
            rel="noreferrer"
            title={notice.title}
          >
            {notice.label}
          </a>
        ))}
      </div>
    </li>
  )
}

function OwnerLine({ owner }: { owner: ClaimOwner }) {
  return (
    <p className="mt-1 text-xs leading-5 text-dim" data-claim-owner={owner.code}>
      谁负责：{owner.who
        ? owner.ai ? <span className="text-ink">审计台 AI</span>
          : <Link className="link-quiet text-ink" to={userPath(owner.who)}>@{owner.who}</Link>
        : <span className="text-ink">还没人接</span>}
      <span> · {owner.say}</span>
    </p>
  )
}

function SkippedList({ skipped }: { skipped: LeanFormSkipped[] }) {
  return (
    <ul className="space-y-1.5 text-sm leading-7">
      {skipped.map((item, i) => (
        <li key={i}>
          <span className="font-medium text-ink"><MathText text={str(item.label)} /></span>
          <span className="text-dim">：{str(item.why)}</span>
        </li>
      ))}
    </ul>
  )
}
