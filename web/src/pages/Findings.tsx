import { useReturning, useVisitState } from '../lib/useVisit'
import PreviewList from '../components/PreviewList'
import { useEffect, useMemo } from 'react'
import { Link, useLocation, useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { isMinorSev, paperQuery, str } from '../lib/format'
import ReviewRing, { StageReturn } from '../components/ReviewRing'
import PageHero from '../components/PageHero'
import Tag from '../components/Tag'
import SealBadge from '../components/SealBadge'
import SearchInput from '../components/SearchInput'
import Pagination from '../components/Pagination'
import EvidenceStrip from '../components/EvidenceStrip'
import Skeleton from '../components/Skeleton'
import ErrorBar from '../components/ErrorBar'
import MathText from '../components/MathText'
import PaperLink from '../components/PaperLink'
import PubMark, { type PubInfo } from '../components/PubMark'
import { AUDIT_STANDARD, SITE, arxivUrl, disputeUrl, issueUrl } from '../lib/site'
import '../styles/record-chapters.css'

const scriptBase = import.meta.env.MODE === 'snapshot' ? SITE + '/' : import.meta.env.BASE_URL

const LEAN_TAGS: Record<string, { label: string; tone: 'vermilion' | 'amber' | 'mineral' | 'neutral' }> = {
  queued: { label: '排队等 Lean 核实', tone: 'amber' },
  in_progress: { label: 'Lean 核实中', tone: 'amber' },
  lean_confirmed: { label: 'Lean 确认', tone: 'vermilion' },
  claim_holds: { label: '原结论成立，线索不成立', tone: 'neutral' },
  formalisations_disagree: { label: '两份形式化不一致', tone: 'amber' },
  formalisation_gap: { label: '反例落在论文没打算覆盖的情形', tone: 'neutral' },
  unformalisable: { label: '暂时无法形式化', tone: 'neutral' },
  not_formalised: { label: '未能形式化', tone: 'neutral' },
}

export default function Findings() {
  const { data, loading, error, stale, retry } = useData(
    ['findings', 'lean_queue', 'claims', 'tasks', 'papers', 'overview', 'directions'],
    ['findings', 'lean_queue'],
  )
  const [params, setParams] = useSearchParams()
  const scope = params.get('topic') || ''
  const stage = params.get('stage')
  const [misprintOpen, setMisprintOpen] = useVisitState<boolean | null>('misprints', null)
  const direction = data.directions?.find(d => d.id === scope)
  const outside = scope === 'outside' && !!data.tasks
  const location = useLocation()
  const returning = useReturning()
  useEffect(() => {
    if (returning || !stage || loading) return
    if (stage === 'misprints') setMisprintOpen(true)
    const id = stage === 'misprints' ? 'misprint-title'
      : stage === 'early' || stage === 'published' || stage === 'publishing' ? 'lean-confirmed-title' : 'reviewing'
    const frame = requestAnimationFrame(() => {
      const section = stage === 'early'
        ? document.querySelector<HTMLElement>('[data-early] > summary') ?? document.getElementById(id)
        : document.getElementById(id)
      section?.focus({ preventScroll: true })
      section?.scrollIntoView({ block: 'start', behavior: 'instant' })
    })
    return () => cancelAnimationFrame(frame)
  }, [stage, loading, location.key, returning])
  const paperParam = params.get('paper') || ''
  const [q, setQ] = useVisitState('historyQ', '')
  const [page, setPage] = useVisitState('historyPage', 1)
  const [historyOpen, setHistoryOpen] = useVisitState('history', false)
  const [openMap, setOpenMap] = useVisitState<Record<string, boolean>>('evidence', {})

  useEffect(() => {
    if (returning || !paperParam) return
    setOpenMap((m) => ({ ...m, [paperParam]: true }))
    if (document.getElementById('misprints')?.contains(document.getElementById('paper-' + paperParam))) setMisprintOpen(true)
    const t = setTimeout(() => {
      document.getElementById('paper-' + paperParam)?.scrollIntoView({ block: 'start' })
    }, 60)
    return () => clearTimeout(t)
  }, [paperParam, loading, returning])

  const view = useMemo(() => {
    const titles: Record<string, string> = {}
    const pubs: Record<string, PubInfo> = {}
    ;[...(data.tasks || []), ...(data.papers || [])].forEach((p) => {
      titles[p.id] = str(p.title)
      if (p.preprint != null) pubs[p.id] = p
    })
    const findings = data.findings || []
    const queue = data.lean_queue || []
    const known = new Set(findings.map((f) => f.paper))
    // A queue confirmation can precede the public review decision.
    const awaitingReview = new Set(data.overview?.found?.filter(f => f.stage === 'pending').map(f => f.paper))

    const confirmed = [
      ...findings.map((f) => ({
        kind: 'finding' as const,
        paper: f.paper,
        title: str(f.paper_title || titles[f.paper] || f.title),
        text: str(f.text),
        checks: f.checks,
        script: f.script,
        source: f.source,
        misprint: f.source === 'desk' && isMinorSev(f.sev),
        sev: str(f.sev),
        ref: f.ref,
        issue: f.issue,
        label: '',
        users: [] as string[],
      })),
      ...queue
        .filter((x) => x.lean?.status === 'lean_confirmed' && !known.has(x.paper) && !awaitingReview.has(x.paper))
        .map((x) => ({
          kind: 'lean' as const,
          paper: x.paper,
          title: titles[x.paper] || '',
          text: str(x.lean?.detail),
          checks: x.lean?.checks,
          script: undefined,
          source: 'desk',
          misprint: false,
          sev: '',
          ref: undefined,
          issue: undefined,
          label: str(x.label),
          users: x.users || [],
        })),
    ]

    const leads = queue.filter((x) => ['queued', 'in_progress'].includes(str(x.lean?.status)))
    const byPaper = new Map<string, { paper: string; items: typeof leads; users: Set<string> }>()
    leads.forEach((x) => {
      let g = byPaper.get(x.paper)
      if (!g) { g = { paper: x.paper, items: [], users: new Set() }; byPaper.set(x.paper, g) }
      g.items.push(x)
      ;(x.users || []).forEach((u) => g.users.add(u))
    })
    const groups = [...byPaper.values()].sort((a, b) => b.items.length - a.items.length || a.paper.localeCompare(b.paper))
    // 早期结果（AI4math 内部流水线，没走本台两版等价）同样公示，保留来源标签
    const early = confirmed.filter((f) => f.kind === 'finding' && f.source !== 'desk')
    const ours = confirmed.filter((f) => !f.misprint && !early.includes(f))
    // 已公示笔误或轻微问题的论文可能另有实质性问题待复核，优先展示复核进度。
    const found = new Set(data.overview?.found?.map(f => f.paper))
    const misprints = confirmed.filter(f => f.misprint && !found.has(f.paper))
    // 只有 pending 仍在复核，旧记录的 publishing 已公示。
    const shown = new Set([...ours, ...early, ...misprints].map(f => f.paper))
    const reviewing = (data.overview?.found || []).filter((f) => f.stage === 'pending' && !shown.has(f.paper))
    const topics = new Map((data.tasks || []).map(t => [t.id, t.topic]))
    const inScope = ({ paper }: { paper: string }) =>
      outside ? !topics.has(paper) : !direction || topics.get(paper) === direction.id
    return {
      titles, ours: ours.filter(inScope), early: early.filter(inScope), reviewing: reviewing.filter(inScope),
      misprints: misprints.filter(inScope),
      groups, pubs,
    }
  }, [data, direction, outside])

  const { titles, ours, early, reviewing, misprints, groups, pubs } = view

  const stages = [
    { id: 'lean-confirmed-title', name: '已公示', count: ours.length + early.length },
    { id: 'reviewing', name: '复核中', count: reviewing.length },
  ]

  const filteredGroups = useMemo(() => {
    const query = paperQuery(q)
    if (!query) return groups
    return groups.filter((g) => [g.paper, titles[g.paper] || '', ...g.items.map((x) => str(x.label))].join(' ').toLowerCase().includes(query))
  }, [groups, q, titles])

  const leads = filteredGroups.flatMap(g => g.items)
  const queued = leads.filter(x => x.lean?.status === 'queued').length
  const running = leads.length - queued
  const pageSize = 20
  const pages = Math.max(1, Math.ceil(filteredGroups.length / pageSize))
  const current = Math.min(page, pages)
  const pageRows = filteredGroups.slice((current - 1) * pageSize, current * pageSize)

  const renderList = (items: typeof ours) => (
              <div className="evidence-rows">
                {items.map((f) => (
                  <details
                    key={f.paper + f.kind}
                    id={'paper-' + f.paper}
                    data-early={f.source !== 'desk' || undefined}
                    open={openMap[f.paper] ?? false}
                    onToggle={(e) => setOpenMap((m) => ({ ...m, [f.paper]: (e.target as HTMLDetailsElement).open }))}
                    className="evidence-item group"
                  >
                    <summary>
                      <span className="num text-xs text-dim">{f.paper}</span>
                      <span className="evidence-title">
                        <PaperLink id={f.paper} title={f.title} marker />
                        <PubMark info={pubs[f.paper]} />
                      </span>
                      <Tag tag={f.misprint ? { label: f.sev, tone: 'neutral' } :
                        f.kind === 'finding' && f.source !== 'desk' ? { label: '早期结果', tone: 'neutral' } : { label: 'Lean 确认', tone: 'vermilion' }} />
                    </summary>
                    {/* Keep the text searchable. Typeset each proof only on first open. */}
                    {openMap[f.paper] === undefined ? <span>{f.label} {f.text}</span> : (
                      <div className="evidence-body">
                        {f.source === 'desk' && !f.misprint && (
                          <SealBadge variant="vermilion" label="L2 证伪" corner press />
                        )}
                        {f.kind === 'lean' && f.label && (
                          <p className="mb-2 text-sm leading-7 text-dim">线索结论：<MathText text={f.label} /></p>
                        )}
                        <p className="text-[15px] leading-7"><MathText text={f.text} /></p>
                        <EvidenceStrip checks={f.checks} />
                        <div className="mt-4 flex flex-wrap items-center gap-x-4 gap-y-2 text-sm">
                          {f.kind === 'finding' ? (
                            f.source === 'desk'
                              ? <span className="text-dim">本仓库 Lean 流程 · <span className="num">{f.ref}</span> 冻结后被证伪</span>
                              : <span className="text-dim">早期结果：维护者用内部流水线做的 Lean 证伪，证明文件不在本仓库</span>
                          ) : (
                            <span className="text-dim">线索来自 {(f.users || []).map((u) => '@' + u).join('、')}（交叉一致）</span>
                          )}
                          {f.script && <a className="link-quiet" href={`${scriptBase}scripts/${encodeURIComponent(f.script)}`} target="_blank" rel="noreferrer">验算脚本</a>}
                          {f.issue && <a className="link-quiet" href={issueUrl(f.issue)} target="_blank" rel="noreferrer">证伪 #{f.issue}</a>}
                          <a className="link-quiet" href={arxivUrl(f.paper)} target="_blank" rel="noreferrer">论文原文</a>
                          <Link className="link-quiet" state={{ fromList: '问题与证据' }} to={`/results?paper=${encodeURIComponent(f.paper)}`}>查看命题</Link>
                        </div>
                      </div>
                    )}
                  </details>
                ))}
              </div>
  )

  return (
    <div className="findings-page">
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} savedAt={stale} /></div>}
      <PageHero
        title="问题与证据"
        visual={<ReviewRing stages={stages} />}
        actions={
          <div className="evidence-scope">
            <label htmlFor="evidence-topic">研究方向</label>
            <select id="evidence-topic" value={direction?.id ?? (outside ? 'outside' : '')}
              onChange={event => {
                const topic = event.target.value
                setParams(topic ? { topic } : {}, { replace: true })
              }}>
              <option value="">全部记录</option>
              {data.directions?.map(d => <option key={d.id} value={d.id}>{d.name || d.id}</option>)}
              <option value="outside">审计池外</option>
            </select>
            {(direction || outside) && <button type="button" onClick={() => setParams({}, { replace: true })}>查看全部</button>}
          </div>
        }
        lede={
          <>
            Lean 检查反例，审计台独立重写命题并验证等价。通过自动复核后，结果在这里公示。
            <span className="evidence-note">
              <span>本台公示的结果为 <a className="link-quiet" href={AUDIT_STANDARD} target="_blank" rel="noreferrer">审计标准 L2 级</a>，仍待人工核实，尚未联系作者。</span>
              <a className="link-quiet" href={disputeUrl()} target="_blank" rel="noreferrer">提出异议</a>
            </span>
          </>
        }
      />

      <div className="wrap">
        {/* 两个子区块用与 Section 相同的头部语法：标题 + 右对齐 meta，底边一条细线 */}
        <section className="pt-10 md:pt-16" aria-labelledby="lean-confirmed-title">
          <div className="published-heading">
            <h2 id="lean-confirmed-title" tabIndex={-1} className="display text-2xl md:text-3xl">已公示的问题</h2>
            <div className="published-total flex flex-wrap items-center gap-3 text-sm text-dim">
              <span><span className="num">{ours.length + early.length}</span> 篇{early.length > 0 && <>（含早期结果 {early.length} 篇）</>}</span>
              <StageReturn stage={stages[0]} />
            </div>
          </div>

          <div className="published-list">
            {loading && !data.findings ? <Skeleton rows={4} height={56} /> : ours.length + early.length ? (
              renderList([...ours, ...early])
            ) : (
              <p className="text-sm text-dim py-5">{direction || outside ? '当前范围没有已公示的问题。' : '还没有经 Lean 确认的问题。'}</p>
            )}
          </div>
          {reviewing.length > 0 && (
            <div id="reviewing" className="evidence-list" tabIndex={-1}>
              <StageReturn stage={stages[1]} />
              <h3 className="text-base font-semibold">复核中 <span className="num ml-1 text-sm font-normal text-dim">{reviewing.length} 篇</span></h3>
              <div className="review-filters">
                <p>已找到反例并验证两版等价。点标题查看复核进度。</p>
              </div>
              <PreviewList key={scope} label="复核论文" unit="篇" className="review-papers divide-y divide-line border-y border-line">
                {reviewing.map((f) => (
                  <li key={f.paper} className="flex flex-wrap items-center gap-x-4 gap-y-1 py-3">
                    <span className="num text-xs text-dim">{f.paper}</span>
                    <Link className="link-quiet min-w-0 flex-1 text-sm" state={{ fromList: '问题与证据' }} to={`/results?paper=${encodeURIComponent(f.paper)}`}>
                      <MathText text={titles[f.paper] || f.paper} inline />
                    </Link>
                    <Tag tag={{ label: '等 AI 复核', tone: 'neutral' }} />
                  </li>
                ))}
              </PreviewList>
            </div>
          )}
        </section>

        {misprints.length > 0 && (
          <details id="misprints" aria-label="只有笔误或轻微问题" className="evidence-list"
            open={misprintOpen ?? (stage === 'misprints' || misprints.some(f => f.paper === paperParam))}
            onToggle={e => setMisprintOpen(e.currentTarget.open)}>
            <summary id="misprint-title" className="text-base font-semibold cursor-pointer py-3">
              只有笔误或轻微问题 <span className="ml-1 text-sm font-normal text-dim"><span className="num">{misprints.length}</span> 篇</span>
            </summary>
            <p className="my-4 max-w-3xl text-sm leading-7 text-dim">复核发现的是笔误（符号、下标或常数写错，原意仍成立），或轻微问题（结论确实不成立，但不影响论文的主定理和主要贡献）。这些论文不计入问题总数。</p>
            {renderList(misprints)}
          </details>
        )}

        {(direction || outside) && <p className="mt-10 border-t border-line pt-5 text-sm text-dim">以下历史线索涵盖全部方向，独立统计。</p>}
        <details id="history" className="group pt-10 md:pt-16" open={historyOpen} onToggle={e => setHistoryOpen(e.currentTarget.open)}>
          <summary className="flex cursor-pointer list-none flex-wrap items-end justify-between gap-x-8 gap-y-2 border-b border-line pb-4 transition-colors hover:bg-surface-2">
            <h2 className="display text-2xl md:text-3xl">历史线索 · 待 Lean 形式化</h2>
            <span className="flex flex-wrap items-center gap-3 text-sm text-dim">
              <span>
                <span className="num">{filteredGroups.length}</span> 篇 · <span className="num">{leads.length}</span> 条 · 排队 <span className="num">{queued}</span> · 核实中 <span className="num">{running}</span>
              </span>
              <span className="group-open:hidden">展开</span>
              <span className="hidden group-open:inline">收起</span>
            </span>
          </summary>

          <div className="mt-6">
            <p className="max-w-3xl text-sm leading-7 text-dim">
              2026-12-10 之前用 Python 脚本查出的可疑结论，只是线索，不代表论文有错；要用 Lean 重新走一遍流程才算数。
            </p>
            <p className="mt-1.5 max-w-3xl text-sm leading-7 text-dim">
              L0 线索 · L1 交叉一致 · L2 Lean 确认 · L3 人工核实 · L4 作者回应；本站「确认」只用于 L2 及以上。
              <a className="link-quiet ml-1" href={AUDIT_STANDARD} target="_blank" rel="noreferrer">审计标准 ↗</a>
            </p>

            <SearchInput value={q} onChange={(v) => { setQ(v); setPage(1) }} label="搜索历史线索" placeholder="搜索论文编号、标题或结论" className="mt-5 max-w-md" />

            {loading && !data.lean_queue ? <div className="mt-5"><Skeleton rows={5} /></div> : pageRows.length ? (
              <div className="mt-4 space-y-2">
                {pageRows.map((g) => {
                  const queuedCount = g.items.filter((x) => x.lean?.status === 'queued').length
                  const runningCount = g.items.filter((x) => x.lean?.status === 'in_progress').length
                  const badge = runningCount ? (queuedCount ? `${queuedCount} 排队 · ${runningCount} 核实中` : `${runningCount} 条核实中`) : `${queuedCount} 条排队`
                  return (
                    <details key={g.paper} className="border border-line bg-surface">
                      <summary>
                        <span className="num text-xs text-dim">{g.paper}</span>
                        <span className="evidence-title">
                          <PaperLink id={g.paper} title={titles[g.paper] || ''} marker />
                          {g.items.length > 1 && <span className="ml-2 font-sans text-xs font-normal text-dim">· {g.items.length} 条</span>}
                        </span>
                        <Tag tag={{ label: badge, tone: 'amber' }} />
                      </summary>
                      <div className="border-t border-line px-4 py-3">
                        <p className="text-xs text-dim">{[...g.users].map((u) => '@' + u).join('、')} 在 Python 时期各自独立判 fail；这只是历史线索，不代表论文有错。</p>
                        <ul className="mt-2 space-y-1.5 text-sm">
                          {g.items.map((x) => {
                            const st = LEAN_TAGS[str(x.lean?.status)] || { label: str(x.lean?.status), tone: 'neutral' as const }
                            return (
                              <li key={x.id} className="flex flex-wrap items-center gap-2">
                                <MathText text={x.label} className="text-ink" />
                                <Tag tag={st} />
                                <span className="text-xs text-dim">参与者标注：{str(x.severity) || '未标注'}</span>
                                {x.issues?.length ? <span className="text-xs text-dim">· {(x.issues || []).map((n) => <a key={n} className="link-quiet" href={issueUrl(n)} target="_blank" rel="noreferrer">#{n}</a>)}</span> : null}
                              </li>
                            )
                          })}
                        </ul>
                        <div className="mt-3 flex flex-wrap gap-4 text-sm">
                          <a className="link-quiet" href={arxivUrl(g.paper)} target="_blank" rel="noreferrer">论文原文</a>
                          <Link className="link-quiet" state={{ fromList: '问题与证据' }} to={`/results?paper=${encodeURIComponent(g.paper)}`}>详情 →</Link>
                          <Link className="link-quiet" to="/join">用 Lean 形式化 →</Link>
                        </div>
                      </div>
                    </details>
                  )
                })}
              </div>
            ) : (
              <p className="mt-5 text-sm text-dim">没有匹配的历史线索。</p>
            )}
            <Pagination page={current} pages={pages} onChange={setPage} total={filteredGroups.length} unit="篇" />
          </div>
        </details>
      </div>
    </div>
  )
}
