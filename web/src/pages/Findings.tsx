import { useEffect, useMemo, useState } from 'react'
import { Link, useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { str, term } from '../lib/format'
import PageHero from '../components/PageHero'
import Tag from '../components/Tag'
import SearchInput from '../components/SearchInput'
import Pagination from '../components/Pagination'
import EvidenceStrip from '../components/EvidenceStrip'
import Skeleton from '../components/Skeleton'
import ErrorBar from '../components/ErrorBar'
import MathText from '../components/MathText'
import PaperLink from '../components/PaperLink'
import { AUDIT_STANDARD, arxivUrl, disputeUrl, issueUrl } from '../lib/site'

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
  const { data, loading, error, retry } = useData(
    ['findings', 'lean_queue', 'claims', 'tasks', 'papers', 'overview'],
    ['findings', 'lean_queue'],
  )
  const [params] = useSearchParams()
  const paperParam = params.get('paper') || ''
  const [q, setQ] = useState('')
  const [page, setPage] = useState(1)
  const [openMap, setOpenMap] = useState<Record<string, boolean>>({})
  const [misprintToggle, setMisprintToggle] = useState<boolean | null>(null)

  useEffect(() => {
    if (!paperParam) return
    setOpenMap((m) => ({ ...m, [paperParam]: true }))
    const t = setTimeout(() => {
      document.getElementById('paper-' + paperParam)?.scrollIntoView({ block: 'start' })
    }, 60)
    return () => clearTimeout(t)
  }, [paperParam])

  const view = useMemo(() => {
    const titles: Record<string, string> = {}
    ;[...(data.tasks || []), ...(data.papers || [])].forEach((p) => { titles[p.id] = str(p.title) })
    const findings = data.findings || []
    const queue = data.lean_queue || []
    const known = new Set(findings.map((f) => f.paper))

    const confirmed = [
      ...findings.map((f) => ({
        kind: 'finding' as const,
        paper: f.paper,
        title: str(f.paper_title || titles[f.paper] || f.title),
        text: str(f.text),
        checks: f.checks,
        script: f.script,
        source: f.source,
        sev: str(f.sev),
        ref: f.ref,
        issue: f.issue,
        label: '',
        users: [] as string[],
      })),
      ...queue
        .filter((x) => x.lean?.status === 'lean_confirmed' && !known.has(x.paper))
        .map((x) => ({
          kind: 'lean' as const,
          paper: x.paper,
          title: titles[x.paper] || '',
          text: str(x.lean?.detail),
          checks: x.lean?.checks,
          script: undefined,
          source: 'desk',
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
    const queued = leads.filter((x) => x.lean?.status === 'queued').length
    const running = leads.filter((x) => x.lean?.status === 'in_progress').length
    // 早期结果（AI4math 内部流水线，没走本台两版等价）也算已公示，排在本台流程确认的后面，行尾标「早期结果」
    // 本台流程里只有笔误的论文（findings.json 每篇取最重的一条，sev 是笔误就说明没有实质性错误）不算「找到问题」，
    // 和首页「另有 N 篇只有笔误」同一口径，单列在下面「只有笔误」
    const isEarly = (f: (typeof confirmed)[number]) => f.kind === 'finding' && f.source !== 'desk'
    // 笔误已公示、但另有实质性问题在等 AI 复核的论文（在 overview.json 的 found 里）不算「只有笔误」，和首页 misprints 同一口径；
    // 它们放到下面「复核中」
    const found = new Set((data.overview?.found || []).map((f) => f.paper))
    const isMisprint = (f: (typeof confirmed)[number]) => f.kind === 'finding' && f.source === 'desk' && f.sev === '笔误'
    const problems = confirmed.filter((f) => !isMisprint(f))
    const published = [...problems.filter((f) => !isEarly(f)), ...problems.filter(isEarly)]
    const misprints = confirmed.filter((f) => isMisprint(f) && !found.has(f.paper))
    const earlyCount = confirmed.filter(isEarly).length
    // 找到了、还在等 AI 复核的（overview.json 的 found 里 pending 的；过了关卡就公示，没有公示期）
    const shown = new Set([...published, ...misprints].map((f) => f.paper))
    const reviewing = (data.overview?.found || []).filter((f) => f.stage === 'pending' && !shown.has(f.paper))
    return { titles, published, misprints, earlyCount, reviewing, leads, groups, queued, running }
  }, [data])

  const { titles, published, misprints, earlyCount, reviewing, leads, groups, queued, running } = view
  const misprintOpen = misprintToggle ?? misprints.some((f) => f.paper === paperParam)

  const filteredGroups = useMemo(() => {
    const query = term(q)
    if (!query) return groups
    return groups.filter((g) => [g.paper, titles[g.paper] || '', ...g.items.map((x) => str(x.label))].join(' ').toLowerCase().includes(query))
  }, [groups, q, titles])

  const pageSize = 20
  const pages = Math.max(1, Math.ceil(filteredGroups.length / pageSize))
  const current = Math.min(page, pages)
  const pageRows = filteredGroups.slice((current - 1) * pageSize, current * pageSize)

  const renderList = (items: typeof published) => (
              <div className="space-y-2">
                {items.map((f) => (
                  <details
                    key={f.paper + f.kind}
                    id={'paper-' + f.paper}
                    open={openMap[f.paper] ?? false}
                    onToggle={(e) => setOpenMap((m) => ({ ...m, [f.paper]: (e.target as HTMLDetailsElement).open }))}
                    className="group border border-line bg-surface"
                  >
                    <summary className="flex cursor-pointer list-none flex-wrap items-center gap-x-4 gap-y-1.5 px-4 py-3 transition-colors hover:bg-surface-2">
                      <span className="num text-xs text-dim">{f.paper}</span>
                      <span className="min-w-0 flex-1 font-serif text-base font-black max-sm:order-last max-sm:basis-full">
                        <PaperLink id={f.paper} title={f.title} marker />
                      </span>
                      <Tag tag={f.kind === 'finding' && f.source !== 'desk' ? { label: '早期结果', tone: 'neutral' } : { label: 'Lean 确认', tone: 'vermilion' }} className="max-sm:ml-auto" />
                    </summary>
                    <div className="border-t border-line px-4 py-4">
                      {f.kind === 'lean' && f.label && (
                        <p className="mb-2 text-sm leading-7 text-dim">线索结论：<MathText text={f.label} /></p>
                      )}
                      <p className="text-[15px] leading-7"><MathText text={f.text} /></p>
                      <div className="mt-3"><EvidenceStrip checks={f.checks} /></div>
                      <div className="mt-4 flex flex-wrap items-center gap-x-4 gap-y-2 text-sm">
                        {f.kind === 'finding' ? (
                          f.source === 'desk'
                            ? <span className="text-dim">本仓库 Lean 流程 · <span className="num">{f.ref}</span> 冻结后被证伪</span>
                            : <span className="text-dim">早期结果：维护者用内部流水线做的 Lean 证伪，证明文件不在本仓库</span>
                        ) : (
                          <span className="text-dim">线索来自 {(f.users || []).map((u) => '@' + u).join('、')}（交叉一致）</span>
                        )}
                        {f.script && <a className="link-quiet" href={`${import.meta.env.BASE_URL}scripts/${encodeURIComponent(f.script)}`} target="_blank" rel="noreferrer">验算脚本 ↗</a>}
                        {f.issue && <a className="link-quiet" href={issueUrl(f.issue)} target="_blank" rel="noreferrer">证伪 #{f.issue} ↗</a>}
                        <a className="link-quiet" href={arxivUrl(f.paper)} target="_blank" rel="noreferrer">论文 ↗</a>
                        <Link className="link-quiet" to={`/results?paper=${encodeURIComponent(f.paper)}`}>详情 →</Link>
                      </div>
                    </div>
                  </details>
                ))}
              </div>
  )

  return (
    <div>
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} /></div>}
      <PageHero
        title="问题与证据"
        lede={
          <>
            用 Lean 找到的论文错误。每个问题都有机器检查过的反例，审计台 AI 还独立照原文再写了一遍、证明两版说的是同一件事；
            再过自动复核（定性、核对 arXiv 最新版、重算反例），就放进下面「已公示」（
            <a className="link-quiet" href={AUDIT_STANDARD} target="_blank" rel="noreferrer">审计标准</a>
            {' '}L2 级）。标「早期结果」的是审计台上线前维护者用内部流水线做的 Lean 证伪，没走两版等价，排在后面。还没有人工逐条核实、也没联系作者，不是最终结论；有异议请
            <a className="link-quiet" href={disputeUrl()} target="_blank" rel="noreferrer">开 issue 提出</a>。
          </>
        }
      />

      <div className="wrap">
        {/* 两个子区块用与 Section 相同的头部语法：标题 + 右对齐 meta，底边一条细线 */}
        <section className="pt-10 md:pt-16" aria-labelledby="lean-confirmed-title">
          <div className="flex flex-wrap items-end justify-between gap-x-8 gap-y-2 border-b border-line pb-4">
            <h2 id="lean-confirmed-title" className="display text-2xl md:text-3xl">已公示的问题</h2>
            <div className="flex flex-wrap items-center gap-3 text-sm text-dim">
              <span>
                <span className="num">{published.length}</span> 篇
                {earlyCount > 0 && <>（含早期结果 <span className="num">{earlyCount}</span> 篇）</>}
              </span>
            </div>
          </div>

          <div className="mt-6">
            {loading && !data.findings ? <Skeleton rows={4} height={56} /> : published.length ? (
              renderList(published)
            ) : (
              <p className="text-sm text-dim">还没有经 Lean 确认的问题。</p>
            )}
          </div>
          {reviewing.length > 0 && (
            <div className="mt-10">
              <h3 className="text-base font-semibold">复核中 <span className="num ml-1 text-sm font-normal text-dim">{reviewing.length} 篇</span></h3>
              <p className="mt-1 mb-4 max-w-3xl text-sm leading-7 text-dim">
                已经找到反例、两版也对上了，正在等自动复核。点论文看每条命题。
              </p>
              <ul className="divide-y divide-line border-y border-line">
                {reviewing.map((f) => (
                  <li key={f.paper} className="flex flex-wrap items-center gap-x-4 gap-y-1 py-3">
                    <span className="num text-xs text-dim">{f.paper}</span>
                    <Link className="link-quiet min-w-0 flex-1 text-sm" to={`/results?paper=${encodeURIComponent(f.paper)}`}>
                      {titles[f.paper] || f.paper}
                    </Link>
                    <Tag tag={{ label: '等 AI 复核', tone: 'neutral' }} />
                  </li>
                ))}
              </ul>
            </div>
          )}
        </section>

        {misprints.length > 0 && (
        <details
          className="group pt-10 md:pt-16"
          aria-label="只有笔误"
          open={misprintOpen}
          onToggle={(e) => setMisprintToggle((e.target as HTMLDetailsElement).open)}
        >
          <summary className="flex cursor-pointer list-none flex-wrap items-end justify-between gap-x-8 gap-y-2 border-b border-line pb-4 transition-colors hover:bg-surface-2">
            <h2 id="misprint-title" className="display text-2xl md:text-3xl">只有笔误</h2>
            <span className="flex flex-wrap items-center gap-3 text-sm text-dim">
              <span><span className="num">{misprints.length}</span> 篇</span>
              <span className="group-open:hidden">展开 ↓</span>
              <span className="hidden group-open:inline">收起 ↑</span>
            </span>
          </summary>
          <div className="mt-6">
            <p className="mb-4 max-w-3xl text-sm leading-7 text-dim">
              同样经 Lean 证伪、两版等价、自动复核，但审计台 AI 判定只是笔误（作者本意成立，只是符号、下标、常数写错），不算进上面的「找到问题」。
            </p>
            {renderList(misprints)}
          </div>
        </details>
        )}

        {leads.length > 0 && (
        <details className="group pt-10 md:pt-16">
          <summary className="flex cursor-pointer list-none flex-wrap items-end justify-between gap-x-8 gap-y-2 border-b border-line pb-4 transition-colors hover:bg-surface-2">
            <h2 className="display text-2xl md:text-3xl">历史线索 · 待 Lean 形式化</h2>
            <span className="flex flex-wrap items-center gap-3 text-sm text-dim">
              <span>
                <span className="num">{filteredGroups.length}</span> 篇 · <span className="num">{leads.length}</span> 条 · 排队 <span className="num">{queued}</span> · 核实中 <span className="num">{running}</span>
              </span>
              <span className="group-open:hidden">展开 ↓</span>
              <span className="hidden group-open:inline">收起 ↑</span>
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
                      <summary className="flex cursor-pointer list-none flex-wrap items-center gap-x-4 gap-y-1.5 px-4 py-3 transition-colors hover:bg-surface-2">
                        <span className="num text-xs text-dim">{g.paper}</span>
                        <span className="min-w-0 flex-1 font-serif text-base font-black max-sm:order-last max-sm:basis-full">
                          <PaperLink id={g.paper} title={titles[g.paper] || ''} marker />
                          {g.items.length > 1 && <span className="ml-2 font-sans text-xs font-normal text-dim">· {g.items.length} 条</span>}
                        </span>
                        <Tag tag={{ label: badge, tone: 'amber' }} className="max-sm:ml-auto" />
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
                          <a className="link-quiet" href={arxivUrl(g.paper)} target="_blank" rel="noreferrer">论文 ↗</a>
                          <Link className="link-quiet" to={`/results?paper=${encodeURIComponent(g.paper)}`}>详情 →</Link>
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
        )}
      </div>
    </div>
  )
}
