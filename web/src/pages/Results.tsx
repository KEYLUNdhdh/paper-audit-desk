import { useEffect, useMemo, useState } from 'react'
import { ArrowLeft } from 'lucide-react'
import { Link, useLocation, useNavigate, useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { str } from '../lib/format'
import { withLeanText } from '../lib/lean'
import { LEAN_PROCESS } from '../lib/site'
import PageHero from '../components/PageHero'
import UpdateTime from '../components/UpdateTime'
import { live } from '../lib/live'
import { overviewSets } from '../lib/stats'
import ErrorBar from '../components/ErrorBar'
import PaperLink from '../components/PaperLink'
import { useReturning } from '../lib/useVisit'
import BountyBoard from '../components/BountyBoard'
import LeanPropositions from '../components/LeanPropositions'
import ArchiveList from '../components/ArchiveList'
import '../styles/record-chapters.css'

/**
 * 论文：每篇论文写成了哪些 Lean 命题、每条现在的状态（原「Lean 命题」页），
 * 下面折叠着停收前的旧流程档案（原「论文」页）。?paper=编号 在 Lean 列表里搜这篇；
 * 这篇没有 Lean 时给一个按钮打开旧档案里的报告（?archive=编号）。
 */
export default function Results() {
  const { data, loading, error, stale, retry } = useData(['lean', 'tasks', 'papers', 'findings', 'overview', 'claims', 'directions', 'owners'], ['lean', 'tasks', 'claims', 'overview'], ['lean'])
  // 白话说明和跳过理由拆在 lean_text.json（约 2MB）：等列表的 lean 到了再取，不和它抢带宽；
  // 到之前列表照常显示，展开时提示文字还在加载，没取到给重试。
  // 读的是完整 lean.json（lean_list 还没发布时的退回、离线快照）时文字本来就在，不取。
  const needText = useMemo(() => !!data.lean && !Object.values(data.lean.claims || {}).some(c => c.plain)
    && !Object.values(data.lean.forms || {}).some(f => f.skipped), [data.lean])
  const text = useData(needText ? ['lean_text'] : [], ['lean_text'])
  const [params, setParams] = useSearchParams()
  const navigate = useNavigate()
  const { state } = useLocation()
  const source = state?.fromList
  const paper = params.get('paper') || ''
  const archiveId = params.get('archive')
  const [archiveOpen, setArchiveOpen] = useState(false)

  const titles = useMemo(() => {
    const map: Record<string, string> = {}
    ;[...(data.tasks || []), ...(data.papers || [])].forEach((p) => { map[p.id] = str(p.title) })
    return map
  }, [data.tasks, data.papers])

  const hasLean = useMemo(
    () => !paper || Object.values(data.lean?.forms || {}).some((f) => f.paper === paper),
    [data.lean, paper],
  )
  const inArchive = !!paper && (data.papers || []).some((p) => p.id === paper)
  const lean = useMemo(() => withLeanText(data.lean, text.data.lean_text), [data.lean, text.data.lean_text])
  const tasks = useMemo(() => data.tasks ?? [], [data.tasks])
  const claims = useMemo(() => data.claims ?? {}, [data.claims])
  const dirs = useMemo(() => data.directions ?? [], [data.directions])
  const sets = useMemo(() => overviewSets(data.overview), [data.overview])
  const returning = useReturning()
  const section = params.get('section')
  const target = section === 'bounty' || section === 'lean' ? section
    : paper || params.has('filter') || params.has('q') ? 'lean' : ''
  // Only scroll on entry. Refreshes must preserve the current reading position.
  const ready = !!(data.tasks && data.claims && data.overview) || !loading
  useEffect(() => {
    if (!target || !ready || returning || state?.editingList) return
    const frame = requestAnimationFrame(() => document.getElementById(target === 'lean' ? 'lean-title' : target)?.scrollIntoView({ block: 'start' }))
    return () => cancelAnimationFrame(frame)
  }, [target, ready, returning, state])
  // Evidence links only appear once the report itself is available.
  const published = useMemo(() => new Set(
    data.findings?.filter(f => f.source === 'desk').map(f => f.paper),
  ), [data.findings])

  const openArchive = (id: string) =>
    setParams((p) => { const n = new URLSearchParams(p); n.set('archive', id); return n })

  return (
    <div className="results-page">
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} savedAt={stale} /></div>}

      <PageHero
        title={<>论文</>}
        lede="在赏金榜挑选论文，或查看已提交的 Lean 命题与证据。"
        actions={
          <>
            {paper && typeof source === 'string' && (
              <button className="back-to-list" type="button" onClick={() => navigate(-1)}>
                <ArrowLeft size={16} aria-hidden="true" />返回{source}
              </button>
            )}
            <Link className="outline-action" to="/results?section=bounty" state={{ menuAnchor: 'bounty' }}>领一篇论文</Link>
            <Link className="outline-action" to="/results?section=lean" state={{ menuAnchor: 'lean-title' }}>看已提交的命题</Link>
            <a className="link-quiet text-sm" href={LEAN_PROCESS} target="_blank" rel="noreferrer">审计流程</a>
            {live && <UpdateTime updated={data.overview?.updated} />}
          </>
        }
      />

      <div className="wrap">
        <BountyBoard
          tasks={tasks}
          claims={claims}
          audited={sets.audited}
          ownedUnreviewed={sets.ownedUnreviewed}
          directions={dirs}
          title="可领取 · 赏金榜"
          loading={!ready}
          hint={<span>按引用数排序，复制领题指令交给 AI</span>}
        />

        <h2 className="display mb-6 text-2xl md:text-3xl" id="lean-title">已提交的 Lean 命题</h2>
        <LeanPropositions
          lean={lean}
          textPending={needText && text.loading && !text.data.lean_text}
          textRetry={needText && !text.loading && !text.data.lean_text ? text.retry : undefined}
          owners={data.owners}
          published={published}
          titles={titles}
          loading={loading && !data.lean}
          emptyPaper={paper && !loading && data.lean && !hasLean && titles[paper] && (
            <div>
              <PaperLink id={paper} title={titles[paper]} marker />
              <p role="status">{paper} 还没有人写成 Lean。</p>
              {inArchive ? (
                <button type="button" onClick={() => openArchive(paper)}>看它在旧流程档案里的报告 →</button>
              ) : (
                sets.audited.has(paper) || sets.ownedUnreviewed.has(paper) || claims[paper]?.status === 'claimed'
                  ? <Link className="link-quiet" to="/join">查看参与说明 →</Link>
                  : <Link className="link-quiet" to="/results?section=bounty">去赏金榜领题 →</Link>
              )}
            </div>
          )}
        />

        <details
          id="archive"
          className="border-t border-line py-6"
          open={archiveOpen}
          onToggle={(e) => setArchiveOpen((e.currentTarget as HTMLDetailsElement).open)}
        >
          <summary className="cursor-pointer font-serif text-lg font-black">
            旧流程档案 <span className="ml-2 text-sm font-normal text-dim">2026-12-10 前的 Python 审计，已停收，不算进统计</span>
          </summary>
          <div className="mt-6">{archiveOpen && <ArchiveList />}</div>
        </details>
        {/* 档案折叠着也能用 ?archive= 打开某篇的旧报告：只挂抽屉，放在 details 外面免得被藏起来 */}
        {archiveId && !archiveOpen && <ArchiveList showList={false} />}
      </div>
    </div>
  )
}
