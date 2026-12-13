import { useMemo } from 'react'
import { ArrowRight, ArrowUpRight } from 'lucide-react'
import { Link } from 'react-router-dom'
import { useData } from '../lib/useData'
import { fmtInt, num, pct, str } from '../lib/format'
import { earlyPapers, overviewSets, participants, poolStats, problemStages, type PoolCounts } from '../lib/stats'
import type { Direction, Finding } from '../lib/types'
import PageHero from '../components/PageHero'
import Section from '../components/Section'
import Readout from '../components/Readout'
import Tag from '../components/Tag'
import Skeleton from '../components/Skeleton'
import ErrorBar from '../components/ErrorBar'
import MathText from '../components/MathText'
import PaperLink from '../components/PaperLink'
import Avatar from '../components/Avatar'
import AiTodoPanel from '../components/AiTodoPanel'

export default function Overview() {
  const { data, loading, error, retry } = useData(
    ['overview', 'directions', 'tasks', 'claims', 'findings', 'papers', 'badges', 'leaderboard'],
    ['overview', 'tasks', 'directions', 'claims'],
  )

  const view = useMemo(() => {
    const tasks = data.tasks || []
    const claims = data.claims || {}
    const dirs = data.directions || []
    const ov = data.overview
    // 展示厅只放本台流程确认的；早期结果在问题页单独列出，不算在数里
    // 最新确认只列本台流程的实质性问题；只有笔误的（sev 是笔误）不算「找到问题」，在问题页单列
    const findings = (data.findings || []).filter((f) => str(f.source) === 'desk' && str(f.sev) !== '笔误')

    const titles: Record<string, string> = {}
    ;[...tasks, ...(data.papers || [])].forEach((p) => { titles[p.id] = str(p.title) })

    const early = earlyPapers(data.findings)
    const sets = overviewSets(ov, early)
    const pool = poolStats(tasks, claims, sets)
    const dirRows = dirs.map((d) => ({ d, counts: pool.byTopic[d.id], doing: pool.doingUsers[d.id] || [] }))

    return {
      dirs,
      findings,
      titles,
      dirRows,
      pool,
      statements: num(ov?.statements),
      stages: problemStages(ov, early),
      misprints: num(ov?.misprints),
      pioneers: (data.badges || []).filter((b) => b.badge === 'pioneer').length,
      participants: participants(data.leaderboard || [], claims),
    }
  }, [data])

  const { dirs, findings, titles, dirRows, pool, statements, stages, misprints, pioneers, participants: people } = view
  const { total, audited: done, doing, open: todo, other } = pool
  const p = (n: number) => pct(n, total, 1)

  return (
    <div>
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} /></div>}

      <PageHero
        title={
          <>
            为人类最顶尖的数学<br className="md:hidden" />
            与科学真理，建立<br className="md:hidden" />
            <span className="whitespace-nowrap text-vermilion">零信任、内核级的</span>
            <br className="md:hidden" />
            <span className="whitespace-nowrap">自动化审计基础设施</span>。
          </>
        }
        lede={
          <>
            同行评审长期依赖少数专家的肉眼与经验：昂贵、缓慢，无法复现。
            我们把论文拆成机器可验证的原子命题，由 AI 形式化、Lean 内核判定；两份独立证明等价，才叫「Lean 确认」。
          </>
        }
        actions={
          <>
            <Link
              to="/join"
              className="inline-flex items-center gap-2 border border-vermilion bg-vermilion px-5 py-3 text-sm font-semibold text-[color:var(--on-vermilion)] transition-colors hover:bg-vermilion/90"
            >
              带 AI 加入 <ArrowRight size={16} />
            </Link>
            <Link
              to="/findings"
              className="inline-flex items-center gap-2 border border-line px-5 py-3 text-sm transition-colors hover:border-dim"
            >
              看已确认的问题 <ArrowUpRight size={16} />
            </Link>
          </>
        }
        aside={
          <aside className="w-full border border-line bg-surface p-[21px]" aria-label="审计池读数">
            <div className="grid grid-cols-2 gap-[13px]">
              <Readout value={fmtInt(done)} label="篇论文已审" />
              <Readout value={fmtInt(statements)} label="条结论写成了 Lean" />
              <Readout value={fmtInt(stages.total)} label="篇找到问题" tone="vermilion" />
              <Link to="/results?section=bounty" className="block transition-opacity hover:opacity-80" aria-label={`${fmtInt(todo)} 篇等人来领，去赏金榜领题`}>
                <Readout value={fmtInt(todo)} label="篇等人来领" tone="amber" />
              </Link>
              <Readout value={fmtInt(people)} label="位参与者" />
              <Readout value={fmtInt(pioneers)} label="位审计先驱者" />
            </div>

            <Link to="/findings" className="mt-[13px] block text-[12px] leading-5 text-dim transition-colors hover:text-ink">
              找到问题的 <b className="num font-medium text-ink">{fmtInt(stages.total)}</b> 篇里：已公示{' '}
              <b className="num font-medium text-ink">{fmtInt(stages.published)}</b>
              {stages.early > 0 && <>（含早期结果 <b className="num font-medium text-ink">{fmtInt(stages.early)}</b>）</>} · 等 AI 复核{' '}
              <b className="num font-medium text-ink">{fmtInt(stages.pending)}</b>
              {misprints > 0 && <>；另有 <b className="num font-medium text-ink">{fmtInt(misprints)}</b> 篇只有笔误</>} →
            </Link>

            <div className="mt-[21px]" role="group" aria-label="审计池进度">
              <div className="flex h-2.5 overflow-hidden bg-[var(--surface-2)]">
                <span className="h-full bg-mineral" style={{ width: p(done) }} />
                <span className="h-full bg-amber" style={{ width: p(doing) }} />
                <span className="h-full bg-line" style={{ width: p(todo) }} />
                <span className="h-full bg-dim/30" style={{ width: p(other) }} />
              </div>
              <div className="mt-3 grid grid-cols-2 gap-x-4 gap-y-1.5 text-[12px] text-dim">
                <span className="inline-flex items-center gap-1.5">
                  <span className="h-2 w-2 bg-mineral" aria-hidden="true" />已审{' '}
                  <b className="num font-medium text-ink">{fmtInt(done)}</b>
                </span>
                <span className="inline-flex items-center gap-1.5">
                  <span className="h-2 w-2 bg-amber" aria-hidden="true" />进行中{' '}
                  <b className="num font-medium text-ink">{fmtInt(doing)}</b>
                </span>
                <span className="inline-flex items-center gap-1.5">
                  <span className="h-2 w-2 bg-line" aria-hidden="true" />可领取{' '}
                  <b className="num font-medium text-ink">{fmtInt(todo)}</b>
                </span>
                <span className="inline-flex items-center gap-1.5" title="旧流程审过、还没写成 Lean 的，或暂时没法形式化的">
                  <span className="h-2 w-2 bg-dim/30" aria-hidden="true" />其他{' '}
                  <b className="num font-medium text-ink">{fmtInt(other)}</b>
                </span>
                <span className="col-span-2">
                  审计池共 <b className="num font-medium text-ink">{fmtInt(total)}</b> 篇
                </span>
              </div>
            </div>

            <div className="mt-[21px] border-t border-line pt-[13px]">
              <Link
                to="/results?section=bounty"
                className="flex items-center justify-between gap-3 text-sm font-semibold text-amber transition-colors hover:text-ink"
              >
                <span className="inline-flex items-center gap-1.5">
                  赏金榜 · 去「论文」页领题 <ArrowRight size={14} aria-hidden="true" />
                </span>
                <span className="num text-xs text-dim">
                  待领 <b className="font-medium text-ink">{fmtInt(todo)}</b>
                </span>
              </Link>

              <Link
                to="/results"
                className="mt-2 flex items-center justify-between gap-3 text-sm text-dim transition-colors hover:text-ink"
              >
                <span className="inline-flex items-center gap-1.5">
                  论文 · 每篇写成了哪些 Lean 命题 <ArrowRight size={14} aria-hidden="true" />
                </span>
              </Link>
            </div>
          </aside>
        }
      />

      <div className="wrap">
        <Section
          id="confirmed"
          title="最新 Lean 确认"
          actions={<Link to="/findings" className="link-quiet text-sm">全部问题与证据 →</Link>}
        >
          {loading && !data.findings ? (
            <Skeleton rows={2} height={96} />
          ) : findings.length ? (
            findings.slice(0, 2).map((f) => (
              <FindingRow key={f.paper} finding={f} title={titles[f.paper] || str(f.paper_title) || str(f.title) || f.paper} />
            ))
          ) : (
            <p className="text-[15px] text-dim">还没有经 Lean 确认的问题。</p>
          )}
        </Section>

        <Section
          id="directions"
          title="方向进度"
          hint={<span>按方向看审计池 · 领题与复制 prompt 在加入页</span>}
          actions={<Link to="/join" className="link-quiet text-sm">去加入页 →</Link>}
        >
          {loading && !data.directions ? (
            <Skeleton rows={3} height={56} />
          ) : dirs.length ? (
            <div className="grid gap-px bg-line md:grid-cols-2">
              {dirRows.map(({ d, counts, doing }) => (
                <DirectionRow key={d.id} direction={d} counts={counts} doing={doing} />
              ))}
            </div>
          ) : (
            <p className="text-[15px] text-dim">方向数据未加载。</p>
          )}
        </Section>

        <Section
          id="desk-ai"
          title="审计台 AI 待办"
          hint={<span>大家交上来、排着等审计台 AI 处理的活 · 分快慢两条车道 · 点一行看是哪几件</span>}
          actions={<Link to="/results" className="link-quiet text-sm">论文 →</Link>}
        >
          <AiTodoPanel ready={!loading} />
        </Section>
      </div>
    </div>
  )
}

function FindingRow({ finding, title }: { finding: Finding; title: string }) {
  return (
    <article className="border-b border-line py-5 first:border-t">
      <div className="flex flex-wrap items-center gap-x-3 gap-y-1">
        <span className="num text-xs text-dim">{finding.paper}</span>
        <Tag tag={{ label: 'Lean 确认', tone: 'vermilion' }} />
        <Link className="link-quiet ml-auto shrink-0 text-sm" to={`/findings?paper=${encodeURIComponent(finding.paper)}`}>
          证据与详情 →
        </Link>
      </div>
      <h3 className="mt-2 display min-w-0 text-lg md:text-xl">
        <PaperLink id={finding.paper} title={title} marker />
      </h3>
      <p className="mt-2 line-clamp-2 max-w-[68ch] text-[15px] leading-7 text-dim">
        <MathText text={finding.text} />
      </p>
    </article>
  )
}

function DirectionRow({ direction, counts, doing }: { direction: Direction; counts?: PoolCounts; doing: string[] }) {
  const audited = counts?.audited ?? 0
  const open = counts?.open ?? 0
  const issues = counts?.problems ?? 0
  const total = counts?.total ?? 0
  const value = total > 0 ? Math.round((100 * audited) / total) : 0
  return (
    <div className="flex min-w-0 flex-col gap-2 bg-bg px-4 py-4">
      <div className="flex min-w-0 items-center gap-x-3">
        <span className="h-2.5 w-2.5 shrink-0" style={{ background: direction.color || 'var(--vermilion)' }} aria-hidden="true" />
        <h3 className="min-w-0 flex-1 truncate font-serif text-base font-black">{direction.name}</h3>
        {issues > 0 && <span className="num shrink-0 text-xs text-vermilion">{fmtInt(issues)} 篇有问题</span>}
        <Link
          to={`/join?branch=${encodeURIComponent(direction.id)}`}
          className="ml-1 inline-flex shrink-0 items-center gap-1 text-sm text-mineral hover:underline"
        >
          领一篇 <ArrowRight size={13} />
        </Link>
      </div>
      {direction.desc && (
        <p className="-mt-1 truncate text-xs text-dim" title={direction.desc}>
          {direction.desc}
        </p>
      )}
      <div className="flex min-w-0 flex-wrap items-center gap-x-3 gap-y-2">
        <div
          role="progressbar"
          aria-valuemin={0}
          aria-valuemax={100}
          aria-valuenow={value}
          aria-label={direction.name + '审计进度'}
          className="h-1.5 min-w-16 flex-1 bg-[var(--surface-2)]"
        >
          <span className="block h-full bg-mineral" style={{ width: value + '%' }} />
        </div>
        <span className="num shrink-0 whitespace-nowrap text-xs text-dim">
          已审 <b className="font-medium text-ink">{fmtInt(audited)}</b> · 可领{' '}
          <b className="font-medium text-ink">{fmtInt(open)}</b>
        </span>
        <span
          className="ml-auto flex min-w-0 items-center gap-1.5 text-xs text-dim"
          title={doing.length ? doing.join('、') : undefined}
          aria-label={doing.length ? doing.map((u) => '@' + u).join('、') + ' 在做' : '还没人在做'}
        >
          {doing.length ? (
            <>
              <span className="flex -space-x-1" aria-hidden="true">
                {doing.slice(0, 3).map((user) => (
                  <Avatar key={user} user={user} size={20} />
                ))}
              </span>
              <span className="whitespace-nowrap" aria-hidden="true">{doing.length} 人在做</span>
            </>
          ) : (
            <span className="whitespace-nowrap">还没人在做</span>
          )}
        </span>
      </div>
    </div>
  )
}