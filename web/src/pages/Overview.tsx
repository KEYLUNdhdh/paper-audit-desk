import { useRowMotion } from '../lib/useRowMotion'
import { useSelectionRail } from '../lib/useSelectionRail'
import { useEffect, useMemo, useState } from 'react'
import { CircleCheck, BookOpen, UsersRound, Award, Trophy, ChevronRight, ChevronDown, Search, SlidersHorizontal, ArrowDownUp } from 'lucide-react'
import UpdateTime from '../components/UpdateTime'
import SubmissionPulse from '../components/SubmissionPulse'
import { Panel } from '../components/Panel'
import { Link, useLocation, useOutletContext, useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { fmtInt, isMinorSev, num, str } from '../lib/format'
import { earlyPapers, overviewSets, participants, poolStats, problemStages, type PoolCounts } from '../lib/stats'
import type { Direction, Finding, Task } from '../lib/types'
import { matrixGroups, states } from '../lib/matrix'
import type { OpenLibrary } from '../components/Library'
import PoolReader from '../components/PoolReader'
import IssueTracker from '../components/IssueTracker'
import PaperDeck from '../components/PaperDeck'
import { jumpToSection } from '../components/Contents'
import { dashboardSection } from '../lib/router'
import { useReturning } from '../lib/useVisit'
import AuditMatrix from '../components/AuditMatrix'
import Section from '../components/Section'
import Readout from '../components/Readout'
import Skeleton from '../components/Skeleton'
import ErrorBar from '../components/ErrorBar'
import PaperLink from '../components/PaperLink'
import Avatar from '../components/Avatar'
import AiTodoPanel from '../components/AiTodoPanel'

export default function Dashboard() {
  const showLibrary = useOutletContext<OpenLibrary>()
  const [params, setParams] = useSearchParams()
  const location = useLocation()
  const returning = useReturning()
  const section = dashboardSection(location.search, location.hash)
  const [metric, setMetric] = useState<Metric>('open')
  const rail = useSelectionRail(metric)
  const { data, loading, error, stale, retry } = useData(
    ['overview', 'directions', 'tasks', 'claims', 'findings', 'papers', 'badges', 'leaderboard'],
    ['overview', 'tasks', 'directions', 'claims'],
  )

  const ready = !!data.overview && !!data.tasks && !!data.directions
  useEffect(() => {
    if (!section || !ready || returning || params.has('pool')) return
    const frame = requestAnimationFrame(() => jumpToSection(section))
    return () => cancelAnimationFrame(frame)
  }, [section, ready, returning, location.key, params])

  const view = useMemo(() => {
    const tasks = data.tasks || []
    const claims = data.claims || {}
    const dirs = data.directions || []
    const ov = data.overview
    // 展示厅只放本台流程确认的；早期结果计入公示总数，在问题页标明来源
    const findings = (data.findings || []).filter((f) => str(f.source) === 'desk' && !isMinorSev(f.sev))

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
      sets,
      outside: early.filter(id => !tasks.some(task => task.id === id)).length,
      pool,
      tasks,
      matrix: matrixGroups(tasks, claims, sets.audited, dirs, sets.ownedUnreviewed),
      statements: num(ov?.statements),
      stages: problemStages(ov, early),
      misprints: num(ov?.misprints),
      pioneers: (data.badges || []).filter((b) => b.badge === 'pioneer').length,
      participants: participants(data.leaderboard || [], claims),
    }
  }, [data])

  const { dirs, findings, titles, dirRows, pool, statements, stages, misprints, pioneers, participants: people } = view
  // 「已审论文」和首页同一口径：后端 overview.audited（含不在任务池里的早期结果论文）；审计池进度条仍按任务池分。
  const done = view.sets.audited.size
  const { open: todo } = pool
  const [sort, setSort] = useState<'default' | 'high' | 'low'>('default')
  const focus = dirs.find(d => d.id === params.get('direction'))
  const displayed = useMemo(() => {
    if (!focus) return view
    const tasks = view.tasks.filter(t => t.topic === focus.id)
    return { tasks, matrix: matrixGroups(tasks, data.claims || {}, view.sets.audited, [focus], view.sets.ownedUnreviewed) }
  }, [focus, view, data.claims])
  const [directionList, captureOrder] = useRowMotion(':scope > .direction-row', sort + metric)
  const visibleDirs = dirRows.filter(row => !focus || row.d.id === focus.id)
  if (sort !== 'default') {
    const ratio = (counts?: PoolCounts) => counts?.total ? counts[metric] / counts.total : 0
    visibleDirs.sort((a, b) => (ratio(a.counts) - ratio(b.counts)) * (sort === 'high' ? -1 : 1))
  }
  const selected = dirs.find(d => d.id === params.get('pool'))
  const branch = useMemo(() => {
    if (!selected) return null
    const tasks = view.tasks.filter(t => t.topic === selected.id)
    return { tasks, matrix: matrixGroups(tasks, data.claims || {}, view.sets.audited, [selected], view.sets.ownedUnreviewed) }
  }, [selected, view, data.claims])
  const state = params.get('state') === 'audited' ? 'audited' : 'open'

  return (
    <div className="overview data-dashboard">
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} savedAt={stale} /></div>}

      <div className="wrap">
        <aside className="overview-data" aria-busy={loading} aria-label="审计池读数">
          <div className="overview-heading">
            <div className="overview-titles">
              <h1 id="overview" tabIndex={-1}>数据看板</h1>
              <Link className="published-link" to="/findings?stage=published">
                <CircleCheck size={15} aria-hidden="true" />
                {stages.published ? '已公示 ' + fmtInt(stages.published) + ' 篇' : '查看问题与证据'}
                <ChevronRight size={14} aria-hidden="true" />
              </Link>
            </div>
            <UpdateTime updated={data.overview?.updated} />
          </div>
          <div className="kpi-strip">
            <Readout count={done} label="已审论文"
              action={{ name: '查看已审论文', target: () => showLibrary('audited') }} />
            <Readout count={statements} label="Lean 命题"
              action={{ name: '查看 Lean 命题', target: '/results' }} />
            <Readout count={stages.total} label="问题论文"
              action={{ name: '查看问题与证据', target: '/findings' }} tone="vermilion" />
            <Readout count={todo} label="可领取论文"
              action={{ name: '浏览可领取论文', target: () => showLibrary('open') }} tone="mineral" />
          </div>
          <div className="community-line">
            <Readout count={people} label="参与者" icon={<UsersRound size={17} aria-hidden="true" />}
              action={{ name: '查看社区贡献榜', target: '/community' }} />
            <Readout count={pioneers} label="审计先驱" icon={<Award size={17} aria-hidden="true" />}
              action={{ name: '查看审计先驱者', target: '/community#pioneers' }} />
          </div>

          <section id="pool" aria-labelledby="pool-title">
            <div className="insights-toolbar">
              <h2 id="pool-title">论文分布</h2>
              <label className="field-select">
                <SlidersHorizontal size={15} />
                <select aria-label="筛选研究方向" value={focus?.id || ''}
                  onChange={e => setParams(e.target.value ? { direction: e.target.value } : {})}>
                  <option value="">全部方向</option>
                  {dirs.map(d => <option key={d.id} value={d.id}>{d.name}</option>)}
                </select>
                <ChevronDown size={14} />
              </label>
              <button className="action-alt find-file" type="button" aria-haspopup="dialog" aria-label="查找论文" title="查找论文"
                onClick={() => showLibrary('all', focus?.name || '')}>
                <Search size={17} aria-hidden="true" /><span>查找论文</span>
              </button>
            </div>
            <div className="insight-panels">
              {displayed.tasks.length ? <AuditMatrix key={focus?.id || 'all'} data={displayed.matrix} tasks={displayed.tasks} /> : (
                <div className="audit-chart">
                  {loading ? <div className="matrix-plot skeleton" /> : <p className="text-dim">暂无审计池数据</p>}
                </div>
              )}
              <IssueTracker stages={stages} misprints={misprints} />
            </div>
          </section>
          <div className="dashboard-row">
            <Panel id="confirmed" title="最新 Lean 确认"
              actions={<Link to="/findings" className="link-quiet text-sm">全部证据 <ChevronRight size={15} /></Link>}>
            {loading && !data.findings ? (
              <Skeleton rows={2} height={96} />
            ) : findings.length ? (
              <div className="confirmation-list">
                {findings.slice(0, 2).map((f) => (
                  <FindingRow key={f.paper} finding={f} title={titles[f.paper] || str(f.paper_title) || str(f.title) || f.paper} />
                ))}
              </div>
            ) : (
              <p className="text-[15px] text-dim">还没有经 Lean 确认的问题。</p>
            )}
            </Panel>
            <SubmissionPulse updated={data.overview?.updated} />
          </div>
          <div className="overview-links" aria-label="相关入口">
            <Link to="/results?section=bounty"><Trophy size={16} /> 赏金榜</Link>
            <Link to="/results"><BookOpen size={16} /> 论文 · 每篇写成了哪些 Lean 命题</Link>
          </div>
        </aside>
        <section id="directions" aria-label="方向进度" className="audit-directions">
          <div className="directory-tools">
            <h2>方向进度</h2>
            <span className="topic-key" role="status">{metrics[metric].numerator} ÷ 该方向总篇数</span>
            <label className="field-select">
              <ArrowDownUp size={15} />
              <select aria-label="按占比排序" value={sort} onChange={event => { captureOrder(); setSort(event.target.value as typeof sort) }}>
                <option value="default">默认顺序</option>
                <option value="high">占比从高到低</option>
                <option value="low">占比从低到高</option>
              </select>
              <ChevronDown size={14} />
            </label>
          </div>
          {loading && !data.directions ? (
            <Skeleton rows={3} height={56} />
          ) : dirs.length ? (
            <>
              <div ref={directionList} className="directions-grid" data-metric={metric}>
                <div className="directory-header">
                  <span>{focus?.name || '全部研究方向'} · {fmtInt(displayed.tasks.length)} 篇</span>
                  <fieldset className="segments" ref={rail}>
                    <legend className="sr-only">选择要比较的论文占比</legend>
                    {(Object.keys(metrics) as Metric[]).map(key => (
                      <label key={key}>
                        <input type="radio" name="topic-metric" value={key} className="sr-only" checked={metric === key}
                          onChange={() => { captureOrder(); setMetric(key) }} />
                        {metrics[key].label}
                      </label>
                    ))}
                  </fieldset>
                </div>
                <div className="direction-head" aria-hidden="true">
                  <span>研究方向</span><span>{metrics[metric].share}</span>
                  <span>审计池论文</span><span>问题记录</span><span>参与情况</span><span>操作</span>
                </div>
                {visibleDirs.map(({ d, counts, doing }) => (
                  <DirectionRow focus={focus?.id} key={d.id} direction={d} counts={counts} doing={doing} metric={metric} />
                ))}
              </div>
              <p className="direction-note">
                <span>池内有 {fmtInt(pool.problems)} 篇问题论文{view.outside > 0 && <>，另有 <Link to="/findings?topic=outside">{fmtInt(view.outside)} 篇早期结果</Link>未计入各方向</>}。</span>
              </p>
            </>
          ) : (
            <p className="text-[15px] text-dim">方向数据未加载。</p>
          )}
        </section>


        {branch && selected && (
          <DirectionReader key={selected.id + '/' + state} title={selected.name || selected.id}
            tasks={branch.tasks} matrix={branch.matrix} state={state}
            onClosed={() => setParams(focus ? { direction: focus.id } : {}, { replace: true })} />
        )}

        <Section
          id="desk-ai"
          number="04"
          title="审计台 AI 待办"
          hint={<span>审核与 Lean 编译分开排队，点开阶段查看任务</span>}
          actions={<Link to="/results" className="link-quiet text-sm">论文 →</Link>}
        >
          <AiTodoPanel ready={!loading} />
        </Section>
        {data.tasks && data.claims && (
          <PaperDeck key={focus?.id || 'all'} tasks={displayed.tasks}
            available={displayed.matrix.status.find(g => g.label === states.open)?.indices ?? []}
            directions={dirs} claims={data.claims} />
        )}
      </div>
    </div>
  )
}

function FindingRow({ finding, title }: { finding: Finding; title: string }) {
  return (
    <article>
      <CircleCheck size={18} aria-hidden="true" />
      <div>
        <h3><PaperLink id={finding.paper} title={title} marker /></h3>
        <div className="confirmation-meta">
          <span className="num">{finding.paper}</span>
          {finding.title && <span>{finding.title}</span>}
        </div>
      </div>
      <Link className="link-quiet" to={`/findings?paper=${encodeURIComponent(finding.paper)}`}>
        证据与详情 <ChevronRight size={15} />
      </Link>
    </article>
  )
}

function DirectionReader({ title, tasks, matrix, state, onClosed }: {
  title: string
  tasks: Task[]
  matrix: ReturnType<typeof matrixGroups>
  state: 'open' | 'audited'
  onClosed: () => void
}) {
  const [open, setOpen] = useState(true)
  const [reader, setReader] = useState(() => ({
    group: matrix.status.findIndex(g => g.label === states[state]), offset: 0, query: '',
  }))
  return (
    <PoolReader groups={matrix.status} statuses={matrix.status} topics={matrix.topic}
      title={title} tasks={tasks} perCell={10} open={open} reading={reader}
      onChange={setReader} onClose={() => setOpen(false)} onClosed={onClosed} />
  )
}

const metrics = {
  open: { label: '可领取', numerator: '可领取篇数', share: '可领取占比' },
  audited: { label: '已审', numerator: '已审篇数', share: '已审占比' },
  problems: { label: '发现问题', numerator: '发现问题的篇数', share: '问题论文占比' },
}
type Metric = keyof typeof metrics

function DirectionRow({ direction, counts, doing, metric, focus }: {
  focus?: string
  direction: Direction
  counts?: PoolCounts
  doing: string[]
  metric: Metric
}) {
  const audited = counts?.audited ?? 0
  const open = counts?.open ?? 0
  const issues = counts?.problems ?? 0
  const total = counts?.total ?? 0
  const count = counts?.[metric] ?? 0
  const { label, share } = metrics[metric]
  const topic = encodeURIComponent(direction.id)
  const poolLink = '/dashboard?pool=' + topic + (focus ? '&direction=' + encodeURIComponent(focus) : '')
  const name = direction.name || direction.id
  const value = total ? 100 * count / total : undefined
  const percentage = value === undefined ? '—' : value.toFixed(1) + '%'
  const description = total ? `${label} ${fmtInt(count)} 篇，共 ${fmtInt(total)} 篇，占 ${percentage}` : '本方向暂无论文'
  return (
    <div className="direction-row">
      <div className="topic-label">
        <h3><Link to={poolLink + '&state=open'} aria-haspopup="dialog">{direction.name}</Link></h3>
        <div>共 {fmtInt(total)} 篇</div>
        {direction.desc && <p className="mt-1 text-sm leading-6 text-dim">{direction.desc}</p>}
      </div>
      <div className="topic-data">
        <div
          className="topic-progress" role="progressbar" title={description}
          aria-label={direction.name + '的' + share}
          aria-valuemin={0} aria-valuemax={100}
          aria-valuenow={value}
          aria-valuetext={description}
        >
          <div className="topic-ratio">
            <span className="topic-measure" key={metric}>{share}</span>
            <strong>{value === undefined ? '—' : <>{value.toFixed(1)}<small>%</small></>}</strong>
          </div>
          <div className="topic-track">
            <span className="progress-fill" style={{ width: (value ?? 0) + '%', minWidth: count ? 1 : 0 }} />
          </div>
        </div>
        <span className="topic-counts">
          <Link to={poolLink + '&state=audited'} aria-haspopup="dialog" aria-label={name + '已审 ' + audited + ' 篇'}>已审 <b>{fmtInt(audited)}</b></Link> · <Link to={poolLink + '&state=open'} aria-haspopup="dialog" aria-label={name + '可领取 ' + open + ' 篇'}>可领 <b>{fmtInt(open)}</b></Link>
        </span>
      </div>
      <div className="topic-issues">
        {issues ? <Link to={'/findings?topic=' + topic} aria-label={name + '的 ' + issues + ' 篇问题记录'} className="text-vermilion">{fmtInt(issues)} 篇有问题</Link> : '暂无记录'}
      </div>
      <span
        className="topic-people"
        title={doing.length ? doing.join('、') : undefined}
        aria-label={doing.length ? doing.map((u) => '@' + u).join('、') + ' 在做' : '还没人在做'}
      >
        {doing.length ? (
          <>
            <span className="flex -space-x-1" aria-hidden="true">
              {doing.slice(0, 3).map((user) => (
                <Avatar key={user} user={user} size={23} />
              ))}
            </span>
            <span aria-hidden="true">{doing.length} 人在做</span>
          </>
        ) : '还没人在做'}
      </span>
      <Link to={`/join?branch=${encodeURIComponent(direction.id)}`} className="claim-link" aria-label={direction.name + '，领一篇'}>
        领一篇
      </Link>
    </div>
  )
}
