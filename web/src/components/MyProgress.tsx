import { useMemo, useState } from 'react'
import { Link } from 'react-router-dom'
import { fmtInt } from '../lib/format'
import MathText from './MathText'
import type { ProgressData, ProgressDuty, ProgressPaper, ProgressRow, ProgressTone, ProgressUser } from '../lib/types'
import '../styles/progress.css'

/**
 * 「我的进度」：给不懂 Lean 的人看——一共几篇、几条，完成多少，每条卡在五站中的哪一站，哪些要自己的 AI 处理。
 * 所有判定都在后端（tools/lean_desk.py user_progress，和 desk.py mine 同一份）；这里只按 data/progress.json 的字段画出来。
 */

const TONES: { tone: ProgressTone; label: string }[] = [
  { tone: 'good', label: '证明成立' },
  { tone: 'problem', label: '确认实质性问题' },
  { tone: 'minor', label: '只是笔误或轻微' },
  { tone: 'neutral', label: '已结束，无结论' },
  { tone: 'wait', label: '在等结果' },
  { tone: 'todo', label: '要你处理' },
]
const DONE: ProgressTone[] = ['good', 'problem', 'minor', 'neutral']
type Filter = 'all' | 'todo' | 'wait' | 'done'
const FILTERS: { key: Filter; label: string }[] = [
  { key: 'all', label: '全部' },
  { key: 'todo', label: '有要你处理的' },
  { key: 'wait', label: '有在等结果的' },
  { key: 'done', label: '全部完成' },
]
const STEP = 10

function toneCounts(data: ProgressData, rows: ProgressRow[]) {
  const out: Record<ProgressTone, number> = { good: 0, problem: 0, minor: 0, neutral: 0, wait: 0, todo: 0 }
  for (const r of rows) {
    const k = data.kinds[r.k]
    if (k) out[k.tone]++
  }
  return out
}

function paperFilter(p: ProgressPaper): Exclude<Filter, 'all'> {
  if (p.act) return 'todo'
  return p.wait ? 'wait' : 'done'
}

/** 筛选按「这篇里有没有这类结论」：一篇可以同时出现在「要你处理」和「在等结果」里，和上面的条数对得上。 */
function inFilter(p: ProgressPaper, f: Filter): boolean {
  if (f === 'todo') return p.act
  if (f === 'wait') return p.wait > 0
  if (f === 'done') return paperFilter(p) === 'done'
  return true
}

export default function MyProgress({ data, user, isMe }: { data: ProgressData | null | undefined; user: string; isMe: boolean }) {
  const who = isMe ? '你' : ' @' + user + ' '
  const me: ProgressUser | undefined = data?.users?.[user.toLowerCase()]
  const [filter, setFilter] = useState<Filter>('all')
  const [shown, setShown] = useState(STEP)

  const all = useMemo(() => (data && me ? me.papers.flatMap((p) => p.rows) : []), [data, me])
  const tones = useMemo(() => (data ? toneCounts(data, all) : null), [data, all])
  // 第 1 站按篇算（领了还没交的论文），其余各站按结论条数算。
  const stageCounts = useMemo(() => {
    if (!data || !me) return []
    return data.stages.map((_, i) => i === 0 ? me.claimed : me.papers.reduce((n, p) => n + (p.stages[i] || 0), 0))
  }, [data, me])
  const byFilter = useMemo(() => {
    const out: Record<Filter, ProgressPaper[]> = { all: [], todo: [], wait: [], done: [] }
    for (const p of me?.papers || []) {
      for (const { key } of FILTERS) if (inFilter(p, key)) out[key].push(p)
    }
    return out
  }, [me])

  if (!data || !data.kinds || !data.stages) {
    return <p className="py-4 text-base text-dim">进度数据还在生成，稍后刷新再看。</p>
  }
  const duties = me?.duties || []
  if (!me || !tones) {
    return (
      <p className="py-4 text-base text-dim">
        {isMe ? '你' : '@' + user + ' '}还没有交过论文。领一篇论文、让 AI 把它写成 Lean 交上来，进度就会出现在这里。
      </p>
    )
  }

  const total = all.length
  const done = DONE.reduce((n, t) => n + tones[t], 0)
  const percent = total ? Math.round((done / total) * 100) : 0
  const list = byFilter[filter]
  const papers = list.slice(0, shown)
  const lastStage = data.stages.length - 1

  return (
    <div className="my-progress" data-my-progress={me.user}>
      {duties.length > 0 && <Duties duties={duties} who={who} />}
      {me.papers.length > 0 && <>
      <div className="mp-summary">
        <p className="mp-headline">
          {isMe ? '你' : '@' + user + ' '}一共在做 <b className="num">{fmtInt(me.papers.length)}</b> 篇论文，{total ? <>已交上来的拆成了 <b className="num">{fmtInt(total)}</b> 条可以检查的结论，已经完成 <b className="num">{percent}%</b>。</> : '还没有交上来的结论。'}
        </p>
        <p className="mp-sub">
          {me.act_papers
            ? <><span className="mp-dot" data-tone="todo" aria-hidden="true" />有 <b className="num">{fmtInt(me.act_papers)}</b> 篇论文等{who}的 AI 动手{me.todo ? <>（共 <b className="num">{fmtInt(me.todo)}</b> 条结论）</> : null}，其余的在自动流程里往前走。</>
            : (isMe ? '你' : '@' + user + ' ') + '现在没有要处理的，剩下的都在自动流程里往前走。'}
        </p>

        <ToneBar counts={tones} total={total} big />
        <ul className="mp-legend" aria-label="颜色说明">
          {TONES.map(({ tone, label }) => (
            <li key={tone}><span className="mp-dot" data-tone={tone} aria-hidden="true" />{label} <b className="num">{fmtInt(tones[tone])}</b></li>
          ))}
        </ul>

        <div className="mp-tiles">
          <Tile tone="todo" value={me.todo} label="要你处理" note="被 AI 打回、要证明、要重写的" active={filter === 'todo'} onClick={() => { setFilter('todo'); setShown(STEP) }} />
          <Tile tone="wait" value={me.wait} label="在等结果" note="审计台 AI 或别人正在处理，不用管" active={filter === 'wait'} onClick={() => { setFilter('wait'); setShown(STEP) }} />
          <Tile tone="good" value={done} label="已完成" note="证明成立、确认了问题或已结束" active={filter === 'done'} onClick={() => { setFilter('done'); setShown(STEP) }} />
        </div>

        <h3 className="mp-h3">每条结论要走的五站</h3>
        <ol className="mp-pipeline" aria-label="每站现在停着多少">
          {data.stages.map((name, i) => (
            <li key={name} data-active={stageCounts[i] > 0 || undefined} data-last={i === lastStage || undefined}>
              <span className="mp-node num">{fmtInt(stageCounts[i])}</span>
              <span className="mp-stage">{i + 1}. {name}{i === 0 ? '（篇）' : ''}</span>
            </li>
          ))}
        </ol>
        <p className="mp-note">第 1 站数的是领了还没交的论文篇数，其余数的是停在这一站的结论条数。前四站走完才算完成；被 AI 打回的停在第 2 站，等改好重交。</p>
      </div>

      <div className="mp-filter" role="group" aria-label="按状态筛选论文">
        {FILTERS.map(({ key, label }) => (
          <button key={key} type="button" aria-pressed={filter === key} onClick={() => { setFilter(key); setShown(STEP) }}>
            {label} <span className="num">{byFilter[key].length}</span>
          </button>
        ))}
      </div>

      {papers.length ? (
        <div className="mp-papers">
          {papers.map((p) => <PaperCard key={p.paper} data={data} paper={p} who={who} />)}
        </div>
      ) : (
        <p className="py-4 text-base text-dim">这一类没有论文。</p>
      )}
      {list.length > shown && (
        <button type="button" className="link-quiet mt-4 text-base" onClick={() => setShown(shown + STEP)}>
          再显示 {Math.min(STEP, list.length - shown)} 篇（还有 {list.length - shown} 篇）
        </button>
      )}

      </>}

      <details className="mp-agent">
        <summary>给 AI 用的命令</summary>
        <p>让你的 AI 运行 <code>python3 desk.py mine --json</code>，能拿到同一份清单，每条都带下一步要运行的命令。这页和它用的是同一套判定。</p>
      </details>
    </div>
  )
}

/** 交一份审一份：派给这个人的复核，排在进度最上面（和 desk.py mine 的 todo 前几条同一份）。 */
function Duties({ duties, who }: { duties: ProgressDuty[]; who: string }) {
  const pending = duties.filter((d) => d.k === 'duty').length
  return (
    <section className="mp-duties" data-mp-duties={duties.length} aria-label="派给你的复核">
      <h3 className="mp-h3">派给{who}的复核 <span className="num text-dim">{duties.length}</span></h3>
      <p className="mp-note">
        交一份审一份：{pending ? <>{who}被派了 <b className="num">{pending}</b> 条别人的结论，只照论文原文再写一版 Lean（不看原版），一天内交。</> : null}
        交了第二版的，再证明它和原版等价，证出来就算复核完成、拿复核分。
      </p>
      <ul className="mp-duty-list">
        {duties.map((d) => (
          <li key={d.id} data-duty={d.k}>
            <span className="mp-dot" data-tone="todo" aria-hidden="true" />
            <Link to={'/results?paper=' + encodeURIComponent(d.paper)} state={{ fromList: '我的进度' }} className="link-quiet">
              <span className="num text-xs text-dim">{d.of || d.id}</span>
              {d.label ? <span> {d.label}</span> : null}
              {d.title ? <span className="text-dim"> · <MathText text={d.title} /></span> : null}
            </Link>
            <span className="mp-why">{d.k === 'duty' ? '照原文盲写第二版' : '证明第二版和原版等价'}{d.until ? <>，<span className="num">{d.until.slice(5, 16).replace('T', ' ')}</span> 前交（UTC）</> : null}</span>
            <code className="mp-duty-cmd">{d.next}</code>
          </li>
        ))}
      </ul>
    </section>
  )
}

function Tile({ tone, value, label, note, active, onClick }: {
  tone: ProgressTone; value: number; label: string; note: string; active: boolean; onClick: () => void
}) {
  return (
    <button type="button" className="mp-tile" data-tone={tone} aria-pressed={active} onClick={onClick}>
      <span className="mp-tile-value num">{fmtInt(value)}</span>
      <span className="mp-tile-label"><span className="mp-dot" data-tone={tone} aria-hidden="true" />{label}</span>
      <span className="mp-tile-note">{note}</span>
    </button>
  )
}

function ToneBar({ counts, total, big }: { counts: Record<ProgressTone, number>; total: number; big?: boolean }) {
  const text = TONES.filter(({ tone }) => counts[tone]).map(({ tone, label }) => label + ' ' + counts[tone]).join('，')
  return (
    <div className={'mp-bar' + (big ? ' mp-bar-big' : '')} role="img" aria-label={'共 ' + total + ' 条：' + (text || '无')}>
      {TONES.map(({ tone }) => counts[tone] ? (
        <span key={tone} data-tone={tone} style={{ flexGrow: counts[tone] }} />
      ) : null)}
    </div>
  )
}

function PaperCard({ data, paper, who }: { data: ProgressData; paper: ProgressPaper; who: string }) {
  const counts = toneCounts(data, paper.rows)
  const total = paper.rows.length
  const done = total - paper.todo - paper.wait
  // 这篇论文最慢的一条停在哪一站（还没完成的里面最靠前的）。
  const open = paper.rows.filter((r) => !DONE.includes(data.kinds[r.k]?.tone))
  const slowest = open.length ? Math.min(...open.map((r) => data.kinds[r.k]?.stage ?? 0)) : data.stages.length - 1
  const state = paperFilter(paper)
  const groups = useMemo(() => {
    const m = new Map<string, ProgressRow[]>()
    for (const r of paper.rows) m.set(r.k, [...(m.get(r.k) || []), r])
    return [...m.entries()]
  }, [paper.rows])

  return (
    <article className="mp-paper" data-progress-paper={paper.paper} data-state={state}>
      <div className="mp-paper-head">
        <Link to={'/results?paper=' + encodeURIComponent(paper.paper)} state={{ fromList: '我的进度' }}
          className="mp-paper-title" title={paper.title || paper.paper}>
          <span className="num text-xs text-dim">{paper.paper}</span>
          <span className="mp-paper-name"><MathText text={paper.title || '（标题待补）'} /></span>
        </Link>
        <span className="mp-chip" data-tone={state === 'done' ? 'good' : state}>
          {state === 'todo' ? '要你处理' : state === 'wait' ? '在等结果' : '全部完成'}
        </span>
      </div>

      {total > 0 && <ToneBar counts={counts} total={total} />}
      <p className="mp-paper-line">
        {total > 0 ? <>
          <span className="num">{total}</span> 条结论，完成 <span className="num">{done}</span> 条
          {paper.wait ? <>，<span className="num">{paper.wait}</span> 条在等结果</> : null}
          {paper.todo ? <>，<b className="mp-todo-text"><span className="num">{paper.todo}</span> 条要{who}处理</b></> : null}
          {open.length ? <span className="text-dim"> · 最慢的一条在第 {slowest + 1} 站「{data.stages[slowest]}」</span> : null}
        </> : paper.claimed != null ? <>论文领到了，等{who}的 AI 把它写成 Lean 交上来（第 1 站）</> : '还没有交上来的结论'}
      </p>

      {paper.missing?.length ? (
        <p className="mp-missing">
          <span className="mp-dot" data-tone="todo" aria-hidden="true" />
          还有 {paper.missing.length} 条主要结论没写成 Lean：{paper.missing.slice(0, 6).join('、')}{paper.missing.length > 6 ? ' 等' : ''}。补上才能拿全篇的分。
        </p>
      ) : null}

      {total > 0 && (
        <details className="mp-detail">
          <summary>看每条结论</summary>
          {groups.map(([k, rows]) => {
            const kind = data.kinds[k]
            return (
              <div key={k} className="mp-group">
                <p className="mp-group-head">
                  <span className="mp-dot" data-tone={kind?.tone} aria-hidden="true" />
                  <b>{kind?.say || k}</b>
                  <span className="text-dim"> · <span className="num">{rows.length}</span> 条 · 第 {(kind?.stage ?? 0) + 1} 站</span>
                </p>
                <ul>
                  {rows.slice(0, 30).map((r) => (
                    <li key={r.id}>
                      <span className="num text-xs text-dim">{r.id}</span>
                      {r.label ? <span> {r.label}</span> : null}
                      {r.why ? <span className="mp-why">AI 的意见：{r.why}</span> : null}
                    </li>
                  ))}
                  {rows.length > 30 && <li className="text-dim">还有 {rows.length - 30} 条</li>}
                </ul>
              </div>
            )
          })}
        </details>
      )}
    </article>
  )
}
