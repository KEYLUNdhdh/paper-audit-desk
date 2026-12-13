import { useMemo, useState } from 'react'
import { ChevronRight } from 'lucide-react'
import { useData } from '../lib/useData'
import { useInView } from '../lib/useInView'
import { bjTime, buildAiTodo, type TodoLane, type TodoStage } from '../lib/aiTodo'
import { cx } from '../lib/cx'
import Readout from './Readout'
import Skeleton from './Skeleton'
import ErrorBar from './ErrorBar'

const SHOW = 30

const hoursText = (h: number) => (h < 1 ? Math.max(1, Math.round(h * 60)) + ' 分钟' : h < 48 ? h.toFixed(1) + ' 小时' : (h / 24).toFixed(1) + ' 天')

/**
 * 审计台 AI 现在排着的活：从 data/lean.json 按巡检的规则算出每一类待办，按快慢两条车道分组，
 * 空的类折叠成一行；再用 data/ai_usage.json 每条车道最近几轮的配额、用时、花费估算多久清完、要花多少额度。
 */
export default function AiTodoPanel({ ready = true }: { ready?: boolean }) {
  // lean.json 有一兆多：接近视口才加载，不拖慢首屏（同 RecentClaims）。
  const [ref, inView] = useInView<HTMLDivElement>('400px', ready)
  return <div ref={ref}>{inView ? <AiTodoBody /> : <Skeleton rows={4} height={56} />}</div>
}

function AiTodoBody() {
  const { data, loading, error, retry } = useData(['lean', 'ai_usage', 'proposals'], ['lean'])
  const lean = data.lean
  const m = useMemo(() => buildAiTodo(lean, data.ai_usage, data.proposals), [lean, data.ai_usage, data.proposals])
  const [open, setOpen] = useState<string | null>(null)

  if (loading && !lean) return <Skeleton rows={4} height={56} />
  if (error || !lean) return <ErrorBar onRetry={retry} />

  const max = Math.max(1, ...m.stages.map((s) => s.items.length))
  const [fast, slow] = m.lanes

  return (
    <div className="grid gap-[34px]">
      {m.authErrors.length > 0 && (
        <div
          role="alert"
          data-ai-auth-errors
          className="border-l-2 border-vermilion bg-surface-2 px-[16px] py-[12px] text-xs leading-5 text-ink"
        >
          <p className="font-medium text-vermilion">模型密钥异常（401 / 403，请维护者更新对应 GitHub Secret）</p>
          <ul className="mt-1 grid gap-0.5 text-dim">
            {m.authErrors.map((e) => (
              <li key={e.provider}>
                <span className="num text-ink">{e.provider}</span>：{e.error}（{bjTime(e.at)}）
              </li>
            ))}
          </ul>
        </div>
      )}
      <div className="grid grid-cols-2 gap-[21px] md:grid-cols-4">
        <Readout value={m.total.toLocaleString('en-US')} label="件活排着等 AI 做" tone="amber" />
        <Readout value={laneTime(fast)} label={laneHint(fast)} />
        <Readout value={laneTime(slow)} label={laneHint(slow)} />
        <Readout
          value={m.cost != null ? '约 ' + Math.round(m.cost) + ' 元' : '—'}
          label={m.remaining != null ? `清完要花的额度 · 剩余 ${Math.round(m.remaining)} 元` : '清完要花的额度'}
          tone={m.cost != null && m.remaining != null && m.cost > m.remaining ? 'vermilion' : 'default'}
        />
      </div>

      <div className="grid gap-[21px]">
        {m.lanes.map((lane) => (
          <LaneBlock key={lane.key} lane={lane} max={max} open={open} onToggle={(k) => setOpen(open === k ? null : k)} />
        ))}
      </div>

      <p className="text-xs leading-5 text-dim">
        两条车道各自巡检、互不等待；每条车道按上面的顺序做，各类各有每轮配额，新提交的先做（关卡和错误报告先到先做）。没做完的下一轮接着试，试满次数还没做完就不再试，记为「试满没做完」，要人来看。找反例时 AI 判断命题成立的也不再找，等人交 Lean 证明。
        {m.lastRound && <> 最近一轮巡检 <span className="num text-ink">{bjTime(m.lastRound)}</span>（北京时间）。</>}
      </p>
    </div>
  )
}

function laneTime(l: TodoLane): string {
  if (!l.rounds) return '已清空'
  return l.minutesPerRound != null ? hoursText((l.rounds * l.minutesPerRound) / 60) : l.rounds + ' 轮'
}

function laneHint(l: TodoLane): string {
  if (!l.rounds) return `${l.label}：没有待办`
  return `${l.label}：${l.total} 件，约 ${l.rounds} 轮清完${l.minutesPerRound != null ? `，每轮约 ${Math.round(l.minutesPerRound)} 分钟` : ''}`
}

function LaneBlock({ lane, max, open, onToggle }: { lane: TodoLane; max: number; open: string | null; onToggle: (k: string) => void }) {
  const busy = lane.stages.filter((s) => s.items.length > 0)
  const idle = lane.stages.filter((s) => s.items.length === 0)
  return (
    <section aria-label={lane.label} data-lane={lane.key}>
      <h3 className="flex flex-wrap items-baseline gap-x-2 border-b border-line pb-[8px]">
        <span className="font-serif text-base font-black text-ink">{lane.label}</span>
        <span className="text-xs text-dim">{lane.what}</span>
        <span className="num ml-auto text-xs text-dim">
          {lane.total ? <><b className="font-medium text-ink">{lane.total}</b> 件</> : '已清空'}
        </span>
      </h3>
      {busy.length > 0 && (
        <ol>
          {busy.map((s) => (
            <StageRow key={s.key} stage={s} max={max} open={open === s.key} onToggle={() => onToggle(s.key)} />
          ))}
        </ol>
      )}
      {idle.length > 0 && (
        <p className="py-[10px] text-xs leading-5 text-dim" data-idle>
          {busy.length ? '其余已清空：' : '都已清空：'}
          {idle.map((s, i) => (
            <span key={s.key}>
              {i > 0 && '、'}
              {s.label}
              {s.gaveUp > 0 && <>（试满没做完 <span className="num text-vermilion">{s.gaveUp}</span>）</>}
            </span>
          ))}
        </p>
      )}
    </section>
  )
}

function StageRow({ stage: s, max, open, onToggle }: { stage: TodoStage; max: number; open: boolean; onToggle: () => void }) {
  const count = s.items.length
  const id = 'ai-todo-' + s.key
  return (
    <li className="border-b border-line">
      <button
        type="button"
        onClick={onToggle}
        aria-expanded={open}
        aria-controls={id}
        className="grid w-full grid-cols-[1fr_auto] items-start gap-x-[13px] py-[13px] text-left hover:bg-surface-2/60"
      >
        <span className="min-w-0">
          <span className="flex flex-wrap items-baseline gap-x-2">
            <span className="text-[15px] text-ink">{s.label}</span>
            <span className="text-xs text-dim">{s.what}</span>
          </span>
          <span className="mt-2 block h-2 w-full bg-surface-2" aria-hidden>
            <span className="block h-full bg-amber" style={{ width: Math.max(1, (count / max) * 100) + '%' }} />
          </span>
          <span className="mt-1 block text-xs text-dim">
            每轮做 <span className="num text-ink">{s.limit}</span> 件
            {s.sub?.limit != null && <>（{s.sub.label} <span className="num text-ink">{s.sub.limit}</span> 件）</>}
            {' · '}约 <span className="num text-ink">{s.rounds}</span> 轮清完
            {s.sub && s.sub.count > 0 && <> · 其中{s.sub.label} <span className="num text-ink">{s.sub.count}</span> 件</>}
            {!!s.holds && <> · AI 认为成立 <span className="num text-ink">{s.holds}</span> 条（等人用 Lean 证明）</>}
            {s.gaveUp > 0 && <> · 试满没做完 <span className="num text-vermilion">{s.gaveUp}</span> 件</>}
          </span>
        </span>
        <span className="flex w-[4.5rem] items-center justify-end gap-1">
          <span className="num text-xl text-ink">{count}</span>
          <ChevronRight size={14} aria-hidden className={cx('text-dim transition-transform', open && 'rotate-90')} />
        </span>
      </button>
      {open && (
        <ul id={id} className="mb-[13px] grid gap-1 text-xs">
          {s.items.slice(0, SHOW).map((it) => (
            <li key={it.id} className="grid grid-cols-[auto_auto_1fr_auto] items-baseline gap-x-3">
              <span className="num text-ink">{it.id}</span>
              <a href={`https://arxiv.org/abs/${it.paper}`} target="_blank" rel="noreferrer" className="num link-quiet">{it.paper}</a>
              <span className="truncate text-dim" title={it.label}>
                {it.tag && <span className="mr-1.5 text-amber">{it.tag}</span>}
                {it.label}
              </span>
              <span className="text-dim">{it.user}</span>
            </li>
          ))}
          {count > SHOW && <li className="text-dim">……还有 {count - SHOW} 件</li>}
        </ul>
      )}
    </li>
  )
}
