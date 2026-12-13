import { useSelectionRail } from '../lib/useSelectionRail'
import { useMemo, useState } from 'react'
import { Link } from 'react-router-dom'
import { ArrowUpRight } from 'lucide-react'
import { Panel } from './Panel'
import ErrorBar from './ErrorBar'
import Skeleton from './Skeleton'
import { useData } from '../lib/useData'
import { useVisitedPanel } from '../lib/useVisit'
import { useInView } from '../lib/useInView'
import { fmtInt } from '../lib/format'
import { submissionHours, type SubmissionWindow } from '../lib/submissionHours'

export default function SubmissionPulse({ updated }: { updated?: string }) {
  const [ref, visible] = useInView<HTMLDivElement>('360px', !!updated)
  const mounted = useVisitedPanel('pulse', visible)
  return (
    <div ref={ref} id="trend" className="pulse-slot" data-contents-anchor="" tabIndex={-1} role="group" aria-label="提交趋势">
      {mounted && updated ? <Pulse updated={updated} /> : updated ? <Skeleton rows={1} height={268} /> : null}
    </div>
  )
}

function Pulse({ updated }: { updated: string }) {
  const { data, loading, error, retry } = useData(['lean'], ['lean'])
  const [hours, setHours] = useState<SubmissionWindow>(24)
  const rail = useSelectionRail(hours)
  const [review, setReview] = useState(false)
  const [people, setPeople] = useState(false)
  const [chosen, setChosen] = useState<number | null>(null)
  const bins = useMemo(() => submissionHours(Object.values(data.lean?.forms || {}), updated, hours, people), [data.lean, hours, updated, people])
  if (error) return <ErrorBar onRetry={retry} />
  if (loading && !data.lean) return <Skeleton rows={1} height={268} />
  if (!bins.length) return null
  const counts = bins.map(b => b.entries.length)
  const total = counts.reduce((sum, n) => sum + n, 0)
  const peak = Math.max(...counts, 1)
  const index = chosen ?? bins.length - 1
  const bin = bins[index]
  const sample = bin.entries[0]
  const label = bin.day + ' ' + bin.hour + ' 时 · ' + counts[index] + ' 份'

  return (
    <Panel id="submissions" title="提交趋势"
      actions={<div role="group" className="panel-switch" ref={rail} aria-label="统计时段">
        {([12, 24, 36] as const).map(n => (
          <button type="button" key={n} aria-pressed={hours === n} onClick={() => { setHours(n); setChosen(null); setReview(false) }}>{n}h</button>
        ))}
      </div>}
      footer={<>
        <span>北京时间 · 截至 {updated.slice(5)}</span>
        {sample ? <Link to={'/results?q=' + encodeURIComponent(sample.id)}>{sample.id} <ArrowUpRight size={14} /></Link>
          : <Link to="/results">全部记录 <ArrowUpRight size={14} /></Link>}
      </>}>
      <div className="pulse-data">
        <strong key={total}>{fmtInt(total)} <small>份</small></strong>
        <label><input type="checkbox" checked={people} onChange={e => { setPeople(e.target.checked); setReview(false) }} />只看参与者</label>
      </div>
      <div className="pulse-plot">
        {/* Adapted from shadcn/ui Contribution History. See web/public/SHADCN-LICENSE.md. */}
        <div className="pulse-bars flex h-full w-full items-end" aria-hidden="true" key={hours}>
          {bins.map((hour, i) => (
            <div key={hour.day + hour.hour} className="pulse-bin flex h-full flex-1 flex-col justify-end">
              <div
                className="pulse-column"
                data-selected={i === index}
                style={{ height: counts[i] / peak * 100 + '%', animationDelay: i * 9 + 'ms' }}
              />
            </div>
          ))}
        </div>
        {review && (
          <span aria-hidden="true" className="pulse-value" style={{
            left:'clamp(28px, ' + (index + .5) * 100 / bins.length + '%, 100% - 28px)',
            bottom:'calc(' + counts[index] / peak * 100 + '% + 6px)',
          }}>{counts[index]} 份</span>
        )}
        <input type="range" min={0} max={bins.length - 1} value={index} aria-label="逐小时查看提交量"
          aria-valuetext={label} onChange={e => { setChosen(Number(e.target.value)); setReview(true) }}
          onPointerLeave={() => setReview(false)} onBlur={() => setReview(false)}
          onPointerDown={() => setReview(true)}
          onKeyDown={e => { if (e.key === 'Escape') setReview(false) }}
          onPointerMove={e => {
            if (e.pointerType !== 'mouse') return
            setReview(true)
            const r = e.currentTarget.getBoundingClientRect()
            const col = Math.floor((e.clientX - r.left) / r.width * bins.length)
            setChosen(Math.min(bins.length - 1, Math.max(0, col)))
          }} />
      </div>
      <div className="pulse-labels">
        <span>{bins[0].hour}:00</span>
        <span>{label}</span>
        <span>{bins.at(-1)?.hour}:00</span>
      </div>
    </Panel>
  )
}
