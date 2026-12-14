import { useState } from 'react'
import { Link } from 'react-router-dom'
import { ChevronRight } from 'lucide-react'
import { fmtInt, pct } from '../lib/format'
import type { ProblemStages } from '../lib/stats'

const phases = [
  ['published', '已公示'],
  ['pending', '等 AI 复核'],
] as const

export default function IssueTracker({ stages, misprints }: { stages: ProblemStages; misprints: number }) {
  const total = stages.total
  const [active, setActive] = useState<string | null>(null)

  return (
    <section className="stage-link" aria-labelledby="tracker-title">
      <div className="tracker-header">
        <h2 id="tracker-title">全站问题 <b>{fmtInt(total)}</b></h2>
        <Link to="/findings">全部证据 <ChevronRight size={15} /></Link>
      </div>
      <div className="phase-strip" aria-hidden="true">
        {phases.map(([key]) => stages[key] > 0 && (
          <span key={key} data-phase={key} data-active={active === key || undefined} style={{ flex: stages[key] }} />
        ))}
      </div>
      <div className="tracker-rows">
        {phases.map(([key, name]) => (
          <Link key={key} data-phase={key} to={'/findings?stage=' + key}
            onPointerEnter={() => setActive(key)} onPointerLeave={() => setActive(null)}
            onFocus={() => setActive(key)} onBlur={() => setActive(null)}>
            <i aria-hidden="true" />
            <span>{name}</span><b>{fmtInt(stages[key])}</b>
            <span>{pct(stages[key], total)}</span><ChevronRight size={15} aria-hidden="true" />
          </Link>
        ))}
      </div>
      {stages.early > 0 && <p>含早期结果 <Link className="link-quiet" to="/findings?stage=early"><b>{fmtInt(stages.early)}</b> 篇</Link></p>}
      {misprints > 0 && <p>另有 <Link className="link-quiet" to="/findings?stage=misprints"><b>{fmtInt(misprints)}</b> 篇只有笔误或轻微问题</Link>，未计入总数</p>}
    </section>
  )
}
