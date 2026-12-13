import { useState } from 'react'
import { ArrowDown, ArrowUp } from 'lucide-react'
import { fmtInt, pct } from '../lib/format'
import { Reading } from './Readout'

interface Stage { id: string; name: string; count: number }

// Return to the exact segment that opened this section, including for keyboard users.
export function StageReturn({ stage }: { stage: Stage }) {
  if (!stage.count) return null
  return (
    <button className="stage-return" type="button" title="返回问题分布" aria-label={'返回问题分布，' + stage.name}
      onClick={() => {
        const button = document.getElementById('stage-key-' + stage.id)
        button?.focus({ preventScroll: true })
        button?.closest('figure')?.scrollIntoView({ block: 'center' })
      }}>
      <ArrowUp size={17} aria-hidden="true" />
    </button>
  )
}

function goToStage(id: string) {
  const section = document.getElementById(id)
  section?.focus({ preventScroll: true })
  section?.scrollIntoView({ block: 'start' })
}

export default function ReviewRing({ stages }: { stages: Stage[] }) {
  const [active, setActive] = useState<number | null>(null)
  const total = stages.reduce((n, s) => n + s.count, 0)
  const selected = active === null ? null : stages[active]
  const segments = stages.map(({ count }, i) => {
    const start = stages.slice(0, i).reduce((n, s) => n + s.count, 0)
    const ratio = count / (total || 1)
    const gap = ratio === 1 ? 0 : Math.min(.009, ratio * .1)
    return { arc: ratio - gap, offset: start / (total || 1) + gap / 2 }
  })

  return (
    <figure className="review-figure">
      <div className="review-plot">
        <div className="review-ring">
          <svg viewBox="0 0 200 200" aria-hidden="true">
            <g transform="rotate(-90 100 100)" fill="none" strokeWidth="20">
              <circle cx="100" cy="100" r="87" stroke="var(--surface-2)" />
              {segments.map(({ arc, offset }, i) => arc > 0 && (
                <circle key={stages[i].id} cx="100" cy="100" r="87" pathLength="1"
                  strokeDasharray={arc + ' 1'} strokeDashoffset={-offset}
                  stroke={'var(--stage-' + i + ')'} data-active={active === i || undefined} opacity={selected && active !== i ? .28 : 1}
                  onPointerEnter={() => setActive(i)} onPointerLeave={() => setActive(null)}
                  onClick={() => goToStage(stages[i].id)}
                />
              ))}
            </g>
          </svg>
          <div className="ring-total" aria-hidden="true">
            <strong key={total} hidden={!!selected}><Reading target={total} /></strong>
            {selected && <strong key={selected.id}>{fmtInt(selected.count)}</strong>}
            <span>{selected ? selected.name + ' · ' + pct(selected.count, total) : '篇论文'}</span>
          </div>
        </div>
        <div className="review-key">
          {stages.map(({ id, name, count }, i) => (
            <button key={id} id={'stage-key-' + id} type="button" disabled={!count} aria-controls={count ? id : undefined}
              aria-label={name + ' ' + count + ' 篇，占 ' + pct(count, total)}
              data-active={active === i} onClick={() => goToStage(id)}
              onFocus={() => setActive(i)} onBlur={() => setActive(null)}
              onPointerEnter={() => setActive(i)} onPointerLeave={() => setActive(null)}>
              <i style={{ background: 'var(--stage-' + i + ')' }} />
              <span>{name}<small>{pct(count, total)}</small></span>
              <b>{fmtInt(count)}</b>
              <ArrowDown size={15} aria-hidden="true" />
            </button>
          ))}
        </div>
      </div>
      <figcaption className="plot-caption" role="status">{total ? <>共 {fmtInt(total)} 篇，选择阶段查看对应论文。</> : '这个范围内还没有问题记录。'}</figcaption>
    </figure>
  )
}
