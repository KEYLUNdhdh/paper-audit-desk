import { useState } from 'react'
import { Link } from 'react-router-dom'
import { ArrowLeft, ArrowRight, FileText } from 'lucide-react'
import { directionName } from '../lib/bounty'
import { fmtInt } from '../lib/format'
import type { Claim, Direction, Task } from '../lib/types'
import { useVisitState } from '../lib/useVisit'
import { usePaperDrag } from '../lib/usePaperDrag'
import ClaimDrawer from './ClaimDrawer'
import PaperLink from './PaperLink'

type Props = {
  tasks: Task[]
  available: number[]
  claims: Record<string, Claim>
  directions: Direction[]
}

// Reuse the open bucket of the filtered matrix. Turning a page never claims a task.
export default function PaperDeck({ tasks, available, claims, directions }: Props) {
  const [index, setIndex] = useVisitState('paper-index', 0)
  const [page, setPage] = useState({ previous: -1, direction: 1 })
  const [selected, select] = useState<Task | null>(null)
  const n = available.length
  const current = n ? index % n : 0
  function turn(direction: -1 | 1) {
    if (n < 2) return
    const reduced = window.matchMedia('(prefers-reduced-motion: reduce)').matches
    setPage({ previous: reduced ? -1 : current, direction })
    setIndex((current + direction + n) % n)
  }
  const drag = usePaperDrag(turn)
  if (!n) return null

  function face(index: number, leaving = false) {
    const paper = tasks[available[index]]
    if (!paper) return null
    return (
      <article key={leaving ? paper.id : 'current'} className={leaving ? 'deck-page leaving' : 'deck-page'}
        inert={leaving} aria-hidden={leaving || undefined}
        onAnimationEnd={leaving ? event => {
          if (event.target === event.currentTarget) setPage(last => last.previous === index ? { ...last, previous: -1 } : last)
        } : undefined}>
        <div className="deck-meta">
          <span><FileText size={17} aria-hidden="true" />{directionName(directions, paper.topic) || '数学论文'}</span>
          <span>{paper.year}</span>
        </div>
        <h3><PaperLink id={paper.id} title={paper.title} marker /></h3>
        <div className="deck-id">arXiv {paper.id}</div>
      </article>
    )
  }

  return (
    <section className="paper-finale" id="next-paper" aria-labelledby="deck-title" tabIndex={-1}>
      <div className="deck-invite">
        <p>{fmtInt(n)} 篇可领取</p>
        <h2 id="deck-title">下一篇，<br />一起验证。</h2>
        <Link to="/join">了解如何参与 <ArrowRight size={16} aria-hidden="true" /></Link>
      </div>
      <div className="deck-browser"
        onKeyDown={event => {
          if (event.altKey || event.ctrlKey || event.metaKey) return
          if (event.key !== 'ArrowLeft' && event.key !== 'ArrowRight') return
          event.preventDefault()
          turn(event.key === 'ArrowLeft' ? -1 : 1)
        }}>
        <div className="deck-surface" data-direction={page.direction} {...drag}>
          <div className="deck-pile">
            {page.previous >= 0 && page.previous !== current && face(page.previous, true)}
            <div aria-live="polite" aria-atomic="true">{face(current)}</div>
          </div>
        </div>
        <div className="deck-controls">
          <button type="button" disabled={n < 2} onClick={() => turn(-1)} aria-label="上一篇可领取论文"><ArrowLeft size={18} /></button>
          <button type="button" disabled={n < 2} onClick={() => turn(1)} aria-label="下一篇可领取论文"><ArrowRight size={18} /></button>
          <button className="get-instructions" type="button" aria-haspopup="dialog" onClick={() => select(tasks[available[current]])}>
            查看领题指令 <ArrowRight size={16} aria-hidden="true" />
          </button>
        </div>
      </div>
      <ClaimDrawer task={selected} claims={claims} directions={directions} onClose={() => select(null)} />
    </section>
  )
}
