import { useId, useState, type ReactNode } from 'react'
import { ChevronDown } from 'lucide-react'
import { fmtInt } from '../lib/format'

// The ornament belongs to the real rank, even when a search leaves one row.
function RankNumber({ rank }: { rank: number }) {
  return (
    <span className="rank-position" data-place={rank}>
      <span className="sr-only">第</span>{rank}<span className="sr-only">名</span>
      {rank <= 3 && (
        <svg viewBox="0 0 44 36" fill="currentColor" aria-hidden="true">
          {[false, true].map(right => (
            <g key={String(right)} transform={right ? 'translate(44 0) scale(-1 1)' : undefined}>
              <path d="M19 32Q1 26 8 10" fill="none" stroke="currentColor" strokeWidth="1.1" strokeLinecap="round" />
              <path d="M7 13Q7 7 13 5Q12 10 7 13M6 19Q1 16 3 10Q7 14 6 19M6 20Q6 15 11 13Q10 18 6 20
                       M9 26Q3 25 2 19Q7 21 9 26M10 27Q6 23 10 19Q12 24 10 27M16 31Q10 33 6 28Q12 27 16 31
                       M16 31Q11 29 13 24Q17 27 16 31" />
            </g>
          ))}
        </svg>
      )}
    </span>
  )
}

// Keep profile links independent. Entries without links can use the whole row as a button.
export default function RankRow({
  rank, identity, label, points, period = '', summary, children, linked = false,
}: {
  rank: number
  identity: ReactNode
  label: string
  points: number
  period?: string
  summary?: ReactNode
  children: ReactNode
  linked?: boolean
}) {
  const [expanded, setExpanded] = useState(false)
  const detailId = useId()
  const toggle = {
    type: 'button' as const,
    'aria-expanded': expanded,
    'aria-controls': detailId,
    'aria-label': `${linked ? '' : '第 ' + rank + ' 名，'}${label}，${period}得分 ${fmtInt(points)} 分，得分明细`,
    onClick: () => setExpanded(open => !open),
  }
  const name = (
    <>
      <RankNumber rank={rank} />
      <span className="leader-name">{identity}</span>
    </>
  )
  const score = (
    <>
      <span className="rank-points" key={period}><b>{fmtInt(points)}</b> 分</span>
      <span className="rank-toggle-label">得分明细</span>
      <ChevronDown size={17} strokeWidth={1.7} aria-hidden="true" />
    </>
  )
  return (
    <>
      {linked ? (
        <div className="leader-main">
          {name}
          <button className="rank-toggle" {...toggle}>{score}</button>
        </div>
      ) : (
        <button className="leader-main" {...toggle}>
          {name}
          <span className="rank-toggle">{score}</span>
        </button>
      )}
      <div id={detailId} className="rank-detail" inert={!expanded}>
        <div>
          <div className="rank-body">
            <div className="rank-comparison">
              <strong>得分明细</strong>
              {summary}
            </div>
            {children}
          </div>
        </div>
      </div>
    </>
  )
}
