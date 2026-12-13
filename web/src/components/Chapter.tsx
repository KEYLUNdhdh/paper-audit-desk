import { useState, ViewTransition } from 'react'
import { ArrowUpRight } from 'lucide-react'
import { Link, useLocation } from 'react-router-dom'

// Each destination has a paper illustration, reused on the preceding page.
function Imprint({ path }: { path: string }) {
  switch (path) {
    case '/join':
      return <>
        <path className="wash" d="M8 37 86 9 65 67 44 51 30 65 28 45Z" />
        <path className="paper" d="M8 37 86 9 28 45Z" />
        <path className="solid" d="M28 45 86 9 39 48 30 65Z" />
        <path className="paper" d="M39 48 86 9 65 67Z" />
        <path className="pen" d="M9 54l9-4M14 66l6-5" />
      </>
    case '/findings':
      return <>
        <path className="wash" d="M12 17 57 7 72 54 27 67Z" />
        <path className="paper" d="M23 8H57L69 20V62H23Z" />
        <path className="wash" d="M57 8V20H69" />
        <path className="pen" d="M31 21h14M31 30h25M31 39h12M31 48h9" />
        <g className="accent">
          <path strokeWidth="7" d="m68 49 15 15" />
          <circle className="wash" cx="59" cy="39" r="16" strokeWidth="3.5" />
          <path className="pen" d="m52 39 5 5 10-11" strokeWidth="3"/>
        </g>
      </>
    case '/results':
      return <>
        <path className="solid" d="M5 21Q23 16 48 27Q70 16 91 21V62Q68 57 48 68Q28 57 5 62Z" />
        <path className="wash" d="M10 15Q26 11 48 24Q68 11 86 15V56Q67 53 48 65Q28 53 10 56Z" />
        <path className="paper" d="M16 8Q34 8 48 21Q62 8 80 8V49Q63 49 48 62Q33 49 16 49ZM48 21V62" />
        <path className="pen" d="M23 21q8 1 17 7M23 29q8 1 17 7M23 37l8 3M56 28q8-6 17-7M56 36q8-6 17-7M56 44l8-4" />
      </>
    case '/community':
      return <>
        <path className="solid" d="m34 39-12 25 12-3 6 8 10-25m11-4 13 24-12-3-6 8-9-25"/>
        <circle className="wash" cx="48" cy="29" r="24"/>
        <circle className="paper" cx="48" cy="29" r="18"/>
        <path className="solid" d="m48 17 3.5 7.5 8.5 1-6.2 6 1.4 8.2L48 36l-7.2 3.7 1.4-8.2-6.2-6 8.5-1Z" />
        <path className="pen" d="M16 21l-7-3M15 31H5m12 9-7 4M80 21l7-3M81 31h10M79 40l7 4" />
      </>
    case '/user':
      return <>
        <rect className="wash" x="12" y="15" width="66" height="46" rx="5" transform="rotate(-12 44 38)" />
        <rect className="paper" x="16" y="17" width="68" height="47" rx="5" />
        <rect className="solid" x="42" y="8" width="16" height="14" rx="4" />
        <circle className="wash" cx="36" cy="36" r="7"/>
        <path className="solid" d="M24 55q1-9 12-9t12 9Z" />
        <path className="pen" d="M55 33h20M55 41h20M55 49h10" />
      </>
    default: return null
  }
}

// Ordinary navigation has no snapshot boundary. Only a click on the
// illustrated link pairs its mark with the destination's heading.
export function ChapterMark({ path, shared }: { path: string; shared: boolean }) {
  const mark = (
    <svg className="chapter-mark" viewBox="0 0 96 76" fill="none" stroke="currentColor"
      strokeWidth="2" strokeLinejoin="round" strokeLinecap="round" aria-hidden="true">
      <Imprint path={path} />
    </svg>
  )
  if (!shared) return mark
  return (
    <ViewTransition name={'imprint-' + path.slice(1)} enter="none" exit="none" update="none" share="carry-mark">
      {mark}
    </ViewTransition>
  )
}

const onward: Record<string, [string, string, string]> = {
  '/join': ['/results', '看看已提交的论文', '对照原文，读一条完整的 Lean 命题。'],
  '/findings': ['/results?filter=done', '回到论文原文', '核对已公示问题对应的命题与反例。'],
  '/results': ['/findings', '查看问题与证据', '从发现反例到公示，跟踪每篇论文的复核进度。'],
  '/community': ['/join', '和大家一起审计', '选一个研究方向，带上你的 AI 领取论文。'],
  '/user': ['/community', '认识其他参与者', '查看贡献排名，了解大家在审计哪些论文。'],
}

export function NextChapter() {
  // Match imprints only when following the link, never when navigating
  // from a header with the link far below the viewport.
  const [turning, setTurning] = useState(false)
  const item = onward[useLocation().pathname]
  if (!item) return null
  const [href, title, note] = item
  return (
    <div className="wrap next-chapter">
      <Link to={href} state={{ fromChapter: true }} onClick={e => {
        if (!e.metaKey && !e.ctrlKey && !e.altKey && !e.shiftKey) setTurning(true)
      }}>
        <ChapterMark path={href.split('?')[0]} shared={turning} />
        <span><strong>{title}</strong><span>{note}</span></span>
        <span className="turn-arrow"><ArrowUpRight size={26} aria-hidden="true" /></span>
      </Link>
    </div>
  )
}
