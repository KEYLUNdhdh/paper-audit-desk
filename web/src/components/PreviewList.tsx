import { useVisitState } from '../lib/useVisit'
import { useId, useRef, type ReactNode } from 'react'
import { ChevronDown } from 'lucide-react'

// Preserve the source order and stable link targets. Only reveal
// additional entries on request so the next section stays within reach.
export default function PreviewList({ children, className, unit, label }: {
  children: ReactNode[]
  className: string
  unit: string
  label: string
}) {
  const [expanded, setExpanded] = useVisitState('preview:' + label, false)
  const id = useId()
  const list = useRef<HTMLUListElement>(null)
  const more = children.length > 4
  return (
    <>
      <ul ref={list} id={id} className={className} data-preview={expanded ? 'all' : 'short'}
        aria-label={label} aria-live="polite">
        {children}
      </ul>
      {more && (
        <button type="button" className="list-more" aria-controls={id} aria-expanded={expanded}
          onClick={event => {
            const button = event.currentTarget
            const before = button.getBoundingClientRect().top
            setExpanded(!expanded)
            requestAnimationFrame(() => {
              if (!list.current) return
              if (!expanded) {
                list.current.children[4]?.querySelector<HTMLElement>('a,button')?.focus({ preventScroll: true })
              } else {
                // Keep the toggle under the user's finger even near the footer.
                window.scrollBy({ top: button.getBoundingClientRect().top - before, behavior: 'instant' })
              }
            })
          }}>
          {expanded ? '收起' + label : '查看全部 ' + children.length + ' ' + unit}
          <ChevronDown aria-hidden="true" size={16} />
        </button>
      )}
    </>
  )
}
