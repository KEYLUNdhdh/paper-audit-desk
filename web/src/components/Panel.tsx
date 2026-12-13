import type { ReactNode } from 'react'
import { SearchX } from 'lucide-react'
import { useInView } from '../lib/useInView'

type PanelProps = {
  id: string
  title: string
  actions?: ReactNode
  children: ReactNode
  footer?: ReactNode
  className?: string
}

/** A panel scales to its grid cell, including inside the standalone component viewer. */
export function Panel({ id, title, actions, children, footer, className = '' }: PanelProps) {
  const [ref, visible] = useInView<HTMLElement>('0px')
  return (
    <section ref={ref} data-arrived={visible || undefined} className={'desk-panel ' + className} id={id} aria-labelledby={id + '-title'}>
      <header className="panel-title">
        <h2 id={id + '-title'}>{title}</h2>
        {actions}
      </header>
      <div className="panel-content">{children}</div>
      {footer && <div className="panel-foot">{footer}</div>}
    </section>
  )
}

export function NoMatch({ message, reset }: { message: string; reset: () => void }) {
  return (
    <div className="no-match">
      <SearchX aria-hidden size={22} />
      <p role="status">{message}</p>
      <button type="button" onClick={reset}>清除筛选</button>
    </div>
  )
}
