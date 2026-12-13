import { useInView } from '../lib/useInView'
import { cx } from '../lib/cx'

export default function Section({
  id,
  title,
  number,
  hint,
  actions,
  children,
  className = '',
}: {
  id?: string
  title: React.ReactNode
  number?: string
  hint?: React.ReactNode
  actions?: React.ReactNode
  children: React.ReactNode
  className?: string
}) {
  const [ref, visible] = useInView<HTMLElement>('0px 0px -5%')
  return (
    <section ref={ref} id={id} className={cx('desk-section py-10 md:py-16', visible && 'is-in', className)} aria-labelledby={id ? id + '-title' : undefined}>
      <div className="section-head mb-6 flex flex-wrap items-baseline justify-between gap-x-8 gap-y-2 border-b border-line pb-4">
        <div className="min-w-0">
          <h2 id={id ? id + '-title' : undefined} className="display text-2xl md:text-3xl">
            {number && <span className="section-number" aria-hidden="true">{number}</span>}{title}
          </h2>
        </div>
        <div className="flex flex-wrap items-baseline gap-x-4 gap-y-1 text-pretty text-xs text-dim">
          {hint != null && <span className="min-w-0">{hint}</span>}
          {actions != null && <span className="ml-auto flex flex-wrap items-center gap-3 text-base">{actions}</span>}
        </div>
      </div>
      {children}
    </section>
  )
}
