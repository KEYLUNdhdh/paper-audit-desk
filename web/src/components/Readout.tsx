import { ArrowUpRight } from 'lucide-react'
import { Link } from 'react-router-dom'
import { fmtInt } from '../lib/format'
import { useInView } from '../lib/useInView'
import { cx } from '../lib/cx'

export default function Readout({
  value,
  count,
  label,
  icon,
  action,
  tone = 'default',
  className = '',
}: {
  value?: React.ReactNode
  count?: number
  label: string
  icon?: React.ReactNode
  action?: { name: string; target: string | (() => void) }
  tone?: 'default' | 'vermilion' | 'mineral' | 'amber'
  className?: string
}) {
  const color =
    tone === 'vermilion' ? 'text-vermilion' : tone === 'mineral' ? 'text-mineral' : tone === 'amber' ? 'text-amber' : 'text-ink'
  const classes = cx('readout', className)
  const body = <>
    <span className={cx('readout-value', color)}>
      {count === undefined ? value : <Reading target={count} />}
    </span>
    <span className="readout-label mt-2 text-xs leading-5 text-dim">
      {icon}{label}{!icon && action && <ArrowUpRight size={16} aria-hidden="true" />}
    </span>
  </>
  if (!action) return <div className={classes}>{body}</div>
  return typeof action.target === 'string' ? (
    <Link className={classes} to={action.target} title={action.name}>{body}</Link>
  ) : (
    <button type="button" className={classes} onClick={action.target} title={action.name} aria-haspopup="dialog">{body}</button>
  )
}

// Only the presentation moves. The value stays exact while the chart enters.
export function Reading({ target }: { target: number }) {
  const [ref, visible] = useInView<HTMLSpanElement>('0px')
  return <span className="reading" ref={ref} data-arrived={visible || undefined}>{fmtInt(target)}</span>
}
