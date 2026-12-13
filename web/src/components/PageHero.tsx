import { useLocation } from 'react-router-dom'
import { ChapterMark } from './Chapter'

export default function PageHero({
  title,
  lede,
  actions,
  visual,
}: {
  title: React.ReactNode
  lede: React.ReactNode
  actions?: React.ReactNode
  visual?: React.ReactNode
}) {
  const { pathname } = useLocation()
  const summary = (
    <div className="intro-summary">
      <p>{lede}</p>
      {actions && <div className="hero-actions">{actions}</div>}
    </div>
  )

  return (
    <section className="wrap">
      <div className={'page-intro' + (visual ? ' with-figure' : '')}>
        <div className="chapter-heading">
          <ChapterMark path={pathname} />
          <h1 className="headline-line"><span>{title}</span></h1>
          {visual && summary}
        </div>
        {visual ?? summary}
      </div>
    </section>
  )
}
