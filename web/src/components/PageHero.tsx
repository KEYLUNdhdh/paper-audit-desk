import { useLocation, useNavigationType } from 'react-router-dom'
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
  const { pathname, state } = useLocation()
  const shared = useNavigationType() === 'PUSH' && state?.fromChapter === true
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
          <ChapterMark path={pathname} shared={shared} />
          <h1 className="headline-line"><span>{title}</span></h1>
          {visual && summary}
        </div>
        {visual ?? summary}
      </div>
    </section>
  )
}
