import { ChartNoAxesCombined } from 'lucide-react'
import { Link, Navigate, useLocation, useOutletContext } from 'react-router-dom'
import { AuditCover, AuditJourney, AuditMethod, AuditPurpose } from '../components/AuditIntroduction'
import ErrorBar from '../components/ErrorBar'
import type { OpenLibrary } from '../components/Library'
import ProgressCount from '../components/ProgressCount'
import { useProgressOverview } from '../lib/useProgressOverview'
import UpdateTime from '../components/UpdateTime'
import { num } from '../lib/format'
import { legacyDashboard } from '../lib/router'
import { earlyPapers, problemStages } from '../lib/stats'
import { useData } from '../lib/useData'
import '../styles/home-summary.css'

export default function Home() {
  const { search, hash } = useLocation()
  const target = legacyDashboard(search, hash)
  if (target) return <Navigate replace to={target} />
  return (
    <div className="overview home-page">
      <AuditCover />
      <div className="wrap">
        <AuditPurpose />
        <AuditMethod />
        <AuditJourney />
        <ProgressSummary />
      </div>
    </div>
  )
}

function ProgressSummary() {
  const showLibrary = useOutletContext<OpenLibrary>()
  const { data, loading, error, retry } = useData(['overview', 'findings'], ['overview', 'findings'])
  const { overview, sync } = useProgressOverview(data.overview)
  const published = problemStages(overview, earlyPapers(data.findings)).published
  const value = (count: number) => overview && data.findings ? <ProgressCount target={count} /> : '—'
  return (
    <section id="progress" className="home-summary" tabIndex={-1} aria-labelledby="progress-title" aria-busy={loading}>
      <div className="summary-heading">
        <h2 id="progress-title">审计进展</h2>
        <UpdateTime updated={overview?.updated} sync={sync} />
      </div>
      {error ? <ErrorBar onRetry={retry} /> : (
        <div className="summary-figures">
          <button type="button" aria-haspopup="dialog" onClick={() => showLibrary('audited')}>
            <strong>{value(overview?.audited?.length ?? 0)}</strong>
            <span>已审论文</span>
          </button>
          <Link to="/results?section=lean">
            <strong>{value(num(overview?.statements))}</strong>
            <span>已审核的 Lean 命题</span>
          </Link>
          <Link to="/findings?stage=published">
            <strong>{value(published)}</strong>
            <span>已公示问题论文</span>
          </Link>
        </div>
      )}
      <Link to="/dashboard" className="summary-dashboard">
        <ChartNoAxesCombined size={19} aria-hidden="true" />
        查看数据看板
      </Link>
    </section>
  )
}
