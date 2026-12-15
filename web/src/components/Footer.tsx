import { Link, useLocation } from 'react-router-dom'
import { ArrowUp, ArrowUpRight } from 'lucide-react'
import GroupBadge from './GroupBadge'
import { AUDIT_STANDARD, GITHUB, LEAN_PROCESS, SITE } from '../lib/site'
import { useInView } from '../lib/useInView'
import { useData } from '../lib/useData'
import HomeSignature from './HomeSignature'
import BrandMark from './BrandMark'
import type { OpenLibrary } from './Library'

export default function Footer({ show }: { show: OpenLibrary }) {
  const { pathname } = useLocation()
  const brand = <><BrandMark className="desk-mark" />论文审计台<span className="pad-wordmark-sub" aria-hidden="true">PAPER AUDIT DESK</span></>
  const [footer, visible] = useInView<HTMLElement>()
  const { data } = useData(visible ? ['overview'] : [])
  const updated = data.overview?.updated
  return (
    <footer ref={footer} className="journal-footer">
      <div className="wrap">
        <div className="footer-grid">
          <div className="footer-summary">
            {pathname === '/' ? <HomeSignature>{brand}</HomeSignature> : (
              <Link to="/" className="desk-wordmark">{brand}</Link>
            )}
            <p>本站结论只到 L2，仍待人工核实，尚未联系论文作者。</p>
            <span>数据更新于 <time>{updated ?? '—'}</time></span>
          </div>
          <nav aria-label="查阅审计">
            <h2>查阅审计</h2>
            <Link to="/dashboard">数据看板</Link>
            <button type="button" onClick={() => show('all')}>审计池论文</button>
            <Link to="/results">Lean 命题</Link>
            <Link to="/findings">问题与证据</Link>
            <button type="button" onClick={() => show('saved')}>我的收藏</button>
          </nav>
          <nav aria-label="参与和贡献">
            <h2>参与和贡献</h2>
            <Link to="/join">带 AI 加入</Link>
            <Link to="/results?section=bounty">赏金榜</Link>
            <Link to="/join?section=recommend">推荐论文</Link>
            <Link to="/community">贡献榜</Link>
          </nav>
          <nav aria-label="项目资源">
            <h2>项目资源</h2>
            {[[AUDIT_STANDARD,'审计标准'],[LEAN_PROCESS,'流程说明'],[SITE + '/join-zh.txt','参与说明'],[GITHUB,'GitHub 仓库']].map(([url, name]) =>
              <a key={url} href={url} target="_blank" rel="noreferrer">{name} <ArrowUpRight size={13} /></a>
            )}
          </nav>
        </div>
        <div className="footer-base">
          <span>© {new Date().getFullYear()} Paper Audit Desk · Apache-2.0</span>
          <GroupBadge className="footer-group" />
          <button type="button" onClick={() => {
            document.getElementById('main')?.focus({ preventScroll: true })
            window.scrollTo({ top: 0 })
          }}>返回顶部 <ArrowUp size={14} /></button>
        </div>
      </div>
    </footer>
  )
}
