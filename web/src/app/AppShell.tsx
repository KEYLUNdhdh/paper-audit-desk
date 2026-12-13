import { usePagePosition } from '../lib/useVisit'
import { useDefaultUser } from '../lib/useDefaultUser'
import Avatar from '../components/Avatar'
import { useEffect, useState, ViewTransition } from 'react'
import { Link, NavLink, Outlet, useLocation } from 'react-router-dom'
import { Moon, Sun, UserRound } from 'lucide-react'
import { useTheme } from '../lib/useTheme'
import Library, { LibraryTrigger, type LibraryScope, type OpenLibrary } from '../components/Library'
import BrandMark from '../components/BrandMark'
import { NextChapter } from '../components/Chapter'
import Footer from '../components/Footer'
import Contents from '../components/Contents'
import QuickMenu, { NAV } from '../components/QuickMenu'
import ThemePanel from '../components/ThemePanel'
import ScrollProgress from '../components/ScrollProgress'
import { applySeo } from '../lib/seo'

export default function AppShell() {
  const me = useDefaultUser()
  const { theme, toggle, select } = useTheme()
  const location = useLocation()
  const [library, setLibrary] = useState<{ scope: LibraryScope; topic?: string } | null>(null)
  const show: OpenLibrary = (scope, topic) => setLibrary({ scope, topic })
  useEffect(() => { setLibrary(null) }, [location.key])

  // Only a change of chapter should replace the page. Search parameters,
  // table filters and drawers stay in place, including during history traversal.
  const { pathname } = location
  const [page, setPage] = useState({ pathname, direction: '' })
  if (page.pathname !== pathname) {
    const order = (path: string) => path === '/user' ? NAV.length : NAV.findIndex(item => item.to === path)
    const backwards = order(pathname) < order(page.pathname)
    setPage({ pathname, direction: backwards ? 'back' : 'forward' })
  }

  usePagePosition()
  useEffect(() => {
    applySeo(location.pathname)
  }, [location.pathname])

  return (
    <div className="desk-shell flex min-h-dvh flex-col">
      <a
        className="skip-link"
        href="#main"
        onClick={(event) => {
          // HashRouter 会把 #main 当成路由 /main（直接 404）：页内跳转自己来，不动 hash。
          event.preventDefault()
          const main = document.getElementById('main')
          main?.scrollIntoView({ block: 'start' })
          main?.focus({ preventScroll: true })
        }}
      >
        跳到主内容
      </a>
      <header className="desk-band sticky top-0 z-40">
        <div className="wrap global-bar">
          <Link to="/" className="desk-wordmark" onClick={() => window.scrollTo(0, 0)}>
            <BrandMark className="desk-mark" />论文审计台
          </Link>
          <QuickMenu show={show} />
          <LibraryTrigger show={show} />
          <div className="desk-tools">
            <button type="button" className="tool-btn theme-toggle" onClick={toggle} aria-label={theme === 'dark' ? '切换到亮色' : '切换到深色'}
              title={theme === 'dark' ? '切换到亮色' : '切换到深色'} aria-pressed={theme === 'dark'}>
              {theme === 'dark' ? <Sun size={18} /> : <Moon size={18} />}
            </button>
            <ThemePanel theme={theme} select={select} />
            <Contents key={location.pathname} path={location.pathname}>目录</Contents>
            <NavLink to="/user" className="user-tool" aria-label="我的" title="个人得分和正在领的论文">
              {me ? <Avatar user={me} size={24} /> : <UserRound size={16} />}
              <span>我的审计</span>
            </NavLink>
          </div>
        </div>
        <ScrollProgress />
      </header>

      <main id="main" tabIndex={-1} className="flex-1 focus:outline-none focus-visible:outline-none">
        <ViewTransition key={pathname} enter="chapter-in" exit="chapter-out" update="none">
          <div className={page.direction ? 'route-enter' : undefined} data-flow={page.direction}>
            <Outlet context={show} />
            <NextChapter />
          </div>
        </ViewTransition>
      </main>
      <Footer show={show} />
      {library && <Library {...library} onClosed={() => setLibrary(null)} />}
    </div>
  )
}
