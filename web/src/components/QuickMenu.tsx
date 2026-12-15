import { useEffect, useLayoutEffect, useRef, useState, useSyncExternalStore, type ReactNode } from 'react'
import { Link, NavLink, useLocation } from 'react-router-dom'
import { ArrowUpRight, Menu, X } from 'lucide-react'
import { AUDIT_STANDARD, GITHUB, LEAN_PROCESS, SITE } from '../lib/site'
import { useSelectionRail } from '../lib/useSelectionRail'
import { earlyPapers, problemStages } from '../lib/stats'
import { useData } from '../lib/useData'
import BrandMark from './BrandMark'
import Avatar from './Avatar'
import { useDefaultUser } from '../lib/useDefaultUser'
import GroupBadge from './GroupBadge'
import type { OpenLibrary } from './Library'

export const NAV = [
  { to: '/', id: 'platform', label: '首页', title: '平台介绍' },
  { to: '/dashboard', id: 'dashboard', label: '看板', title: '数据看板' },
  { to: '/join', id: 'join', label: '加入', title: '参与审计' },
  { to: '/findings', id: 'findings', label: '问题', title: '问题与证据' },
  { to: '/results', id: 'papers', label: '论文', title: '论文库' },
  { to: '/community', id: 'community', label: '贡献榜', title: '社区贡献' },
] as const

type Section = typeof NAV[number]
type Props = { show: OpenLibrary }
// 半屏窗口（约 700–900px）仍放得下六个链接，只有手机宽度才收进菜单。
const narrow = window.matchMedia('(max-width: 640px)')
function subscribe(notify: () => void) {
  narrow.addEventListener('change', notify)
  return () => narrow.removeEventListener('change', notify)
}

// Both layouts use the same destinations, counters and active state.
function MenuLinks({ section, active, show, close }: Props & { section: Section; active: boolean; close: () => void }) {
  const { data } = useData(active && section.id === 'findings' ? ['overview', 'findings'] : [])
  const stages = data.overview && data.findings ? problemStages(data.overview, earlyPapers(data.findings)) : undefined
  const { pathname, search, hash } = useLocation()

  function page(to: string, label: ReactNode, anchor?: string, count?: number) {
    const here = to === pathname + search + hash
    return (
      <Link to={to} state={anchor ? { menuAnchor: anchor } : null} aria-current={here ? 'page' : undefined} onClick={event => {
        if (event.metaKey || event.ctrlKey || event.altKey || event.shiftKey) return
        close()
        if (here) {
          event.preventDefault()
          const target = anchor && document.getElementById(anchor)
          if (target) target.scrollIntoView({ block: 'start' })
          else window.scrollTo({ top: 0 })
        } else if (to === pathname || (pathname === '/results' && to.startsWith('/results?'))) {
          window.scrollTo({ top: 0 })
        }
      }}>{label}{count != null && <span className="menu-count">{count}</span>}</Link>
    )
  }
  function external(href: string, label: string) {
    return <a href={href} target="_blank" rel="noreferrer" onClick={close}>{label} <ArrowUpRight /></a>
  }
  function library(scope: 'all' | 'open' | 'saved', label: string) {
    return <button type="button" className={scope === 'saved' ? 'saved-trigger' : undefined}
      aria-haspopup="dialog" onClick={() => { close(); show(scope) }}>{label}</button>
  }

  switch (section.id) {
    case 'platform': return (
      <>
        <div>
          <h3>了解平台</h3>
          {page('/', '首页')}
          {external(LEAN_PROCESS, '审计流程')}
          {external(AUDIT_STANDARD, '审计标准')}
        </div>
        <div>
          <h3>项目资源</h3>
          {external(GITHUB, 'GitHub 仓库')}
          {external(SITE + '/join-zh.txt', '参与说明')}
        </div>
      </>
    )
    case 'dashboard': return (
      <div>
        {page('/dashboard', '审计概览', 'overview')}
        {page('/dashboard?section=pool', '论文分布', 'pool')}
        {page('/dashboard?section=directions', '方向进度', 'directions')}
        {page('/dashboard?section=trend', '提交趋势', 'trend')}
        {page('/dashboard?section=desk-ai', 'AI 待办', 'desk-ai')}
      </div>
    )
    case 'join': return (
      <div>
        {page('/join', '加入指南')}
        {library('open', '可领取论文')}
        {page('/join?section=recommend', '推荐论文', 'recommend')}
      </div>
    )
    case 'findings': return (
      <div>
        {page('/findings', '全部问题', undefined, stages?.total)}
        {page('/findings?stage=published', '已公示', 'lean-confirmed-title', stages?.published)}
        {page('/findings?stage=reviewing', '复核中', 'reviewing', stages?.pending)}
        {page('/findings?stage=misprints', '只有笔误或轻微问题', 'misprints')}
      </div>
    )
    case 'papers': return (
      <>
        <div>
          <h3>查阅论文</h3>
          {page('/results?section=bounty', '赏金榜', 'bounty')}
          {page('/results?section=lean', '已提交的论文', 'lean')}
          {library('all', '审计池论文')}
          {library('saved', '我的收藏')}
        </div>
        <div>
          <h3>Lean 命题</h3>
          {page('/results?filter=proved', '已证明')}
          {page('/results?filter=frozen', '待证明')}
          {page('/results?filter=done', '问题已公示')}
        </div>
      </>
    )
    case 'community': return (
      <div>
        {page('/community', '贡献榜')}
        {page('/community#pioneers', '审计先驱者', 'pioneers')}
        <GroupBadge />
      </div>
    )
  }
}

// 顶栏只放六个直达链接：不挂下拉，子页面在各页内部导航。
function DesktopNav() {
  const { pathname } = useLocation()
  const rail = useSelectionRail(pathname)
  return (
    <nav className="desk-nav" ref={rail} aria-label="主导航">
      {NAV.map(item => (
        <div key={item.id} className="nav-slot" data-rail-current={pathname === item.to ? '' : undefined}>
          <NavLink to={item.to} end className="nav-link" onClick={() => {
            if (pathname === item.to) window.scrollTo({ top: 0 })
          }}>{item.label}</NavLink>
        </div>
      ))}
    </nav>
  )
}

function MenuGroup({ id, label, selected, toggle, children }: {
  id: string; label: string; selected: string; toggle: (id: string) => void; children: ReactNode
}) {
  const open = selected === id
  return (
    <div className="menu-group">
      <button type="button" id={'menu-' + id} className="menu-row"
        aria-expanded={open} aria-controls={'menu-items-' + id} onClick={() => toggle(open ? '' : id)}>
        {label}<span className="menu-plus" aria-hidden="true" />
      </button>
      <div className="menu-fold" id={'menu-items-' + id} inert={!open}>
        <div><div className="menu-links">{children}</div></div>
      </div>
    </div>
  )
}

function MobileNav(props: Props) {
  const me = useDefaultUser()
  const location = useLocation()
  const drawer = useRef<HTMLDialogElement>(null)
  const list = useRef<HTMLElement>(null)
  const [selected, toggle] = useState('')
  const close = () => drawer.current?.close()
  useEffect(() => { close() }, [location.key])

  // The logo and actions stay put. Follow only the expanding group, even when
  // a taller group above it is closing or a landscape phone has little room.
  useLayoutEffect(() => {
    const nav = list.current
    const active = nav?.querySelector<HTMLElement>('[aria-expanded=true]')?.parentElement
    if (!nav || !active) return
    const observer = new ResizeObserver(() => {
      const frame = nav.getBoundingClientRect()
      const row = active.getBoundingClientRect()
      const offset = Math.min(row.top - frame.top, Math.max(0, row.bottom - frame.bottom))
      if (Math.abs(offset) >= 1) nav.scrollTop += offset
    })
    observer.observe(active)
    return () => observer.disconnect()
  }, [selected])

  function openMenu() {
    toggle('')
    drawer.current?.showModal()
    if (list.current) list.current.scrollTop = 0
  }

  function home(to: string) {
    close()
    if (location.pathname === to) window.scrollTo({ top: 0 })
  }

  return (
    <>
      <button title="快捷菜单" className="tool-btn menu-trigger" type="button" onClick={openMenu}
        aria-label="打开快捷菜单" aria-haspopup="dialog" aria-controls="desk-menu"><Menu size={21} /></button>
      <dialog className="quick-menu" id="desk-menu" aria-label="快捷菜单" ref={drawer}>
        <div className="menu-sheet">
          <div className="menu-heading">
            <Link to="/" onClick={() => home('/')}><BrandMark />论文审计台</Link>
            <button type="button" aria-label="关闭快捷菜单" onClick={close}><X size={22} strokeWidth={1.55} /></button>
          </div>
          <nav className="menu-index" aria-label="主导航" ref={list}>
            {NAV.map(item => (
              <MenuGroup key={item.id} selected={selected} toggle={toggle} id={item.id} label={item.title}>
                <MenuLinks {...props} section={item} active={selected === item.id} close={close} />
              </MenuGroup>
            ))}
            <NavLink to="/user" onClick={() => home('/user')}>
              我的审计{me && <Avatar user={me} size={30} />}
            </NavLink>
          </nav>
          <div className="menu-actions">
            <button type="button" aria-haspopup="dialog" onClick={() => { close(); props.show('all') }}>查找论文</button>
            <Link to="/join" onClick={() => home('/join')}>带 AI 加入</Link>
          </div>
        </div>
      </dialog>
    </>
  )
}

export default function QuickMenu(props: Props) {
  const mobile = useSyncExternalStore(subscribe, () => narrow.matches)
  return mobile ? <MobileNav {...props} /> : <DesktopNav />
}
