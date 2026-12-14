import { useEffect, useRef, useState } from 'react'
import { dashboardSections } from '../lib/router'
import { ChevronDown } from 'lucide-react'

// HashRouter 占用 URL 的片段。目录直接聚焦正文，保留当前搜索和筛选。
const contents: Record<string, Record<string, string>> = {
  '/': { purpose: '我们的初衷', method: '怎样减少误报', journey: '审计流程', progress: '审计进展' },
  '/dashboard': dashboardSections,
  '/join': {
    topics: '按方向领题', flow: '提交后的流程',
    'tasks-title': '任务 prompt', recommend: '推荐一篇论文', 'ai-rules': '给 AI 的边界',
  },
  '/findings': { 'lean-confirmed-title': '已公示的问题', reviewing: '复核中', misprints: '只有笔误或轻微问题', history: '历史线索' },
  '/results': { bounty: '赏金榜', lean: 'Lean 命题列表', archive: '旧流程档案' },
  '/user': { 'profile-name': '个人资料', heat: '过去一年', doing: '手上正在领的论文', people: '所有用户' },
  '/community': { rank: '贡献排名', models: '模型榜', pioneers: '审计先驱者', claims: '领取记录', help: '一起来做' },
}

// Follow a lazy section immediately above the destination until its real
// height is known. Any manual scroll or new interaction takes precedence.
function followLazySection(target: HTMLElement, selector: string, ready: string) {
  const queue = document.querySelector<HTMLElement>(selector)
  if (!queue || queue.querySelector(ready) || typeof ResizeObserver === 'undefined') return
  const controller = new AbortController()
  const cancel = () => controller.abort()
  let height = queue.offsetHeight
  const observer = new ResizeObserver(() => {
    if (!target.isConnected || document.activeElement !== target) return cancel()
    if (queue.offsetHeight !== height) {
      height = queue.offsetHeight
      target.scrollIntoView({ block: 'start' })
    }
    if (queue.querySelector(ready)) cancel()
  })
  observer.observe(queue)
  const timer = window.setTimeout(cancel, 5000)
  controller.signal.onabort = () => {
    observer.disconnect()
    window.clearTimeout(timer)
  }
  for (const type of ['wheel', 'pointerdown', 'keydown', 'touchstart']) {
    window.addEventListener(type, cancel, { passive: true, signal: controller.signal })
  }
}

export function jumpToSection(id: string) {
  const target = document.getElementById(id)
  if (!target) return
  if (target instanceof HTMLDetailsElement) target.open = true
  // 延迟加载的领取记录会替换骨架屏，焦点留在稳定的外层。
  const heading = target.closest<HTMLElement>('[data-contents-anchor]') ??
    target.querySelector<HTMLElement>(':scope > summary, :scope > .section-head h2') ?? target
  if (!heading.hasAttribute('tabindex') && heading.tagName !== 'SUMMARY') heading.tabIndex = -1
  heading.focus({ preventScroll: true })
  heading.scrollIntoView({ block: 'start' })
  if (id === 'next-paper') followLazySection(heading, '#desk-ai', '.queue-body')
  if (id === 'help') followLazySection(heading, '[data-contents-anchor]:has(#claims)', '[data-claim-list]')
}

export default function Contents({ path, children }: { path: string; children: React.ReactNode }) {
  const [items, setItems] = useState<[string, string][]>([])
  const wrapper = useRef<HTMLDivElement>(null)
  const trigger = useRef<HTMLButtonElement>(null)
  const open = items.length > 0
  const [current, setCurrent] = useState('')

  function show(focus?: 'first' | 'last') {
    const links = Object.entries(contents[path]).filter(([id]) => document.getElementById(id))
    const boundary = (wrapper.current?.closest('header')?.getBoundingClientRect().bottom ?? 0) + 64
    const section = links.filter(([id]) => document.getElementById(id)!.getBoundingClientRect().top <= boundary).at(-1)
    setCurrent(section?.[0] ?? '')
    setItems(links)
    if (focus) requestAnimationFrame(() => {
      wrapper.current?.querySelectorAll<HTMLButtonElement>('nav button')[focus === 'first' ? 0 : links.length - 1]?.focus()
    })
  }

  useEffect(() => {
    if (!open) return
    const dismiss = (event: Event) => {
      if (!wrapper.current?.contains(event.target as Node)) setItems([])
    }
    document.addEventListener('pointerdown', dismiss)
    document.addEventListener('focusin', dismiss)
    return () => {
      document.removeEventListener('pointerdown', dismiss)
      document.removeEventListener('focusin', dismiss)
    }
  }, [open])

  if (!contents[path]) return null

  function jump(id: string) {
    setItems([])
    jumpToSection(id)
  }

  return (
    <div className="journal-contents" ref={wrapper} onKeyDown={event => {
      if (event.key === 'Escape' && open) {
        event.preventDefault()
        setItems([])
        trigger.current?.focus()
        return
      }
      if (event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return
      if (!['ArrowUp', 'ArrowDown', 'Home', 'End'].includes(event.key)) return
      if (!open && (event.key === 'Home' || event.key === 'End')) return
      event.preventDefault()
      if (!open) return show(event.key === 'ArrowDown' ? 'first' : 'last')
      const buttons = Array.from(event.currentTarget.querySelectorAll<HTMLButtonElement>('nav button'))
      const index = buttons.indexOf(event.target as HTMLButtonElement)
      if (event.key === 'Home') buttons[0]?.focus()
      else if (event.key === 'End') buttons.at(-1)?.focus()
      else if (event.key === 'ArrowDown') buttons[(index+1) % buttons.length]?.focus()
      else buttons[index <= 0 ? buttons.length - 1 : index-1]?.focus()
    }}>
      <button type="button" ref={trigger} className="folio" aria-expanded={open}
        aria-controls={open ? 'contents-list' : undefined}
        onClick={() => open ? setItems([]) : show()}>
        {children}<ChevronDown size={16} /><span className="sr-only">本页目录</span>
      </button>
      {open && (
        <nav id="contents-list" aria-label="本页目录">
          {items.map(([id, label]) => (
            <button type="button" key={id} aria-current={current === id ? 'location' : undefined} onClick={() => jump(id)}>
              {label}
            </button>
          ))}
        </nav>
      )}
    </div>
  )
}
