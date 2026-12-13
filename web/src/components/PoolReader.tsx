import { useLayoutEffect, useMemo, useRef, useState, type KeyboardEvent } from 'react'
import {
  ArrowLeft, ArrowRight, Award, Bookmark, CirclePlus, CornerDownLeft, FileSearch,
  House, LayoutDashboard, LibraryBig, Medal, SearchX, Send, SlidersHorizontal, Trophy, UserRound,
} from 'lucide-react'
import { fmtInt } from '../lib/format'
import { Link } from 'react-router-dom'
import SearchInput from './SearchInput'
import { searchPool, states, type MatrixGroup } from '../lib/matrix'
import type { Task } from '../lib/types'
import { useBookmarks } from '../lib/useBookmarks'
import Drawer from './Drawer'
import PaperLink from './PaperLink'
import { findCommands } from '../lib/commands'

const pageIcons: Record<string, typeof ArrowRight> = {
  '/': House, '/join': CirclePlus, '/findings': FileSearch, '/results': LibraryBig,
  '/community': Trophy, '/user': UserRound, '/results?section=bounty': Award,
  '/join?section=recommend': Send, '/community#pioneers': Medal,
}

type Position = { group: number; offset: number; query: string }

function indexLabels(groups: MatrixGroup[]) {
  const labels: string[] = []
  for (const { label, indices } of groups) for (const i of indices) labels[i] = label
  return labels
}

export default function PoolReader({ title, groups, statuses, topics, tasks, perCell, reading, open, onChange, onClose, onClosed, paged: alwaysPaged, quick = false, initialSaved = false, initialTopic = '' }: {
  initialTopic?: string
  quick?: boolean
  initialSaved?: boolean
  paged?: boolean
  title?: string
  groups: MatrixGroup[]
  statuses: MatrixGroup[]
  topics: MatrixGroup[]
  tasks: Task[]
  perCell: number
  reading: Position
  open: boolean
  onChange: (position: Position) => void
  onClose: () => void
  onClosed?: () => void
}) {
  const controls = useRef<HTMLDivElement>(null)
  const { group, query } = reading
  const bucket = groups[group]
  const { ids, toggle, temporary } = useBookmarks()
  const [savedOnly, setSavedOnly] = useState(initialSaved)
  const [filters, setFilters] = useState(!quick)
  const compact = quick && !filters
  const [topic, setTopic] = useState(initialTopic)
  const [year, setYear] = useState('')
  const years = useMemo(() => [...new Set(tasks.map(t => Number(t.year)).filter(y => y > 0))].sort((a,b) => b-a), [tasks])
  const topicByIndex = useMemo(() => indexLabels(topics), [topics])
  const savedCount = useMemo(() => tasks.filter(t => ids.has(t.id)).length, [ids, tasks])
  const matches = useMemo(() => {
    const indices = searchPool(tasks, bucket, query, topicByIndex)
    return indices.filter(i => (!savedOnly || ids.has(tasks[i].id))
      && (!topic || topicByIndex[i] === topic) && (!year || String(tasks[i].year) === year))
  }, [tasks, bucket, query, topicByIndex, savedOnly, ids, topic, year])
  const paged = alwaysPaged || savedOnly || !!title || !bucket || !!query.trim()
  const size = paged ? 10 : perCell
  const total = matches.length
  const offset = Math.min(reading.offset, Math.max(0, Math.ceil(total / size) - 1) * size)
  const rows = matches.slice(offset, offset + size)
  const commands = compact && !savedOnly && offset === 0 ? findCommands(query) : []
  const statusByIndex = useMemo(() => indexLabels(statuses), [statuses])
  useLayoutEffect(() => {
    const scroll = controls.current?.closest('[data-drawer-scroll]')
    if (open && scroll) scroll.scrollTop = 0
    if (!open) setSavedOnly(false)
  }, [group, offset, open, query, savedOnly, year, topic, compact])
  const first = useRef<HTMLDivElement>(null)
  useLayoutEffect(() => {
    if (open && group === -1 && !query && !offset) {
      const frame = requestAnimationFrame(() => first.current?.querySelector('input')?.focus({ preventScroll: true }))
      return () => cancelAnimationFrame(frame)
    }
  }, [open, group, offset, query])

  function switchView() {
    if (filters) {
      setYear('')
      setTopic('')
      onChange({ group: -1, offset: 0, query })
    }
    setFilters(!filters)
    // 到筛选视图直接操作选择器，不再唤起触屏键盘。
    if (window.matchMedia('(pointer: fine)').matches) first.current?.querySelector('input')?.focus({ preventScroll: true })
  }

  function navigate(event: KeyboardEvent<HTMLDivElement>) {
    if (event.nativeEvent.isComposing || event.ctrlKey || event.altKey || event.metaKey || event.shiftKey) return
    const target = event.target as HTMLElement
    if (!target.matches('input, .paper-link, .command-link')) return
    const links = Array.from(event.currentTarget.querySelectorAll<HTMLAnchorElement>('.command-link, .paper-link'))
    if (event.key === 'Enter' && target.matches('input') && query.trim() && links.length) {
      event.preventDefault()
      if (commands.length) links[0].click()
      else links[0].focus()
      return
    }
    const index = links.indexOf(target as HTMLAnchorElement)
    if (event.key === 'ArrowDown' && links.length) {
      event.preventDefault()
      links[Math.min(index + 1, links.length - 1)].focus()
    } else if (event.key === 'ArrowUp' && index >= 0) {
      event.preventDefault()
      if (index === 0) first.current?.querySelector('input')?.focus()
      else links[index - 1].focus()
    }
  }

  return (
    <Drawer open={open} title={compact ? '快速搜索' : title || '审计池论文'} onClose={onClose} onClosed={onClosed}>
      <div className="pool-reader" data-quick={compact || undefined} ref={first} onKeyDown={navigate}>
        <div className="reader-toolbar" ref={controls}>
          <div className="reader-query">
            <SearchInput label={compact ? '搜索论文和页面' : '搜索审计池论文'}
              placeholder={compact ? '论文、编号或页面' : '标题或编号'}
              value={query} onChange={v => onChange({ group, offset: 0, query: v })} />
            {quick && (
              <button className="search-filters" type="button" aria-label={compact ? '筛选论文' : '返回快速搜索'}
                title={compact ? '筛选论文' : '返回快速搜索并重置筛选'} onClick={switchView}>
                {compact ? <SlidersHorizontal size={16} /> : <ArrowLeft size={16} />}
                <span>{compact ? '筛选' : '返回'}</span>
              </button>
            )}
            <button type="button" aria-pressed={savedOnly} className="saved-filter"
              aria-label={'收藏 ' + savedCount + ' 篇'}
              title={title ? '仅查看本方向的收藏' : '仅查看已收藏的论文'}
              onClick={() => { setSavedOnly(!savedOnly); onChange({ ...reading, offset: 0 }) }}>
              <Bookmark size={16} /><span>收藏</span>{savedCount}
            </button>
          </div>
          {!compact && <>
            <div className="reader-controls" data-library={!!alwaysPaged}>
              <select aria-label="选择论文分组" value={group}
                onChange={event => onChange({ group: Number(event.target.value), offset: 0, query })}>
                <option value={-1}>{title ? '本方向全部' : '全部论文'} · {fmtInt(tasks.length)} 篇</option>
                {groups.map(({ label, indices }, i) => (
                  <option key={label} value={i} disabled={!indices.length}>{label} · {fmtInt(indices.length)} 篇</option>
                ))}
              </select>
              {alwaysPaged && <>
                <select aria-label="按研究方向筛选" value={topic}
                  onChange={event => { setTopic(event.target.value); onChange({ ...reading, offset: 0 }) }}>
                  <option value="">全部方向</option>
                  {topics.map(t => <option key={t.label} value={t.label}>{t.label}</option>)}
                </select>
                <select aria-label="按年份筛选" value={year}
                  onChange={event => { setYear(event.target.value); onChange({ ...reading, offset: 0 }) }}>
                  <option value="">全部年份</option>
                  {years.map(y => <option key={y} value={y}>{y}</option>)}
                </select>
              </>}
              <button type="button" disabled={!offset} onClick={() => onChange({ ...reading, offset: offset - size })}>
                <ArrowLeft size={15} />{paged ? '上一页' : '上一格'}
              </button>
              <button type="button" disabled={offset + size >= total} onClick={() => onChange({ ...reading, offset: offset + size })}>
                {paged ? '下一页' : '下一格'}<ArrowRight size={15} />
              </button>
            </div>
            <p role="status">
              <span>{total ? '第 ' + fmtInt(offset + 1) + (rows.length > 1 ? '–' + fmtInt(offset + rows.length) : '') + ' 篇，共 ' + fmtInt(total) + ' 篇' : '共 0 篇'}</span>
              <span>{temporary ? '浏览器存储不可用，收藏仅本次有效' : savedOnly ? '收藏仅保存在当前浏览器' : '点标题打开 arXiv 原文 ↗'}</span>
            </p>
          </>}
        </div>
        {commands.length > 0 && (
          <nav className="command-pages" aria-label="快捷页面">
            <h3>快捷页面</h3>
            {commands.map(c => {
              const Icon = c.to.startsWith('/dashboard') ? LayoutDashboard : pageIcons[c.to] ?? ArrowRight
              return (
                <Link key={c.to} className="command-link" to={c.to}>
                  <Icon size={17} aria-hidden="true" />{c.title}<CornerDownLeft size={15} aria-hidden="true" />
                </Link>
              )
            })}
          </nav>
        )}
        {compact && total > 0 && (
          <div className="command-meta" role="status">
            <h3>{savedOnly ? '我的收藏' : '审计池论文'} · {fmtInt(total)} 篇</h3>
            <span>{temporary ? '本次收藏仅在当前会话有效' : '点标题打开 arXiv ↗'}</span>
          </div>
        )}
        {!total && !commands.length && (
          <div className="reader-empty">
            {savedOnly && !savedCount ? <Bookmark size={30} /> : <SearchX size={30} />}
            <strong>{savedOnly && !savedCount ? '还没有收藏' : '没有匹配的论文'}</strong>
            <span>{savedOnly && !savedCount ? '点论文旁的书签，下次就能在这里找到它。' : '试试更短的标题，或粘贴 arXiv 编号。'}</span>
            <button type="button" className="reader-reset" onClick={() => {
              if (savedOnly) setSavedOnly(false)
              else {
                setTopic('')
                setYear('')
                onChange({ group: -1, offset: 0, query: bucket || topic || year ? query : '' })
              }
              first.current?.querySelector('input')?.focus()
            }}>
              {savedOnly ? '取消收藏筛选' : topic || year ? '清除筛选' : bucket ? (title ? '在整个方向中搜索' : '在全部论文中搜索') : '清空搜索'}
            </button>
          </div>
        )}
        <ol start={offset + 1} key={group + '-' + offset}>
          {rows.map(index => {
            const task = tasks[index]
            const status = statusByIndex[index]
            return (
              <li key={task.id}>
                <div className="reader-entry">
                  <span className="reader-meta">
                    <span data-state={status}>{status}</span>
                    <span className="num">{task.id}</span>
                    <span>{topicByIndex[index]}</span>
                    {Number(task.year) > 0 && <span>{task.year}</span>}
                  </span>
                  <PaperLink id={task.id} title={task.title} marker />
                </div>
                <button type="button" className="reader-save" aria-pressed={ids.has(task.id)}
                  aria-label={(ids.has(task.id) ? '取消收藏论文 ' : '收藏论文 ') + task.id} title={ids.has(task.id) ? '取消收藏' : '收藏到当前浏览器'}
                  onClick={() => toggle(task.id)}>
                  <Bookmark size={18} />
                </button>
                {status === states.audited && <Link className="reader-link" to={'/results?paper=' + encodeURIComponent(task.id)}>查看命题 →</Link>}
                {status === states.open && task.topic && topicByIndex[index] !== '未归类' && <Link className="reader-link" to={'/join?branch=' + encodeURIComponent(task.topic)}>去领题 →</Link>}
              </li>
            )
          })}
        </ol>
        {compact && (
          <div className="command-help">
            <span><kbd>↑</kbd><kbd>↓</kbd> 选择 <kbd>Enter</kbd> 打开 <kbd>Esc</kbd> 关闭</span>
            {total > size && <button type="button" onClick={switchView}>查看全部 {fmtInt(total)} 篇 <ArrowRight size={14} /></button>}
          </div>
        )}
      </div>
    </Drawer>
  )
}
