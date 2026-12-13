import { useEffect, useId, useLayoutEffect, useRef, useState, type KeyboardEvent } from 'react'
import { Binary, BrainCircuit, ChartNoAxesCombined, Check, ChevronDown, FileCode2, Layers, Network, Sigma, SquareFunction, Workflow } from 'lucide-react'
import { fmtInt } from '../lib/format'
import type { PoolStats } from '../lib/stats'
import type { Direction } from '../lib/types'
import Drawer from './Drawer'

const icons: Record<string, typeof Binary> = {
  '': Layers, ai: BrainCircuit, econ: ChartNoAxesCombined, seq: Binary, code: FileCode2,
  graph: Network, nt: SquareFunction, alg: Workflow, other: Sigma,
}

export const topicSymbol = (id: string) => icons[id] ?? Sigma

export function TopicIcon({ id }: { id: string }) {
  const Icon = topicSymbol(id)
  return <span aria-hidden="true" className="topic-symbol"><Icon size={19} strokeWidth={1.7} /></span>
}

const narrow = window.matchMedia('(max-width: 700px)')
const isSheetLayout = () => narrow.matches || !('showPopover' in HTMLElement.prototype)

export default function DirectionPicker({ directions, pool, value, onChange }: {
  directions: Direction[]
  pool: PoolStats
  value: string
  onChange: (id: string) => void
}) {
  const id = useId()
  const trigger = useRef<HTMLButtonElement>(null)
  const popup = useRef<HTMLDivElement>(null)
  const list = useRef<HTMLDivElement>(null)
  const [sheet, setSheet] = useState(isSheetLayout)
  const [open, setOpen] = useState(false)
  const [cursor, setCursor] = useState(value)
  const choices = [
    { id: '', name: '不限方向', desc: undefined, count: pool.open },
    ...directions.map(d => ({ id: d.id, name: d.name || d.id, desc: d.desc, count: pool.byTopic[d.id]?.open ?? 0 })),
  ]
  const selected = choices.find(item => item.id === value) ?? choices[0]

  useEffect(() => {
    const switchLayout = () => {
      setOpen(false)
      setSheet(isSheetLayout())
    }
    narrow.addEventListener('change', switchLayout)
    return () => narrow.removeEventListener('change', switchLayout)
  }, [])

  // The browser handles light dismissal and Escape. Anchor the top-layer
  // popup on whichever side can show more rows without hiding the trigger.
  useLayoutEffect(() => {
    const panel = popup.current
    const button = trigger.current
    if (!open || !panel || !button) return
    const place = () => {
      const rect = button.getBoundingClientRect()
      const gap = 8
      const header = parseFloat(getComputedStyle(button).getPropertyValue('--bar-height')) || 0
      const above = rect.top - gap - header - 6
      const below = window.innerHeight - rect.bottom - gap - 12
      if (rect.bottom < 0 || rect.top > window.innerHeight) {
        panel.hidePopover()
        return
      }
      panel.style.width = rect.width + 'px'
      const up = below < panel.scrollHeight + 2 && above > below
      panel.dataset.side = up ? 'top' : 'bottom'
      panel.style.left = rect.left + 'px'
      panel.style.top = up ? 'auto' : rect.bottom + gap + 'px'
      panel.style.bottom = up ? window.innerHeight - rect.top + gap + 'px' : 'auto'
      panel.style.maxHeight = (up ? above : below) + 'px'
    }
    // Before the native opening finishes the panel can still measure zero.
    // Read the actual row heights before paint and after any text reflow.
    const observer = new ResizeObserver(place)
    observer.observe(button)
    if (list.current) observer.observe(list.current)
    const frame = requestAnimationFrame(place)
    window.addEventListener('resize', place)
    window.addEventListener('scroll', place, { passive: true })
    return () => {
      cancelAnimationFrame(frame)
      observer.disconnect()
      window.removeEventListener('resize', place)
      window.removeEventListener('scroll', place)
    }
  }, [open, choices.length])

  useEffect(() => {
    if (!open) return
    const frame = requestAnimationFrame(() => {
      const current = list.current?.querySelector<HTMLElement>('[aria-selected=true]')
      current?.focus({ preventScroll: true })
      current?.scrollIntoView({ block: 'nearest', behavior: 'instant' })
    })
    return () => cancelAnimationFrame(frame)
  }, [open])

  function close() {
    if (sheet) setOpen(false)
    else {
      popup.current?.hidePopover()
      trigger.current?.focus({ preventScroll: true })
    }
  }

  function move(event: KeyboardEvent<HTMLDivElement>) {
    if (!sheet && event.key === 'Tab' && event.shiftKey) {
      event.preventDefault()
      close()
      return
    }
    const buttons = list.current?.querySelectorAll('button')
    if (!buttons?.length) return
    const index = Array.from(buttons).indexOf(document.activeElement as HTMLButtonElement)
    const last = buttons.length - 1
    const next = { ArrowDown: Math.min(last, index + 1), ArrowUp: Math.max(0, index - 1), Home: 0, End: last }[event.key]
    if (next === undefined) return
    event.preventDefault()
    buttons[next].focus({ preventScroll: true })
    buttons[next].scrollIntoView({ block: 'nearest', behavior: 'instant' })
  }

  const options = (
    <div ref={list} role="listbox" aria-label="领题方向" className="direction-list" onKeyDown={move}>
      {choices.map(item => (
        <button key={item.id} type="button" role="option" title={item.desc} aria-selected={selected.id === item.id}
          tabIndex={cursor === item.id ? 0 : -1} onFocus={() => setCursor(item.id)}
          onClick={() => { onChange(item.id); close() }}>
          <TopicIcon id={item.id} />
          <span>{item.name}</span>
          <span className="direction-count">{fmtInt(item.count)} 篇</span>
          {selected.id === item.id && <Check size={17} aria-hidden="true" />}
        </button>
      ))}
    </div>
  )

  return (
    <div className="prompt-direction">
      <label htmlFor={id}>领题方向</label>
      <span className="direction-count" id={id + '-count'} role="status" key={selected.id}>{fmtInt(selected.count)} 篇可领</span>
      <button type="button" id={id} ref={trigger} className="direction-trigger"
        aria-haspopup={sheet ? 'dialog' : 'listbox'} aria-expanded={open}
        aria-describedby={id + '-value ' + id + '-count'} disabled={!directions.length}
        popoverTarget={sheet ? undefined : id + '-popup'}
        onClick={sheet ? () => setOpen(true) : undefined}
        onKeyDown={event => {
          if (event.key !== 'ArrowDown' && event.key !== 'ArrowUp') return
          event.preventDefault()
          event.currentTarget.click()
        }}>
        <TopicIcon id={selected.id} />
        <span id={id + '-value'}>{selected.name}</span>
        <ChevronDown size={18} aria-hidden="true" />
      </button>
      {sheet ? (
        <Drawer title="领题方向" open={open} onClose={close}>{options}</Drawer>
      ) : (
        <div ref={popup} id={id + '-popup'} className="direction-popover scroll-thin" popover="auto"
          onBeforeToggle={event => setOpen(event.newState === 'open')}
          onBlur={event => {
            const next = event.relatedTarget
            if (next && next !== trigger.current && !event.currentTarget.contains(next)) event.currentTarget.hidePopover()
          }}>
          {options}
        </div>
      )}
    </div>
  )
}
