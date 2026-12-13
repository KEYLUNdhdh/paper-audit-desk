import { useEffect, useLayoutEffect, useRef, useState } from 'react'
import { ArrowLeft, ArrowRight, Pause, Play } from 'lucide-react'
import { Link } from 'react-router-dom'
import { fmtInt } from '../lib/format'
import type { Direction } from '../lib/types'
import type { PoolStats } from '../lib/stats'
import CopyButton from './CopyButton'
import Skeleton from './Skeleton'
import TopicFigure from './TopicFigure'
import '../styles/direction-deck.css'

const reduced = window.matchMedia('(prefers-reduced-motion: reduce)')
const wrap = (value: number, length: number) => ((value % length) + length) % length

// Move each real card back to the left only after it has completely cleared
// the viewport. This keeps one deep link, copy action and tab stop per topic.
function createRail(list: HTMLUListElement) {
  const cards = Array.from(list.children) as HTMLElement[]
  let width = 0
  let pitch = 1
  let start = 0
  let offset = 0
  let loop = false
  let frame = 0
  let last = 0
  let playing = false
  let target: number | null = null
  let heldUntil = 0
  let hoverUntil = 0
  const position = (i: number) => loop
    ? wrap(start + (i + offset) * pitch + width, cards.length * pitch) - width
    : i * pitch

  function paint() {
    cards.forEach((card, i) => {
      card.style.transform = `translate3d(${position(i)}px,0,0)`
    })
  }

  function tick(now: number) {
    frame = 0
    const dt = Math.min(48, now - (last || now))
    last = now
    if (target !== null) {
      offset += (target - offset) * (1 - Math.exp(-dt / 88))
      if (Math.abs(target - offset) * pitch < .35) {
        offset = target
        target = null
      }
    } else if (playing && now >= Math.max(heldUntil, hoverUntil)) {
      // Constant positive velocity in CSS pixels, independent of frame rate.
      offset = wrap(offset + dt * .034 / pitch, cards.length)
    }
    paint()
    schedule()
  }

  function schedule() {
    if (loop && (playing || target !== null)) {
      if (!frame) frame = requestAnimationFrame(tick)
    } else {
      cancelAnimationFrame(frame)
      frame = last = 0
    }
  }

  function reveal(index: number) {
    if (!loop || index < 0) return
    const left = position(index)
    if (left >= 0 && left + width <= list.clientWidth) return
    target = null
    offset = -index
    paint()
  }

  function measure() {
    // A short list may fit without scrolling on desktop, then need to loop
    // once a phone-sized viewport restores the cards' natural width.
    delete list.dataset.loop
    const gap = parseFloat(getComputedStyle(list).columnGap) || 0
    const space = list.clientWidth + gap
    const natural = cards[0].getBoundingClientRect().width + gap
    loop = (cards.length - 1) * natural >= space
    list.dataset.loop = String(loop)
    pitch = loop ? natural : space / cards.length
    width = pitch - gap
    start = loop ? (space % pitch) / 2 : 0
    paint()
    const focused = list.querySelector('li:focus-within') || list.querySelector('[data-selected]')
    if (focused) reveal(cards.indexOf(focused as HTMLElement))
    schedule()
  }

  function drag(dx: number) {
    if (!loop) return
    target = null
    offset += dx / pitch
    paint()
  }

  function settle(next: number) {
    if (!loop) return
    target = next
    if (reduced.matches) {
      offset = target
      target = null
      paint()
    }
    heldUntil = performance.now() + 1500
    schedule()
  }

  function wheel(event: WheelEvent) {
    if (!loop || event.ctrlKey || Math.abs(event.deltaX) <= 1.4 * Math.abs(event.deltaY)) return
    event.preventDefault()
    drag(-event.deltaX * (event.deltaMode === 1 ? 16 : 1))
    heldUntil = performance.now() + 1200
  }

  const resize = new ResizeObserver(measure)
  resize.observe(list)
  list.addEventListener('wheel', wheel, { passive: false })
  measure()
  return {
    drag, reveal,
    hover(inside: boolean) { hoverUntil = inside ? performance.now() + 1250 : 0 },
    run(value: boolean) { playing = value; schedule() },
    step(direction: number) { settle(Math.round(target ?? offset) + direction) },
    finishSwipe(distance: number) {
      // Leave a whole card in view, even if the swipe began halfway through a cycle.
      const snap = Math.abs(distance) < 28 ? Math.round : distance < 0 ? Math.floor : Math.ceil
      settle(snap(offset))
    },
    dispose() {
      cancelAnimationFrame(frame)
      resize.disconnect()
      list.removeEventListener('wheel', wheel)
    },
  }
}

interface Props {
  directions: Direction[]
  pool: PoolStats
  selected: string
  loading: boolean
  onSelect: (id: string) => void
  prompt: (id: string) => string
}

export default function DirectionDeck({ directions, pool, selected, loading, onSelect, prompt }: Props) {
  const list = useRef<HTMLUListElement>(null)
  const rail = useRef<ReturnType<typeof createRail> | null>(null)
  const start = useRef<{ id: number; x: number; y: number; origin: number; time: number } | null>(null)
  const dragged = useRef(false)
  const heldToRead = useRef(false)
  const [playing, setPlaying] = useState(() => !reduced.matches)
  const [visible, setVisible] = useState(false)
  const [held, setHeld] = useState(false)
  const [background, setBackground] = useState(document.hidden)
  const total = directions.length
  const order = directions.map(d => d.id).join(',')
  const chosen = directions.findIndex(d => d.id === selected)
  const running = playing && visible && !held && !background

  useLayoutEffect(() => {
    const el = list.current
    if (!el || !total) return
    const current = createRail(el)
    rail.current = current
    // An anchor jump during initial layout can enqueue both the off-screen
    // and the on-screen entry before the first callback. Use the newest one.
    const observer = new IntersectionObserver(entries => setVisible(entries[entries.length - 1].isIntersecting))
    const syncVisibility = () => setBackground(document.hidden)
    const stop = () => setPlaying(false)
    observer.observe(el)
    syncVisibility()
    document.addEventListener('visibilitychange', syncVisibility)
    reduced.addEventListener('change', stop)
    return () => {
      current.dispose()
      rail.current = null
      observer.disconnect()
      document.removeEventListener('visibilitychange', syncVisibility)
      reduced.removeEventListener('change', stop)
    }
  }, [total, loading, order])

  useEffect(() => { rail.current?.run(running) }, [running, order, loading])
  useLayoutEffect(() => { rail.current?.reveal(chosen) }, [chosen, order, loading])

  function release() {
    start.current = null
    setHeld(false)
  }

  return (
    <section className="join-topics" aria-labelledby="topics" onKeyDown={event => {
      if (event.altKey || event.ctrlKey || event.metaKey) return
      if (event.key !== 'ArrowLeft' && event.key !== 'ArrowRight') return
      event.preventDefault()
      const prev = event.key === 'ArrowLeft'
      event.currentTarget.querySelector<HTMLButtonElement>(prev ? '.topic-prev' : '.topic-next')?.focus({ preventScroll: true })
      rail.current?.step(prev ? 1 : -1)
    }}>
      <div className="topics-heading">
        <h2 id="topics" className="display text-3xl">按方向领题</h2>
        {total > 1 && (
          <div className="topic-controls">
            <button className="topic-prev" aria-label="上一个方向" aria-controls="branches" onClick={() => rail.current?.step(1)} type="button"><ArrowLeft size={18} /></button>
            <button type="button" className="topic-play" aria-controls="branches"
              aria-label={playing ? '暂停自动播放' : '开启自动播放'} title={playing ? '暂停自动播放' : '开启自动播放'}
              onClick={() => {
                // The play control and the row are in the same visible section.
                // Re-check after returning to a restored tab or following a deep link.
                if (!playing && list.current) {
                  const box = list.current.getBoundingClientRect()
                  setVisible(box.bottom > 0 && box.top < window.innerHeight)
                  setBackground(document.hidden)
                }
                setPlaying(!playing)
              }}>
              {playing ? <Pause size={15} fill="currentColor" /> : <Play size={15} fill="currentColor" />}
            </button>
            <button className="topic-next" aria-label="下一个方向" aria-controls="branches" onClick={() => rail.current?.step(-1)} type="button"><ArrowRight size={18} /></button>
          </div>
        )}
      </div>
      {loading ? <Skeleton rows={1} height={190} /> : !total ? (
        <p className="mt-6 text-sm text-dim">方向数据暂时不可用。</p>
      ) : (
        <ul id="branches" ref={list} aria-label="研究方向与各方向待领篇数"
          style={{ '--count': total } as React.CSSProperties}
          data-animated={playing && visible && !background || undefined}
          onPointerLeave={event => {
            rail.current?.hover(false)
            if (!event.currentTarget.hasPointerCapture(event.pointerId)) release()
          }}
          onPointerDown={event => {
            if (!event.isPrimary || event.button !== 0) return
            start.current = { id: event.pointerId, x: event.clientX, y: event.clientY, origin: event.clientX, time: event.timeStamp }
            dragged.current = false
            heldToRead.current = false
            setHeld(true)
          }}
          onPointerMove={event => {
            const from = start.current
            if (!from) {
              if (event.pointerType === 'mouse' && (event.movementX || event.movementY)) rail.current?.hover(true)
              return
            }
            if (from.id !== event.pointerId) return
            const dx = event.clientX - from.x
            if (!dragged.current) {
              if (Math.abs(dx) < Math.max(7, Math.abs(event.clientY - from.y))) return
              event.currentTarget.setPointerCapture(event.pointerId)
              dragged.current = true
            }
            rail.current?.drag(dx)
            from.x = event.clientX
          }}
          onPointerUp={event => {
            const from = start.current
            if (from?.id !== event.pointerId) return
            if (dragged.current) rail.current?.finishSwipe(event.clientX - from.origin)
            heldToRead.current = event.pointerType !== 'mouse' && event.timeStamp - from.time >= 420
            release()
          }}
          onPointerCancel={release}
          onClickCapture={event => {
            if (event.detail && (dragged.current || heldToRead.current)) {
              event.preventDefault()
              event.stopPropagation()
            }
          }}
          onFocusCapture={event => {
            if (!event.target.matches(':focus-visible')) return
            setPlaying(false)
            rail.current?.reveal(directions.findIndex(d => d.id === event.target.closest('li')?.dataset.topic))
          }}>
          {directions.map(d => (
            <li key={d.id} id={'branch-' + d.id} data-topic={d.id} title={d.desc} data-selected={selected === d.id || undefined}
              onClick={event => { if ((event.target as Element).closest('button')) onSelect(d.id) }}>
              <TopicFigure id={d.id} />
              <div className="topic-info">
                <h3>{d.name || d.id}</h3>
                {d.desc && <span className="sr-only">{d.desc}</span>}
                <code className="sr-only">--topic {d.id}</code>
                <span className="topic-amount">待领 <b>{fmtInt(pool.byTopic[d.id]?.open ?? 0)}</b> 篇</span>
              </div>
              <CopyButton text={prompt(d.id)} label="复制指令" className="topic-copy"
                ariaLabel={'复制' + (d.name || d.id) + '方向的参与指令'} />
            </li>
          ))}
        </ul>
      )}
      <div className="mt-5 flex flex-wrap items-baseline justify-between gap-x-6 gap-y-2 text-sm leading-6 text-dim">
        <span>{directions.find(d => d.id === selected)?.desc || '点卡片复制该方向的参与指令'}</span>
        <Link className="link-quiet" to="/results?section=bounty">去赏金榜挑一篇 →</Link>
      </div>
    </section>
  )
}
