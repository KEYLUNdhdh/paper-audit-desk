import { useCallback, useEffect, useImperativeHandle, useLayoutEffect, useMemo, useRef, useState, type Ref } from 'react'
import { ArrowLeft, ArrowRight } from 'lucide-react'
import { fmtScore, type HeatCell, type HeatModel } from '../lib/activity'

const LEGEND = [0, 1, 2, 3, 4]
export type HeatmapHandle = { showDay: (target: 'latest' | 'peak') => void }

/**
 * 过去一年得分热力图：53 列 × 7 天，周一在最上，最右一列是本周。
 * 浏览器自带的 title 要停一秒多才出、手机上不出，所以自己画提示：
 * 悬停时临时查看，点击或键盘选中后提示随格子移动。初始滚到最右，先看本周。
 * 格子只带 data-*，事件在容器上委托，不给 371 个格子各挂一套监听。
 */
export default function Heatmap({ user, heat, ref }: { user: string; heat: HeatModel; ref?: Ref<HeatmapHandle> }) {
  const scrollRef = useRef<HTMLDivElement | null>(null)
  const navigator = useRef<HTMLDivElement | null>(null)
  const cursor = useRef(0)
  const pinned = useRef(false)
  const inspectedScroll = useRef<number | null>(null)
  const tipRef = useRef<HTMLDivElement | null>(null)
  const [hit, setHit] = useState<{ cell: HeatCell; rect: DOMRect } | null>(null)

  const byDate = useMemo(() => new Map(heat.cells.map((c) => [c.date, c])), [heat.cells])
  const scored = useMemo(() => heat.cells.filter(cell => cell.v > 0), [heat.cells])
  const [marked, setMarked] = useState<HeatCell>()
  const selected = marked && scored.includes(marked) ? marked : scored.at(-1)
  const position = selected ? scored.indexOf(selected) : -1

  const hideTip = useCallback(() => {
    pinned.current = false
    setHit(null)
  }, [])

  const showTip = useCallback((cell: HeatCell, el: Element) => {
    setHit({ cell, rect: el.getBoundingClientRect() })
  }, [])

  /** 事件委托：从事件目标往上找带 data-date 的格子。 */
  const showFrom = useCallback(
    (target: EventTarget | null, pin = false) => {
      const el = target instanceof Element ? target.closest<HTMLElement>('[data-date]') : null
      if (!el) return
      const cell = byDate.get(el.dataset.date || '')
      if (!cell || (pinned.current && !pin)) return
      if (pin) {
        if (pinned.current && heat.cells[cursor.current] === cell) {
          hideTip()
          return
        }
        cursor.current = heat.cells.indexOf(cell)
        pinned.current = true
        if (cell.v > 0) setMarked(cell)
      }
      showTip(cell, el)
    },
    [byDate, heat.cells, showTip, hideTip],
  )

  // 先看本周，再往左翻历史；换人时把上一个人的提示收掉。
  useEffect(() => {
    const el = scrollRef.current
    if (el) el.scrollLeft = el.scrollWidth
    cursor.current = heat.cells.length - 1
    hideTip()
  }, [heat, hideTip])

  // 提示框是 fixed 定位：渲染后按真实宽高收进视口，贴边也不被裁。
  useLayoutEffect(() => {
    const el = tipRef.current
    if (!el || !hit) return
    const w = el.offsetWidth
    const h = el.offsetHeight
    const left = Math.max(4, Math.min(window.innerWidth - w - 4, hit.rect.left + hit.rect.width / 2 - w / 2))
    const headerBottom = document.querySelector('.desk-band')?.getBoundingClientRect().bottom ?? 0
    const top = hit.rect.top - h - 6 < headerBottom ? hit.rect.bottom + 6 : hit.rect.top - h - 6
    el.style.left = left + 'px'
    el.style.top = top + 'px'
  }, [hit])

  // 平滑滚动尚未停稳时也能点选。固定定位的提示跟着格子，直到格子移出视口。
  const activeDate = hit?.cell.date
  useEffect(() => {
    if (!activeDate) return
    const cell = scrollRef.current?.querySelector('[data-date="' + activeDate + '"]')
    if (!cell) return
    cell.setAttribute('data-inspected', '')
    const reposition = () => {
      const rect = cell.getBoundingClientRect()
      const headerBottom = document.querySelector('.desk-band')?.getBoundingClientRect().bottom ?? 0
      if (rect.bottom <= headerBottom || rect.top >= window.innerHeight) {
        hideTip()
        return
      }
      setHit(prev => prev?.cell.date === activeDate ? { ...prev, rect } : prev)
    }
    window.addEventListener('scroll', reposition, { passive: true })
    window.addEventListener('resize', reposition)
    return () => {
      cell.removeAttribute('data-inspected')
      window.removeEventListener('scroll', reposition)
      window.removeEventListener('resize', reposition)
    }
  }, [activeDate, hideTip])

  // Reveal only the necessary columns, without moving the page vertically.
  const reveal = useCallback((cell: HeatCell) => {
    const el = scrollRef.current
    if (!el) return
    const node = el.querySelector<HTMLElement>('[data-date="' + cell.date + '"]')
    if (!node) return
    const bounds = el.getBoundingClientRect()
    const rect = node.getBoundingClientRect()
    if (rect.left < bounds.left) el.scrollLeft += rect.left - bounds.left - 8
    if (rect.right > bounds.right) el.scrollLeft += rect.right - bounds.right + 8
    inspectedScroll.current = el.scrollLeft
    return node
  }, [])

  // The chart has a single tab stop. Arrow keys follow its columns and rows.
  const inspect = useCallback((index: number) => {
    const next = Math.max(0, Math.min(index, heat.cells.length - 1))
    const cell = heat.cells[next]
    const node = cell && reveal(cell)
    if (!node) return
    pinned.current = true
    cursor.current = next
    if (cell.v > 0) setMarked(cell)
    showTip(cell, node)
  }, [heat.cells, reveal, showTip])

  // Day navigation skips empty cells; the full calendar stays available underneath.
  function jump(cell: HeatCell | undefined) {
    if (!cell) return
    hideTip()
    setMarked(cell)
    reveal(cell)
  }
  useImperativeHandle(ref, () => ({
    showDay(target) {
      const peak = target === 'peak' && scored.slice().reverse().find(cell => cell.v === heat.max)
      jump(peak || scored.at(-1))
      navigator.current?.focus({ preventScroll: true })
      navigator.current?.closest('section')?.scrollIntoView({ block: 'start' })
    },
  }))

  useEffect(() => {
    if (!selected) return
    const cell = scrollRef.current?.querySelector('[data-date="' + selected.date + '"]')
    cell?.setAttribute('data-marked', '')
    return () => cell?.removeAttribute('data-marked')
  }, [selected])

  // 371 个格子与 hover 无关：复用同一批元素，鼠标移动只重渲染提示框。
  const cellNodes = useMemo(
    () =>
      heat.cells.map((cell) => (
        <i
          key={cell.date}
          className={'heat-cell heat-l' + cell.level}
          data-date={cell.date}
          data-level={cell.level}
          data-points={cell.v}
        />
      )),
    [heat.cells],
  )

  return (
    <div className="heat-panel">
      {selected && (
        <div ref={navigator} className="score-dates" role="group" tabIndex={-1} aria-label="浏览得分日"
          onKeyDown={event => {
            if (event.altKey || event.ctrlKey || event.metaKey) return
            if (event.key !== 'ArrowLeft' && event.key !== 'ArrowRight') return
            event.preventDefault()
            jump(scored[position + (event.key === 'ArrowLeft' ? -1 : 1)])
          }}>
          <div role="status" aria-atomic="true">
            <span key={selected.date}>
              <time dateTime={selected.date}>{selected.date}</time>
              <b>{fmtScore(selected.v)} 分{selected.v === heat.max && <small>单日最高</small>}</b>
            </span>
          </div>
          {scored.length > 1 && (
            <>
              <button type="button" aria-label="上一个得分日" aria-disabled={position === 0}
                onClick={() => jump(scored[position - 1])}><ArrowLeft size={17} /></button>
              <button type="button" aria-label="下一个得分日" aria-disabled={position === scored.length - 1}
                onClick={() => jump(scored[position + 1])}><ArrowRight size={17} /></button>
            </>
          )}
        </div>
      )}
      <div ref={scrollRef} className="heat-scroll" onScroll={event => {
        if (event.currentTarget.scrollLeft !== inspectedScroll.current) hideTip()
        inspectedScroll.current = null
      }}>
        <div className="heat-wrap">
          <div className="heat-months" aria-hidden="true">
            {heat.months.map((m) => (
              <span key={m.col} style={{ gridColumn: m.col + 1 }}>{m.label}</span>
            ))}
          </div>
          <div className="heat-days" aria-hidden="true">
            <span>周一</span>
            <span />
            <span>周三</span>
            <span />
            <span>周五</span>
            <span />
            <span />
          </div>
          <div
            className="heat-grid"
            role="img"
            tabIndex={0}
            data-heat
            aria-label={'@' + user + ' 过去一年得分热力图，共 ' + fmtScore(heat.total) + ' 分'}
            onMouseOver={(event) => showFrom(event.target)}
            onClick={(event) => showFrom(event.target, true)}
            onPointerLeave={() => { if (!pinned.current) hideTip() }}
            aria-keyshortcuts="ArrowLeft ArrowRight ArrowUp ArrowDown Home End"
            onFocus={event => {
              if (event.currentTarget.matches(':focus-visible')) inspect(heat.cells.length - 1)
            }}
            onKeyDown={event => {
              const i = cursor.current
              const offsets: Record<string, number> = {
                ArrowLeft: i - 7, ArrowRight: i + 7, ArrowUp: i - 1, ArrowDown: i + 1,
                Home: 0, End: heat.cells.length - 1,
              }
              if (event.key === 'Escape') hideTip()
              if (Object.hasOwn(offsets, event.key)) {
                event.preventDefault()
                inspect(offsets[event.key])
              }
            }}
            onBlur={hideTip}
          >
            {cellNodes}
          </div>
          {/* 读屏用户聚焦热力图时也能听到当天分数（tooltip 本身是 aria-hidden）。 */}
          <span className="sr-only" role="status" aria-live="polite">
            {hit?.cell.label || ''}
          </span>
        </div>
      </div>

      <div className="mt-3 flex flex-wrap items-center justify-between gap-x-4 gap-y-2 text-xs text-dim">
        <span>点选格子或用方向键查看当天得分</span>
        <span className="flex items-center gap-[3px]" aria-hidden="true">
          <span className="mr-0.5">少</span>
          {LEGEND.map((level) => (
            <span key={level} className={'heat-l' + level + ' block h-[11px] w-[11px] rounded-[2px]'} />
          ))}
          <span className="ml-0.5">多</span>
        </span>
      </div>

      {hit && (
        <div ref={tipRef} className="heat-tip" aria-hidden="true">{hit.cell.label}</div>
      )}
    </div>
  )
}
