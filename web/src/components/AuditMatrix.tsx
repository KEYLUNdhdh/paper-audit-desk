import { useSelectionRail } from '../lib/useSelectionRail'
import { useInView } from '../lib/useInView'
import { useLayoutEffect, useRef, useState } from 'react'
import { ChevronDown, Grid2X2, Table2 } from 'lucide-react'
import { fmtInt, pct } from '../lib/format'
import { cellSizes, initialScale, layoutMatrix, moveInMatrix, modes, type Cell, type MatrixGroup, type Mode } from '../lib/matrix'
import type { Task } from '../lib/types'
import PoolReader from './PoolReader'

type Groups = Record<Mode, MatrixGroup[]>

// 画布只在进场、重排和交互时重绘，避免给数千个格子分别挂过渡和事件。
function MatrixPlot({ groups, tasks, mode, perCell, highlight, onHover, onRead }: {
  tasks: Task[]
  groups: MatrixGroup[]
  mode: Mode
  perCell: number
  highlight: number | null
  onHover: (index: number | null) => void
  onRead: (group: number, offset: number) => void
}) {
  const [canvas, visible] = useInView<HTMLCanvasElement>('0px')
  const positions = useRef<Cell[]>([])
  const targets = useRef<Cell[]>([])
  // Focus scrolling can synthesize pointerleave without any mouse input.
  const keyboard = useRef(false)
  const [tip, setTip] = useState<Cell | null>(null)
  const selected = useRef(highlight)
  const paint = useRef<() => void>(() => {})

  useLayoutEffect(() => {
    if (!visible) return
    const el = canvas.current!
    const ctx = el.getContext('2d')
    if (!ctx) return
    const motion = window.matchMedia('(prefers-reduced-motion: reduce)')
    let frame = 0
    let width = 0
    let height = 0
    let colors: string[] = []

    const recolor = () => {
      const css = getComputedStyle(el)
      colors = groups.map((_, i) => css.getPropertyValue('--cell-' + i).trim() || css.getPropertyValue('--dim'))
      paint.current()
    }

    const draw = (from: Cell[], to: Cell[], elapsed: number) => {
      ctx.clearRect(0, 0, width, height)
      const first = !from.length
      const current = positions.current
      for (let i = 0; i < to.length; i++) {
        const goal = to[i]
        const start = first ? goal : from[i] ?? { ...goal, size: 0 }
        const delay = first ? 260 * (goal.x / width + goal.y / height) : 90 * i / to.length
        const t = Math.min(1, Math.max(0, (elapsed - delay) / (first ? 210 : 330)))
        const k = t * t * (3 - 2 * t)
        const x = start.x + (goal.x - start.x) * k
        const y = start.y + (goal.y - start.y) * k
        const size = (start.size + (goal.size - start.size) * k) * (first ? k : 1)
        const { group, count, offset } = goal
        current[i] = { x, y, size, group, count, offset }
        const alpha = (first ? k : 1) * (selected.current === null || selected.current === group ? 1 : .18)
        const left = t < 1 ? x : Math.round(x)
        const top = t < 1 ? y : Math.round(y)
        const side = t < 1 ? size : Math.max(1, Math.round(size))
        ctx.fillStyle = colors[group]
        if (count < perCell) {
          ctx.globalAlpha = alpha * .15
          ctx.fillRect(left, top, side, side)
        }
        ctx.globalAlpha = alpha
        const filled = side * count / perCell
        if (side >= 10 && ctx.roundRect) {
          ctx.beginPath()
          ctx.roundRect(left, top, filled, side, Math.min(side * .12, filled / 2))
          ctx.fill()
        } else {
          ctx.fillRect(left, top, filled, side)
        }
      }
    }

    const layout = () => {
      const dpr = window.devicePixelRatio || 1
      const w = Math.round(el.clientWidth * dpr)
      const h = Math.round(el.clientHeight * dpr)
      if (!w || !h || (width === w && height === h)) return
      cancelAnimationFrame(frame)
      const from = positions.current
      const resize = width !== 0
      width = el.width = w
      height = el.height = h
      const to = layoutMatrix(groups, width, height, mode, perCell)
      targets.current = to
      setTip(null)
      positions.current = []
      const start = performance.now()
      const duration = from.length ? 420 : 730
      let elapsed = 0
      paint.current = () => draw(from, to, elapsed)
      const tick = (now: number) => {
        elapsed = motion.matches || resize ? duration : now - start
        paint.current()
        if (elapsed < duration) frame = requestAnimationFrame(tick)
      }
      tick(start)
    }

    recolor()
    layout()
    const observer = new ResizeObserver(layout)
    observer.observe(el)
    const theme = new MutationObserver(recolor)
    theme.observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] })
    return () => {
      cancelAnimationFrame(frame)
      observer.disconnect()
      theme.disconnect()
      if (!positions.current.some(cell => cell.size > 0)) positions.current = []
      paint.current = () => {}
    }
  }, [canvas, visible, groups, mode, perCell])

  useLayoutEffect(() => {
    selected.current = highlight
    paint.current()
  }, [highlight])

  const bucket = tip && groups[tip.group]
  const paper = perCell === 1 && bucket && tip ? tasks[bucket.indices[tip.offset]] : null
  function locate(clientX: number, clientY: number) {
    const el = canvas.current!
    const box = el.getBoundingClientRect()
    const x = (clientX - box.left) / box.width
    const y = (clientY - box.top) / box.height
    const hit = positions.current.find(c =>
      Math.abs(x * el.width - c.x - c.size / 2) <= c.size * .6 &&
      Math.abs(y * el.height - c.y - c.size / 2) <= c.size * .6,
    )
    return hit
  }
  function pointTo(cell?: Cell) {
    setTip(cell ?? null)
    if (mode !== 'all') onHover(cell?.group ?? null)
  }
  const el = canvas.current
  const x = tip && el ? (tip.x + tip.size / 2) / el.width : 0
  const y = tip && el ? (tip.y + tip.size / 2) / el.height : 0
  const description = tip && bucket ? bucket.label + '，' + (paper ? paper.id + ' ' + (paper.title || '') :
    '第 ' + (tip.offset + 1) + ' 至 ' + (tip.offset + tip.count) + ' 篇') : ''
  function targetAt(cell?: Cell) {
    return cell && targets.current.find(c => c.offset === cell.offset && c.group === cell.group)
  }
  return (
    <button type="button" className="plot-frame" aria-haspopup="dialog"
      aria-label="浏览审计池论文，用方向键逐格查看，按回车打开论文列表"
      aria-keyshortcuts="ArrowLeft ArrowRight ArrowUp ArrowDown Home End"
      onBlur={() => { keyboard.current = false; pointTo() }}
      onKeyDown={event => {
        if (event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return
        if (event.key === 'Escape') pointTo()
        if (!['ArrowLeft','ArrowRight','ArrowUp','ArrowDown','Home','End'].includes(event.key)) return
        event.preventDefault()
        keyboard.current = true
        pointTo(moveInMatrix(targets.current, tip ?? undefined, event.key))
      }}
      onClick={event => {
        const cell = event.detail ? locate(event.clientX, event.clientY) : tip
        if (event.detail && !cell) return
        const first = highlight !== null && groups[highlight]?.indices.length ? highlight : groups.findIndex(g => g.indices.length)
        setTip(null)
        onHover(null)
        onRead(cell?.group ?? first, cell?.offset ?? 0)
      }}>
      <canvas
        ref={canvas} className="matrix-plot" aria-hidden="true"
        onPointerMove={event => {
          if (event.pointerType === 'touch') return
          keyboard.current = false
          pointTo(targetAt(locate(event.clientX, event.clientY)))
        }}
        onPointerLeave={() => { if (!keyboard.current) pointTo() }}
      />
      <span className="sr-only" role="status">{description}</span>
      {tip && el && (
        <span aria-hidden="true" className="matrix-cursor" style={{
          left: x * 100 + '%', top: y * 100 + '%', width: (tip.size / el.width) * 100 + '%',
        }} />
      )}
      {bucket && tip && (
        <span className="plot-tip" aria-hidden="true" data-right={x > .5} data-low={y > .5}
          style={{ left: pct(x, 1), top: pct(y, 1) }}>
          <b>{paper ? paper.id : '本格 ' + tip.count + ' 篇'} · {bucket.label}</b>
          <span>{paper ? paper.title : '共 ' + fmtInt(bucket.indices.length) + ' 篇，占 ' + pct(bucket.indices.length, tasks.length)}</span>
        </span>
      )}
    </button>
  )
}

export default function AuditMatrix({ data, tasks }: { data: Groups; tasks: Task[] }) {
  const total = tasks.length
  const [mode, setMode] = useState<Mode>('all')
  const rail = useSelectionRail(mode)
  const [hover, setHover] = useState<number | null>(null)
  const [pinned, setPinned] = useState<number | null>(null)
  const [table, setTable] = useState(false)
  // A grid cell is also a page in the reader. Keep the chosen scale stable
  // during rotation and while a paper list is open.
  const [perCell, setPerCell] = useState(() => initialScale(total, window.matchMedia('(max-width: 660px)').matches))
  const [reading, setReading] = useState({ group: 0, offset: 0, query: '' })
  const [readerOpen, setReaderOpen] = useState(false)
  const groups = data[mode]
  const active = hover ?? pinned
  const category = modes[mode === 'all' ? 'status' : mode]
  const keys = Object.keys(modes) as Mode[]

  function groupBy(next: Mode) {
    setHover(null)
    setPinned(null)
    setMode(next)
  }

  return (
    <figure className="audit-chart" data-mode={mode} aria-label="论文审计池分布">
      <div className="matrix-heading">
        <h3>审计池 <strong>{fmtInt(total)}</strong> 篇</h3>
        <button className="matrix-view" type="button" aria-controls="pool-table" aria-expanded={table}
          aria-label={table ? '返回网格' : '查看表格'}
          onClick={() => { setHover(null); setTable(!table) }}>
          {table ? <Grid2X2 size={16} /> : <Table2 size={16} />}
          {table ? '网格' : '表格'}
        </button>
        <div className="matrix-tools">
          <div className="segments" role="group" ref={rail} aria-label="论文分组方式">
            {keys.map(key => (
              <button type="button" key={key} aria-pressed={mode === key} onClick={() => groupBy(key)}>
                {key === 'all' ? '默认' : '按' + modes[key]}
              </button>
            ))}
          </div>
          <label className="matrix-group">
            <select aria-label="论文分组方式" value={mode} onChange={e => groupBy(e.target.value as Mode)}>
              {keys.map(key => (
                <option key={key} value={key}>{key === 'all' ? '默认顺序' : '按' + modes[key] + '分组'}</option>
              ))}
            </select>
            <ChevronDown size={15} aria-hidden="true" />
          </label>
          {!table && (
            <label className="matrix-scale">
              <select aria-label="每格代表的论文篇数" value={perCell} onChange={event => setPerCell(Number(event.target.value))}>
                {cellSizes.map(size => <option key={size} value={size}>每格 {size} 篇</option>)}
              </select>
              <ChevronDown size={15} aria-hidden="true" />
            </label>
          )}
        </div>
      </div>

      {!table && (
        <MatrixPlot key={perCell} tasks={tasks} groups={groups} mode={mode}
          perCell={perCell} highlight={active} onHover={setHover}
          onRead={(group, offset) => { setReading({ group, offset, query: '' }); setReaderOpen(true) }} />
      )}

      <div role="group" aria-label={category === '状态' ? '审计池进度' : '按' + category + '分组'}>
        {table ? (
          <div className="matrix-strip" aria-hidden="true">
            {groups.map(({ label, indices }, i) => (
              <span key={label} style={{ width: pct(indices.length, total, 3), background: 'var(--cell-' + i + ')' }} />
            ))}
          </div>
        ) : (
          <div className="matrix-legend">
            {groups.map(({ label, indices }, i) => {
              const share = pct(indices.length, total)
              const summary = label + ' ' + fmtInt(indices.length) + ' 篇，占 ' + share
              return (
                <button type="button" key={label} aria-pressed={pinned === i} aria-label={summary}
                  data-active={active === i || undefined}
                  onPointerEnter={event => { if (event.pointerType !== 'touch') setHover(i) }}
                  onPointerLeave={() => setHover(null)}
                  onFocus={event => { if (event.target.matches(':focus-visible')) setHover(i) }}
                  onBlur={() => setHover(null)}
                  onClick={() => { setHover(null); setPinned(pinned === i ? null : i) }}
                  title={label === '其他' ? '已有归属（整篇交过、还没有命题过审），旧流程审过但还没有 Lean，或暂时无法形式化' : summary}>
                  <i style={{ background: 'var(--cell-' + i + ')' }} />
                  <span>{label}</span>
                  <b>{fmtInt(indices.length)}</b>
                  {active === i && <span className="legend-share">{share}</span>}
                </button>
              )
            })}
            <span className="sr-only">审计池共 <b>{fmtInt(total)}</b> 篇</span>
          </div>
        )}
      </div>
      <table id="pool-table" hidden={!table}>
        <caption className="sr-only">按{category}统计论文数量与占比</caption>
        <thead><tr><th>{category}</th><th>篇数</th><th>占比</th></tr></thead>
        <tbody>
          {groups.map(({ label, indices }, i) => (
            <tr key={label}>
              <th scope="row"><i style={{ background: 'var(--cell-' + i + ')' }} />{label}</th>
              <td>{fmtInt(indices.length)}</td><td>{pct(indices.length, total)}</td>
            </tr>
          ))}
        </tbody>
      </table>
      <PoolReader groups={groups} statuses={data.status} topics={data.topic} tasks={tasks} perCell={perCell} reading={reading} open={readerOpen}
        onChange={setReading} onClose={() => setReaderOpen(false)} />
    </figure>
  )
}
