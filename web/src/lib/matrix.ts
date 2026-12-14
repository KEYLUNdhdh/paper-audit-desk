import type { Claim, Direction, Task } from './types'
import { poolState, type PoolState } from './stats'
import { num, paperQuery } from './format'

export const modes = { all: '全部', status: '状态', topic: '方向', year: '年份' }
export type Mode = keyof typeof modes

export const cellSizes = [1, 5, 10, 20] as const

// Aim for about 120 tiles on a phone and 240 on a wider screen. Small
// filtered pools can show individual papers without filling a grid with gaps.
export function initialScale(total: number, narrow: boolean): number {
  const capacity = narrow ? 120 : 240
  return cellSizes.find(size => total <= capacity * size) ?? 20
}

export const states: Record<PoolState, string> = {
  audited: '已审', doing: '进行中', open: '可领取', other: '其他',
}

export interface MatrixGroup {
  label: string
  indices: number[]
}

const years = ['2010 年前', '2010–14', '2015–19', '2020–24', '2025 年起', '年份未知']

function yearLabel(year: number) {
  if (!year) return years[5]
  return years[year < 2010 ? 0 : year < 2015 ? 1 : year < 2020 ? 2 : year < 2025 ? 3 : 4]
}

/** “全部论文”保持审计池原序；选了分组则只在该组中检索。 */
export function searchPool(tasks: Task[], group: MatrixGroup | undefined, query: string, topics?: string[]) {
  const indices = group ? group.indices : tasks.map((_, i) => i)
  const q = paperQuery(query)
  if (!q) return indices
  const words = q.split(/\s+/)
  return indices.filter(i => {
    const task = tasks[i]
    const text = [task.id, task.title, task.year, topics?.[i]].join(' ').toLowerCase()
    return words.every(word => text.includes(word))
  })
}

/** 保留每篇论文在 tasks 里的下标，切换分组时同一方格移到新位置。 */
export function matrixGroups(tasks: Task[], claims: Record<string, Claim>, audited: Set<string>, dirs: Direction[],
                             unreviewedOwners?: ReadonlyMap<string, string>) {
  const names = new Map(dirs.map(d => [d.id, d.name || d.id]))
  const groups = (labels: string[], labelFor: (t: Task) => string): MatrixGroup[] => {
    const buckets = new Map(labels.map(label => [label, [] as number[]]))
    tasks.forEach((task, i) => {
      const label = labelFor(task)
      if (!buckets.has(label)) buckets.set(label, [])
      buckets.get(label)!.push(i)
    })
    return Array.from(buckets, ([label, indices]) => ({ label, indices }))
  }
  const status = groups(Object.values(states), task => states[poolState(task, claims, audited, unreviewedOwners)])
  return {
    all: status,
    status,
    topic: groups([...names.values()], task => names.get(task.topic || '') || '未归类'),
    year: groups(years, task => yearLabel(num(task.year))),
  }
}

export interface Cell {
  x: number
  y: number
  size: number
  group: number
  count: number
  /** 在所属分组中的起始下标，始终与本格实际篇目一致。 */
  offset: number
}

/** 只合并同组论文，末格保留实际篇数。以首篇在 tasks 中的顺序作为重排动画的起点。 */
export function layoutMatrix(groups: MatrixGroup[], width: number, height: number, mode: Mode, perCell = 1): Cell[] {
  if (!groups.length || width <= 0 || height <= 0 || !Number.isInteger(perCell) || perCell < 1) return []
  const byColumn = mode === 'topic' || mode === 'year'
  const counts = groups.map(group => Math.ceil(group.indices.length / perCell))
  const count = counts.reduce((a, b) => a + b, 0)
  if (!count) return []

  const ideal = Math.sqrt(count * width / height)
  // 比较理想列数左右两种排布，让末行尽量填满且不缩小方格。
  const lower = Math.max(1, Math.floor(ideal))
  const pitch = (columns: number) => Math.min(width / columns, height / Math.ceil(count / columns))
  const cols = pitch(lower + 1) > pitch(lower) ? lower + 1 : lower
  const rows = Math.ceil(count / cols)
  const step = Math.min(width / cols, height / rows)
  const size = step * (perCell === 1 ? .76 : .84)
  let cursor = 0

  const tiles = groups.flatMap(({ indices }, group) =>
    Array.from({ length: counts[group] }, (_, i) => ({
      first: indices[i * perCell],
      offset: i * perCell,
      group,
      count: Math.min(perCell, indices.length - i * perCell),
      slot: cursor++,
    })),
  )
  tiles.sort((a, b) => a.first - b.first)
  return tiles.map(({ group, count, slot, offset }, index) => {
    // 方向和年份按列读，色块顺序与下方占比条相同。所有视图共用整幅版心。
    const n = mode === 'all' ? index : slot
    const col = byColumn ? Math.floor(n / rows) : n % cols
    const row = byColumn ? n % rows : Math.floor(n / cols)
    return {
      x: col * (width - size) / Math.max(1, cols - 1),
      y: row * (height - size) / Math.max(1, rows - 1),
      size,
      offset,
      group,
      count,
    }
  })
}

/** The canvas paints in paper order. Keyboard movement follows the visible grid,
 *  including the shorter final row or column in a grouped view. */
export function moveInMatrix(cells: Cell[], current: Cell | undefined, key: string) {
  if (!cells.length) return
  const byRow = (a: Cell, b: Cell) => a.y - b.y || a.x - b.x
  if (key === 'End') return cells.reduce((a, b) => byRow(a,b) > 0 ? a : b)
  if (key === 'Home' || !current) return cells.reduce((a, b) => byRow(a,b) < 0 ? a : b)
  const horizontal = key === 'ArrowLeft' || key === 'ArrowRight'
  const sign = key === 'ArrowLeft' || key === 'ArrowUp' ? -1 : 1
  let best = current
  let distance = Infinity
  for (const cell of cells) {
    if (horizontal ? cell.y !== current.y : cell.x !== current.x) continue
    const delta = sign * (horizontal ? cell.x - current.x : cell.y - current.y)
    if (delta > 0 && delta < distance) {
      best = cell
      distance = delta
    }
  }
  return best
}
