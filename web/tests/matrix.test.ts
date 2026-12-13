import { describe, expect, it } from 'vitest'
import { initialScale, searchPool, moveInMatrix, layoutMatrix, matrixGroups, modes, type Mode } from '../src/lib/matrix'
import { overviewSets, poolStats } from '../src/lib/stats'
import type { Task } from '../src/lib/types'

const tasks: Task[] = [
  { id: 'a', topic: 'nt', year: '2025' },
  { id: 'b', topic: 'nt', year: 2010 },
  { id: 'c', topic: 'nt', year: 2015, skip_reports: true },
  { id: 'd', topic: 'graphs', year: 2009 },
  { id: 'e', topic: 'new', year: 2020 },
  { id: 'f' },
]
const claims = { b: { status: 'claimed' }, e: { status: 'claimed' } }
const sets = overviewSets({ audited: ['e'] })
const matrix = matrixGroups(tasks, claims, sets.audited, [{ id: 'nt', name: '数论' }, { id: 'graphs' }])

describe('首页审计池矩阵', () => {
  it('窄屏默认减少格数，筛选出小型论文池时显示单篇', () => {
    expect(initialScale(2258, true)).toBe(20)
    expect(initialScale(2258, false)).toBe(10)
    expect(initialScale(110, true)).toBe(1)
    expect(initialScale(600, true)).toBe(5)
    expect(initialScale(601, true)).toBe(10)
    expect(initialScale(10000, false)).toBe(20)
  })

  it('支持全池搜索和分组内查找，保留原始论文下标', () => {
    const list = [{ id: '1234.56789', title: 'Finite fields' }, { id: '1011.1234' }]
    const group = { label: '已审', indices: [1] }
    expect(searchPool(list, undefined, ' fields ')).toEqual([0])
    expect(searchPool(list, undefined, 'https://arxiv.org/abs/1234.56789')).toEqual([0])
    expect(searchPool(list, group, 'ArXiv:1011.1234')).toEqual([1])
    expect(searchPool(list, undefined, 'https://arxiv.org/pdf/1234.56789v2.pdf#page=2')).toEqual([0])
    expect(searchPool([{ id: 'math/9307229' }], undefined, 'https://arxiv.org/abs/math/9307229v3')).toEqual([0])
    expect(searchPool(list, group, 'Finite')).toEqual([])
    expect(searchPool(list, group, '')).toEqual([1])
  })

  it('可跨标题、方向与年份组合检索，仍受分组限制', () => {
    const list = [{ id: '2103.14626', title: 'Finite field codes', year: 2021 }, { id: '2103.14000', title: 'Codes' }]
    const topics = ['编码理论', '其他数学']
    expect(searchPool(list, undefined, '编码 2021 CODES', topics)).toEqual([0])
    expect(searchPool(list, undefined, 'codes  finite', topics)).toEqual([0])
    expect(searchPool(list, { label: '已审', indices: [1] }, '编码', topics)).toEqual([])
  })

  it('已审优先于领取，四种状态与首页统计一致', () => {
    const pool = poolStats(tasks, claims, sets)
    expect(matrix.status.map(g => g.indices.length)).toEqual([pool.audited, pool.doing, pool.open, pool.other])
    expect(matrix.status[0].indices).toEqual([4])
    expect(matrix.status[1].indices).toEqual([1])
  })

  it('包含年份分界、未知年份与未归类方向', () => {
    expect(matrix.year.map(g => g.indices)).toEqual([[3], [1], [2], [4], [0], [5]])
    expect(matrix.topic.at(-1)).toEqual({ label: '未归类', indices: [4, 5] })
  })

  it('全部视图保留论文顺序，状态视图按图例顺序重排', () => {
    expect(layoutMatrix(matrix.all, 300, 160, 'all')[0].x).toBe(0)
    const regrouped = layoutMatrix(matrix.status, 300, 160, 'status')
    expect(regrouped[4]).toMatchObject({ group: 0, x: 0, y: 0 })
    expect(regrouped[0].x).toBeGreaterThan(0)
  })

  it.each(Object.keys(modes) as Mode[])('%s 重排后每篇论文恰好一格，桌面和移动端均无重叠和越界', mode => {
    const groups = matrix[mode]
    expect(groups.flatMap(g => g.indices).sort()).toEqual([0, 1, 2, 3, 4, 5])
    for (const [width, height] of [[622, 291], [280, 153]]) {
      const cells = layoutMatrix(groups, width, height, mode)
      expect(cells).toHaveLength(tasks.length)
      cells.forEach(({ x, y, size, group }, i) => {
        expect(groups[group].indices).toContain(i)
        expect(size).toBeGreaterThan(0)
        expect(x >= 0 && y >= 0 && x + size <= width + 1e-6 && y + size <= height + 1e-6).toBe(true)
        for (const other of cells.slice(i + 1)) {
          expect(Math.max(Math.abs(other.x - x), Math.abs(other.y - y))).toBeGreaterThanOrEqual(size)
        }
      })
    }
  })

  it.each(Object.keys(modes) as Mode[])('%s 放大后不合并不同分组，尾格与图例计数一致', mode => {
    const groups = matrix[mode]
    for (const perCell of [1, 5, 10, 20]) {
      const cells = layoutMatrix(groups, 622, 291, mode, perCell)
      groups.forEach(({ indices }, group) => {
        const tiles = cells.filter(cell => cell.group === group)
        expect(tiles).toHaveLength(Math.ceil(indices.length / perCell))
        expect(tiles.flatMap(c => indices.slice(c.offset, c.offset + c.count))).toEqual(indices)
        expect(tiles.reduce((sum, cell) => sum + cell.count, 0)).toBe(indices.length)
        expect(tiles.every(cell => cell.count > 0 && cell.count <= perCell)).toBe(true)
      })
    }
  })

  it('小分组独立可见，切换比例不改变矩阵的论文总数', () => {
    const groups = [
      { label: '已审', indices: Array.from({ length: 21 }, (_, i) => i + 1) },
      { label: '进行中', indices: [0, 22, 23, 24, 25, 26, 27] },
    ]
    const all = layoutMatrix(groups, 330, 160, 'all', 10)
    const status = layoutMatrix(groups, 330, 160, 'status', 10)
    expect(all[0]).toMatchObject({ group: 1, count: 7, x: 0 })
    expect(status[0]).toMatchObject({ group: 1, count: 7 })
    expect(status.map(cell => cell.count)).toEqual([7, 10, 10, 1])
    expect(status[0].y).toBeGreaterThan(status[1].y)
    expect(status[0].size).toBeGreaterThan(layoutMatrix(groups, 330, 160, 'status', 1)[0].size)
  })

  it.each(['year', 'topic'] as const)('%s 使用整幅图宽，逐格翻阅不丢失论文或跨组', mode => {
    let index = 0
    const groups = [28, 509, 281, 409, 405, 626].map((n, i) => ({
      label: String(i),
      indices: Array.from({ length: n }, () => index++),
    }))
    const cells = layoutMatrix(groups, 350, 189, mode, 10)
    const ordered = [...cells].sort((a, b) => a.x - b.x || a.y - b.y)
    expect(ordered[0].size).toBeGreaterThanOrEqual(13)
    expect(ordered.flatMap(({ group, offset, count }) =>
      groups[group].indices.slice(offset, offset + count),
    )).toEqual(groups.flatMap(g => g.indices))
  })

  it('空数据和不可见的容器不产生格子', () => {
    expect(layoutMatrix([], 600, 300, 'topic')).toEqual([])
    expect(layoutMatrix(matrix.all, 0, 300, 'all')).toEqual([])
    expect(layoutMatrix([{ label: '空', indices: [] }], 600, 300, 'year')).toEqual([])
  })
})

describe('审计池键盘浏览', () => {
  it.each(Object.keys(modes) as Mode[])('%s 按画面位置而非数据次序移动', mode => {
    const cells = layoutMatrix(matrix[mode], 400, 250, mode, 1)
    const start = moveInMatrix(cells, undefined, 'Home')!
    const last = moveInMatrix(cells, start, 'End')!
    expect(start).toMatchObject({ x: 0, y: 0 })
    const right = moveInMatrix(cells, start, 'ArrowRight')!
    const down = moveInMatrix(cells, start, 'ArrowDown')!
    expect(right.x).toBeGreaterThan(start.x)
    expect(down.y).toBeGreaterThan(start.y)
    expect(moveInMatrix(cells, right, 'ArrowLeft')).toBe(start)
    expect(moveInMatrix(cells, down, 'ArrowUp')).toBe(start)
    expect(moveInMatrix(cells, last, 'ArrowRight')).toBe(last)
    expect(moveInMatrix(cells, last, 'ArrowDown')).toBe(last)
  })
  it('缺格时停在边缘，空布局不选择', () => {
    const cells = layoutMatrix([{ label:'test', indices:[0,1,2,3,4] }], 300, 200, 'all')
    expect(moveInMatrix(cells, cells[2], 'ArrowDown')).toBe(cells[2])
    expect(moveInMatrix([], undefined, 'Home')).toBeUndefined()
  })
})
