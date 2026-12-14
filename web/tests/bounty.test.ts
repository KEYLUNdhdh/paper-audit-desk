import { describe, expect, it } from 'vitest'
import { bountyEntries, bountyTail, directionName } from '../src/lib/bounty'
import { claimPrompt } from '../src/lib/site'
import type { Claim, Direction, Task } from '../src/lib/types'

const task = (id: string, citations: number | string, extra: Partial<Task> = {}): Task => ({
  id,
  title: id + ' 的标题',
  citations,
  ...extra,
})

describe('bountyEntries 候选集', () => {
  it('排除已领取的题目，保留待交叉复核与有历史线索的题目', () => {
    const claims: Record<string, Claim> = {
      claimed: { status: 'claimed' },
      check: { status: 'check' },
      leads: { status: 'done', leads: [{ severity: '轻微' }] },
      done: { status: 'done' },
    }
    const tasks = [task('claimed', 500), task('check', 30), task('leads', 20), task('done', 10)]
    expect(bountyEntries(tasks, claims).map((r) => r.id)).toEqual(['check', 'leads'])
  })

  it('排除 skip_reports：布尔值与 "True" 字符串都算', () => {
    const tasks = [
      task('a', 10, { skip_reports: true }),
      task('b', 30, { skip_reports: 'True' }),
      task('c', 20, { skip_reports: 'False' }),
    ]
    expect(bountyEntries(tasks, {}).map((r) => r.id)).toEqual(['c'])
  })

  it('空数据返回空数组', () => {
    expect(bountyEntries([], {})).toEqual([])
  })

  it('不修改传入的 tasks 数组', () => {
    const tasks = [task('a', 10), task('b', 90)]
    bountyEntries(tasks, {})
    expect(tasks.map((t) => t.id)).toEqual(['a', 'b'])
  })
})

describe('bountyEntries 排序', () => {
  it('只按引用数排序，有历史线索的不再提前', () => {
    const claims: Record<string, Claim> = {
      'sub-1': { status: 'done', leads: [{ severity: '实质性' }] },
      'minor-50': { status: 'done', leads: [{ severity: '轻微' }] },
    }
    const tasks = [task('free-900', 900), task('minor-50', 50), task('sub-1', 1), task('free-10', 10)]
    expect(bountyEntries(tasks, claims).map((r) => r.id)).toEqual(['free-900', 'minor-50', 'free-10', 'sub-1'])
  })

  it('同级按引用数降序，字符串引用数按数值比较', () => {
    const tasks = [task('a', '99'), task('b', 120), task('c', '50'), task('d', 50)]
    expect(bountyEntries(tasks, {}).map((r) => r.id)).toEqual(['b', 'a', 'c', 'd'])
  })
})

describe('bountyTail 赏金与状态标记', () => {
  it('历史线索优先，标签是朱砂色', () => {
    expect(bountyTail({ status: 'done', leads: [{ severity: '实质性' }, { severity: '笔误' }] }, 500)).toEqual({
      label: '历史线索 2 条',
      tone: 'vermilion',
    })
  })

  it('赏金是琥珀色，带审完加主定理大约的分', () => {
    expect(bountyTail(undefined, 100)).toEqual({ label: '赏金 ×3.3 · 约 165 分', tone: 'amber' })
    expect(bountyTail(undefined, 50)).toEqual({ label: '赏金 ×2.4 · 约 120 分', tone: 'amber' })
    expect(bountyTail(undefined, 3, true)).toEqual({ label: '赏金 ×20 · 约 1000 分', tone: 'amber' })
    expect(bountyTail(undefined, 3600)).toEqual({ label: '赏金 ×20 · 约 1000 分', tone: 'amber' })
    expect(bountyTail(undefined, 10000)).toEqual({ label: '赏金 ×33.3 · 约 1665 分', tone: 'amber' })
    expect(bountyTail(undefined, 17078, true)).toEqual({ label: '赏金 ×43.6 · 约 2180 分', tone: 'amber' })
    expect(bountyTail(undefined, 1e6)).toEqual({ label: '赏金 ×50 · 约 2500 分', tone: 'amber' })
  })

  it('待交叉复核是琥珀色，其余可领取是矿物绿', () => {
    expect(bountyTail({ status: 'check' }, 9)).toEqual({ label: '待交叉复核', tone: 'amber' })
    expect(bountyTail(undefined, 9)).toEqual({ label: '可领取', tone: 'mineral' })
    expect(bountyTail({ status: 'done' }, 0)).toEqual({ label: '可领取', tone: 'mineral' })
  })

  it('行数据带上引用数与尾标', () => {
    const [row] = bountyEntries([task('x', '120')], {})
    expect(row.citations).toBe(120)
    expect(row.tail).toEqual({ label: '赏金 ×3.7 · 约 185 分', tone: 'amber' })
  })
})

describe('directionName', () => {
  const dirs: Direction[] = [{ id: 'seq', name: '序列与密码函数' }]

  it('按 topic 取方向名', () => {
    expect(directionName(dirs, 'seq')).toBe('序列与密码函数')
  })

  it('找不到时返回空串', () => {
    expect(directionName(dirs, 'nope')).toBe('')
    expect(directionName(dirs, undefined)).toBe('')
  })
})

describe('bountyEntries 醒目标签', () => {
  it('带出 spotlight，缺省为空串', () => {
    const rows = bountyEntries([task('a', 10, { spotlight: '陶哲轩' }), task('b', 5)], {})
    expect(rows.map((r) => [r.id, r.spotlight])).toEqual([
      ['a', '陶哲轩'],
      ['b', ''],
    ])
  })

  it('标签不影响排序：仍按引用数', () => {
    const tasks = [task('famous-10', 10, { spotlight: '里程碑 · X' }), task('plain-90', 90)]
    expect(bountyEntries(tasks, {}).map((r) => r.id)).toEqual(['plain-90', 'famous-10'])
  })

  it('高引里程碑论文按实际更高倍数算赏金，不封死在 ×20', () => {
    const [row] = bountyEntries([task('math/0409186', 17078, { spotlight: '里程碑 · X' })], {})
    expect(row.tail).toEqual({ label: '赏金 ×43.6 · 约 2180 分', tone: 'amber' })
  })
})

describe('领题指令', () => {
  it('按赏金榜的引用倍数和里程碑规则展示，不沿用旧倍率上限', () => {
    expect(claimPrompt('A', '标题', 1011, '数论')).toContain('赏金 ×10.6')
    expect(claimPrompt('B', '标题', 3, '编码', true)).toContain('赏金 ×20')
    expect(claimPrompt('C', '标题', 3, '编码')).not.toContain('赏金 ×')
  })

  it('只领取所选题目，先交陈述，冻结后批量交证明或反例', () => {
    const prompt = claimPrompt('math/0404188', '标题', 1011, '数论')
    expect(prompt).toContain('desk.py claim math/0404188 --wait --json')
    expect(prompt).toContain('desk.py prompt math/0404188')
    expect(prompt).toContain('prove_claim_k')
    expect(prompt).toContain('refute_claim_k')
    expect(prompt).toContain('desk.py stuck A<n>.claim_k')
    expect(prompt).not.toContain('meta.json 的 open')
    expect(prompt).toContain('desk.py formalise math/0404188')
    // 两步流程：先交陈述，冻结后再批量交证明，不再要求一次附齐。
    expect(prompt).toContain('desk.py solve A<n> proofs.lean --wait --json')
    expect(prompt).not.toContain('不超过全部命题的三分之一')
  })
})
