/// <reference types="node" />
import { readFile } from 'node:fs/promises'
import { fileURLToPath } from 'node:url'
import { describe, expect, it } from 'vitest'
import { AI4MATH_NOTE, FAME_EXAMPLES, SCORE_KINDS, SCORE_RULES, compositionFor, shownTotal } from '../src/lib/score'
import { bountyOf, num } from '../src/lib/format'
import type { LeaderboardEntry, LeanCredit } from '../src/lib/types'

const load = async <T>(name: string): Promise<T> =>
  JSON.parse(
    await readFile(fileURLToPath(new URL(`../../data/${name}.json`, import.meta.url)), 'utf8'),
  ) as T

const credits: LeanCredit[] = [
  { user: 'alice', kind: 'audit', count: 2, points: 40, source: 'desk' },
  { user: 'alice', kind: 'problem', count: 1, points: 99, source: 'desk' },
  { user: 'alice', kind: 'main', count: 1, points: 30, source: 'desk' },
  { user: 'alice', kind: 'problem_misprint', count: 1, points: 5, source: 'desk' },
  { user: 'bob', kind: 'audit', count: 1, points: 20, source: 'desk' },
]

describe('score rules', () => {
  it('lists the unified rules first and keeps the historical kinds', () => {
    expect(SCORE_KINDS.slice(0, 6).map((k) => k.kind)).toEqual(['audit', 'main', 'problem', 'problem_misprint', 'peer', 'correct'])
    expect(SCORE_KINDS.find((k) => k.kind === 'peer')).toMatchObject({ label: '复核', unit: '篇', base: 10 })
    expect(SCORE_KINDS.find((k) => k.kind === 'problem')).toMatchObject({ label: '找到问题', unit: '篇', base: 30 })
    expect(SCORE_KINDS.find((k) => k.kind === 'audit')).toMatchObject({ label: '审完一篇', unit: '篇', base: 20 })
    // 指出形式化写错 2026-12-13 起不计分，之前的明细作为旧分项照常显示
    expect(SCORE_KINDS.find((k) => k.kind === 'correct')).toMatchObject({ label: '指出形式化写错（旧）', base: 15 })
    for (const kind of ['prove', 'formalise', 'refute', 'second', 'review', 'equiv', 'refute_misprint', 'second_misprint']) {
      expect(SCORE_KINDS.some((k) => k.kind === kind), kind).toBe(true)
    }
  })

  it('publishes five per-paper rules, all times the fame multiplier', () => {
    expect(SCORE_RULES).toHaveLength(5)
    expect(SCORE_RULES.map((r) => r.points)).toEqual(['20 × 倍数', '+30 × 倍数', '+30 × 倍数', '+5 × 倍数', '+10 × 倍数'])
  })

  it('keeps FAME_EXAMPLES consistent with bountyOf up to 50', () => {
    expect(FAME_EXAMPLES).toEqual([
      { cites: 100, mult: 3.3 },
      { cites: 1000, mult: 10.5 },
      { cites: 3600, mult: 20 },
      { cites: 10000, mult: 33.3 },
      { cites: 22500, mult: 50 },
    ])
    for (const { cites, mult } of FAME_EXAMPLES) {
      expect(bountyOf(cites)).toBe(mult)
    }
  })
})

describe('compositionFor', () => {
  it('aggregates by kind, sorts by points and sums the total', () => {
    const comp = compositionFor(credits, 'alice')
    expect(comp.estimated).toBe(false)
    expect(comp.parts.map((p) => p.kind)).toEqual(['problem', 'audit', 'main', 'problem_misprint'])
    expect(comp.parts[0]).toMatchObject({ label: '找到问题', unit: '篇', count: 1, points: 99 })
    expect(comp.parts[1]).toMatchObject({ label: '审完一篇', unit: '篇', count: 2, points: 40 })
    expect(comp.parts[3]).toMatchObject({ label: '找到问题（基础分：笔误、轻微或待定性）', unit: '篇', count: 1, points: 5 })
    expect(comp.total).toBe(174)
    expect(comp.parts.reduce((sum, p) => sum + p.points, 0)).toBe(comp.total)
  })

  it('prefers leaderboard.lean counts over partial credit counts', () => {
    const comp = compositionFor(credits, 'alice', { audit: 4 })
    expect(comp.parts.find((p) => p.kind === 'audit')?.count).toBe(4)
    expect(comp.parts.find((p) => p.kind === 'main')?.count).toBe(1)
  })

  it('knows every kind that appears in lean_credits.json', async () => {
    // 未知 kind 会被静默跳过，明细合计就和榜单总分对不上了；新加计分动作时先在此处登记。
    const creditsJson = await load<LeanCredit[]>('lean_credits')
    const known = new Set(SCORE_KINDS.map((k) => k.kind))
    const unknown = [...new Set(creditsJson.map((c) => String(c.kind)))].filter((k) => !known.has(k))
    expect(unknown).toEqual([])
  })

  it('ignores unknown kinds', () => {
    const comp = compositionFor([{ user: 'alice', kind: 'teleport', count: 1, points: 999 }], 'alice')
    expect(comp.parts).toEqual([])
    expect(comp.total).toBe(0)
  })

  it('keeps AI4math credits out of the score; they only live in early_points', () => {
    const mixed: LeanCredit[] = [
      { user: 'alice', kind: 'prove', count: 1, points: 3, source: 'desk' },
      { user: 'alice', kind: 'prove', count: 28, points: 112, source: 'AI4math' },
      { user: 'alice', kind: 'refute', count: 5, points: 150, source: 'AI4math' },
    ]
    const comp = compositionFor(mixed, 'alice')
    expect(comp.estimated).toBe(false)
    expect(comp.parts.map((p) => p.kind)).toEqual(['prove'])
    expect(comp.total).toBe(3)
    expect(comp.total).toBeLessThan(3 + 112 + 150)
    expect(AI4MATH_NOTE).toContain('early_points')
  })

  it('returns empty for an empty user or missing credits', () => {
    expect(compositionFor(credits, '')).toMatchObject({ parts: [], total: 0 })
    expect(compositionFor(null, 'alice')).toMatchObject({ parts: [], total: 0 })
    expect(compositionFor(undefined, 'alice')).toMatchObject({ parts: [], total: 0 })
  })

  it('falls back to lean × base points and flags the estimate', () => {
    const comp = compositionFor([], 'alice', { problem: 1, formalise: 2, prove: 3 })
    expect(comp.estimated).toBe(true)
    expect(comp.parts.map((p) => [p.kind, p.points])).toEqual([
      ['problem', 30],
      ['prove', 24],
      ['formalise', 10],
    ])
    expect(comp.total).toBe(64)
  })

  it('shows the leaderboard points as the total in estimate mode', async () => {
    const estimated = compositionFor([], 'alice', { formalise: 2, prove: 3 })
    expect(estimated.estimated).toBe(true)
    expect(estimated.total).toBe(34) // 折算只作参考
    expect(shownTotal(estimated, 38)).toBe(38)

    const creditsJson = await load<LeanCredit[]>('lean_credits')
    const board = await load<LeaderboardEntry[]>('leaderboard')
    const entry = board.find((b) => b.user === 'lizaixi01')
    expect(entry).toBeTruthy()
    const exact = compositionFor(creditsJson, 'lizaixi01', entry?.lean)
    expect(shownTotal(exact, entry?.points)).toBe(num(entry?.points))
  })

  it('parts sum to leaderboard points for every scored user', async () => {
    const creditsJson = await load<LeanCredit[]>('lean_credits')
    const board = await load<LeaderboardEntry[]>('leaderboard')
    const scored = board.filter((b) => num(b.points) > 0)
    expect(scored.length).toBeGreaterThan(0)
    for (const entry of scored) {
      const comp = compositionFor(creditsJson, entry.user, entry.lean)
      expect(comp.estimated, entry.user).toBe(false)
      expect(comp.total, entry.user).toBe(num(entry.points))
      expect(comp.parts.reduce((sum, p) => sum + p.points, 0), entry.user).toBe(num(entry.points))
    }
  })

  it('counts confirmed problems and misprints in the composition', async () => {
    const creditsJson = await load<LeanCredit[]>('lean_credits')
    const board = await load<LeaderboardEntry[]>('leaderboard')
    for (const kind of ['problem', 'problem_misprint']) {
      const entry = board.find((b) => num(b.lean?.[kind]) > 0)
      expect(entry, kind).toBeTruthy()
      const comp = compositionFor(creditsJson, entry?.user || '', entry?.lean)
      expect(comp.parts.find((p) => p.kind === kind), kind).toBeTruthy()
    }
  })

  it('keeps early_points as an honor record outside the composition', async () => {
    const creditsJson = await load<LeanCredit[]>('lean_credits')
    const board = await load<LeaderboardEntry[]>('leaderboard')
    const entry = board.find((b) => num(b.early_points) > 0)
    expect(entry, '需要一条早期贡献记录').toBeTruthy()
    const comp = compositionFor(creditsJson, entry?.user || '', entry?.lean)
    expect(comp.total).toBe(num(entry?.points))
    expect(comp.total).toBeLessThan(num(entry?.points) + num(entry?.early_points))
    // 早期贡献者可能只有历史明细、当前 lean 里没有 formalise；缺失即 0，不能让断言变成 undefined。
    expect(comp.parts.find((p) => p.kind === 'formalise')?.count ?? 0, entry?.user).toBe(num(entry?.lean?.formalise))
  })
})
