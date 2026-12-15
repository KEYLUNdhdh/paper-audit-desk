import type { LeanCredit, Num } from './types'
import { num, term } from './format'

/** 计分动作的展示元数据；base 是公开规则里的基础分值，只用于明细缺失时折算与规则表。 */
export interface ScoreKind {
  kind: string
  label: string
  unit: string
  base: number
}

/**
 * 规则表顺序：先列统一积分（2026-12-12，按篇给分，全部历史按它重算），
 * 再列历史项——kind 继续保留，旧明细（如 AI4math 导入的）仍要能展示。
 */
export const SCORE_KINDS: readonly ScoreKind[] = [
  { kind: 'audit', label: '审完一篇', unit: '篇', base: 20 },
  { kind: 'main', label: '证出主定理', unit: '篇', base: 30 },
  { kind: 'problem', label: '找到问题', unit: '篇', base: 30 },
  { kind: 'problem_misprint', label: '找到问题（基础分：笔误、轻微或待定性）', unit: '篇', base: 5 },
  { kind: 'peer', label: '复核', unit: '篇', base: 10 },
  { kind: 'correct', label: '指出形式化写错（旧）', unit: '篇', base: 15 },
  { kind: 'prove', label: '证明（旧）', unit: '条', base: 8 },
  { kind: 'formalise', label: '形式化（旧）', unit: '篇', base: 5 },
  { kind: 'refute', label: '证伪（旧）', unit: '篇', base: 20 },
  { kind: 'second', label: '第二版（旧）', unit: '篇', base: 10 },
  { kind: 'review', label: '审核（旧）', unit: '份', base: 2 },
  { kind: 'equiv', label: '等价（旧）', unit: '对', base: 2 },
  { kind: 'refute_misprint', label: '笔误证伪（旧）', unit: '篇', base: 2 },
  { kind: 'second_misprint', label: '笔误第二版（旧）', unit: '篇', base: 1 },
]

const KIND_BY_ID = new Map(SCORE_KINDS.map((k) => [k.kind, k]))

/** 公布给读者的规则文本（与 tools/ci.py 的 LEAN_POINTS 一致），用于「计分规则」抽屉。 */
export interface ScoreRule {
  label: string
  points: string
  unit: string
}

export const SCORE_RULES: readonly ScoreRule[] = [
  { label: '审完一篇论文（大家合起来覆盖全部结论，三分之二以上证明或证伪；按覆盖条数分）', points: '20 × 倍数', unit: '篇' },
  { label: '证出论文的主定理', points: '+30 × 倍数', unit: '篇' },
  { label: '找到论文的问题（Lean 确认，自动关卡定性为实质性；从基础分补到这一档）', points: '+30 × 倍数', unit: '篇' },
  { label: '找到问题的基础分（Lean 确认后先记；定性为笔误或轻微问题就停在这一档；定性只升不降，Lean 确认被撤销时撤回）', points: '+5 × 倍数', unit: '篇' },
  { label: '复核别人的论文（交一份审一份：派给你的命题照原文盲写第二版，并和原版证出等价）', points: '+10 × 倍数', unit: '篇' },
]

/** 倍数的几个参考点（与 bountyOf 一致），用于规则抽屉。 */
export const FAME_EXAMPLES: readonly { cites: number; mult: number }[] = [
  { cites: 100, mult: 3.3 },
  { cites: 1000, mult: 10.5 },
  { cites: 3600, mult: 20 },
  { cites: 10000, mult: 33.3 },
  { cites: 22500, mult: 50 },
]

/** AI4math 早期内部流水线时期的历史记录：明细留在 lean_credits，只作荣誉记录，不进总分。 */
export const AI4MATH_NOTE =
  'AI4math 时期的历史记录按当时 1 分/条计入 early_points，只作荣誉记录；个别人的证明条数与 8 分/条不完全对应。'

export interface ScorePart {
  kind: string
  label: string
  unit: string
  count: number
  points: number
}

export interface Composition {
  parts: ScorePart[]
  total: number
  /** true：lean_credits 缺失或该用户没有明细，按 leaderboard.lean 件数 × 基础分值折算。 */
  estimated: boolean
}

export const EMPTY_COMPOSITION: Composition = { parts: [], total: 0, estimated: false }

const byPoints = (a: ScorePart, b: ScorePart): number =>
  b.points - a.points || b.count - a.count || a.kind.localeCompare(b.kind)

const totalOf = (parts: ScorePart[]): number => parts.reduce((sum, p) => sum + p.points, 0)

/**
 * 页面展示的总分。
 * 有明细时用明细合计（与 leaderboard.points 相等）；降级折算时明细只作参考，
 * 总分仍用榜单上的 points，避免行分与折算合计自相矛盾。
 */
export function shownTotal(composition: Composition, points: Num): number {
  return composition.estimated ? num(points) : composition.total
}

function estimateFromLean(leanCounts?: Record<string, Num> | null): ScorePart[] {
  if (!leanCounts) return []
  const parts: ScorePart[] = []
  for (const info of SCORE_KINDS) {
    const count = num(leanCounts[info.kind])
    if (count <= 0) continue
    parts.push({ kind: info.kind, label: info.label, unit: info.unit, count, points: count * info.base })
  }
  return parts.sort(byPoints)
}

/**
 * 贡献榜一行分数的组成。
 * 权威来源是 data/lean_credits.json（按 user × kind 汇总 points，与 leaderboard.points 完全一致）；
 * source=AI4math 的行是 Lean 流程上线前内部流水线的分，只进 leaderboard.early_points 作荣誉记录，
 * 这里跳过，保证明细合计 == leaderboard.points。
 * 件数优先用 leaderboard.lean（credits 里的 count 在部分记录中缺失），缺失时退回 credits 件数。
 * lean_credits 不可用时，按件数 × 基础分值折算并标记 estimated，页面会注明「按件折算」。
 */
export function compositionFor(
  credits: readonly LeanCredit[] | null | undefined,
  user: string,
  leanCounts?: Record<string, Num> | null,
): Composition {
  const who = term(user)
  if (!who) return EMPTY_COMPOSITION

  const rows = new Map<string, { points: number; count: number }>()
  for (const credit of credits ?? []) {
    if (term(credit.user) !== who) continue
    if (term(credit.source) === 'ai4math') continue // 早期内部流水线的分只作荣誉记录，不进 points
    const info = KIND_BY_ID.get(term(credit.kind))
    if (!info) continue // 未知动作先忽略，等计分规则与页面同步后再展示
    const row = rows.get(info.kind) ?? { points: 0, count: 0 }
    row.points += num(credit.points)
    row.count += num(credit.count)
    rows.set(info.kind, row)
  }

  const parts: ScorePart[] = []
  for (const info of SCORE_KINDS) {
    const row = rows.get(info.kind)
    if (!row || row.points <= 0) continue
    const leanCount = num(leanCounts?.[info.kind])
    const count = leanCount > 0 ? leanCount : row.count > 0 ? row.count : Math.max(1, Math.round(row.points / info.base))
    if (count <= 0) continue
    parts.push({ kind: info.kind, label: info.label, unit: info.unit, count, points: row.points })
  }

  if (parts.length) {
    parts.sort(byPoints)
    return { parts, total: totalOf(parts), estimated: false }
  }

  const estimatedParts = estimateFromLean(leanCounts)
  if (!estimatedParts.length) return EMPTY_COMPOSITION
  return { parts: estimatedParts, total: totalOf(estimatedParts), estimated: true }
}
