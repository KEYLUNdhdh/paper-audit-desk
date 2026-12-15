import type { Claim, Finding, LeaderboardEntry, LeanClaim, LeanData, Overview, Task } from './types'
import { bool, num, str, term } from './format'
import { isLeanDone, isOpen } from './desk'

/**
 * 全站统计只从这里算，各页不要自己再数一遍。口径：
 * - 已审：至少一条人写的 Lean 命题审核通过（冻结、证明成立或证伪）的论文。
 * - 进行中：有人领着（claims 里 status=claimed）。
 * - 可领取：尚无正式归属、领取记录允许（isOpen）且没标「暂时没法形式化」。
 * - 其他：已有归属（整篇交过、但还没有命题过审，含等审和审核没通过被搁着的，见 overview.owned_unreviewed），
 *   旧流程审过、还没有 Lean 的，或标了「暂时没法形式化」的。
 * - 找到问题：Lean 证伪、第二版等价、没人异议、定性是实质性（笔误和轻微问题不算；含还在等自动关卡的。积分不同：等关卡期间只记基础分，关卡判实质性并通过后才补到「找到问题」那档），
 *   按走到哪一步分已公示 / 等 AI 复核（过了自动关卡就公示，没有公示期）；早期结果（AI4math，findings.json 里 source 不是 desk）算进已公示，early 单独给出它的篇数。
 * - 确认有问题（Lean 页 KPI）：isLeanDone，即上面「已公示」那一档。
 * 审计台 AI 写的第二版（status=second）只用来证等价，不算命题。
 * 首页和加入页不加载 lean.json：同一口径由 tools/lean_desk.py overview() 算好写进 overview.json，
 * 用 overviewSets 读。
 */

export type PoolState = 'audited' | 'doing' | 'open' | 'other'

const REVIEWED = new Set(['frozen', 'proved', 'refuted'])

const humanClaims = (lean?: LeanData | null): LeanClaim[] =>
  Object.values(lean?.claims || {}).filter((c) => str(c.status) !== 'second')

/** 通过审核的 Lean 命题（冻结、证明成立、证伪）。 */
export const reviewedClaims = (lean?: LeanData | null): LeanClaim[] =>
  humanClaims(lean).filter((c) => REVIEWED.has(str(c.status)))

/** 已审论文：至少有一条通过审核的 Lean 命题。 */
export const auditedPapers = (lean?: LeanData | null): Set<string> =>
  new Set(reviewedClaims(lean).map((c) => c.paper))

/** Lean 确认有问题的命题。 */
export const confirmedClaims = (lean?: LeanData | null): LeanClaim[] =>
  humanClaims(lean).filter((c) => isLeanDone(c, lean))

export const confirmedPapers = (lean?: LeanData | null): Set<string> =>
  new Set(confirmedClaims(lean).map((c) => c.paper))

export interface PaperSets {
  audited: Set<string>
  ownedUnreviewed: Map<string, string>
  /** 找到问题的论文：本台流程 found（各阶段）加早期结果。 */
  problems: Set<string>
}

export interface ProblemStages {
  /** 已公示，含早期结果。 */
  published: number
  pending: number
  early: number
  total: number
}

/** 早期结果：findings.json 里不是本台流程产生的论文。 */
export const earlyPapers = (findings?: Finding[] | null): string[] =>
  [...new Set((findings || []).filter((f) => str(f.source) !== 'desk').map((f) => f.paper))]

export const overviewSets = (ov?: Overview | null, early: string[] = []): PaperSets => ({
  audited: new Set((ov?.audited || []).map(String)),
  ownedUnreviewed: new Map(Object.entries(ov?.owned_unreviewed || {})),
  problems: new Set([...(ov?.found || []).map((f) => String(f.paper)), ...early]),
})

/** 找到问题的论文按阶段数；早期结果已在 found 里的不重复算。旧数据里的 publishing（以前的公示期）也算已公示。 */
export function problemStages(ov?: Overview | null, early: string[] = []): ProblemStages {
  const found = ov?.found || []
  const seen = new Set(found.map((f) => String(f.paper)))
  const pending = found.filter((f) => f.stage === 'pending').length
  const e = early.filter((p) => !seen.has(p)).length
  return { published: found.length - pending + e, pending, early: e, total: found.length + e }
}

export function poolState(task: Task, claims: Record<string, Claim>, audited: Set<string>,
                          ownedUnreviewed?: ReadonlyMap<string, string>): PoolState {
  if (audited.has(task.id)) return 'audited'
  if (claims[task.id]?.status === 'claimed') return 'doing'
  // 已有归属：不能再整篇领，也不是「在做」，归入其他。
  if (ownedUnreviewed?.has(task.id)) return 'other'
  // tasks.json 存报告数组，旧快照也可能只有布尔标记。
  const reports = task.skip_reports
  const skipped = Array.isArray(reports) ? reports.length > 0 : bool(reports)
  if (isOpen(claims, task.id) && !skipped) return 'open'
  return 'other'
}

export interface PoolCounts {
  total: number
  audited: number
  doing: number
  open: number
  other: number
  /** 找到问题的论文数（只数在审计池里的）。 */
  problems: number
}

const zero = (): PoolCounts => ({ total: 0, audited: 0, doing: 0, open: 0, other: 0, problems: 0 })

export interface PoolStats extends PoolCounts {
  byTopic: Record<string, PoolCounts>
  /** 按方向列出正在领论文（status=claimed）的人（去重、按名字排序）；已有归属的人不算在做。 */
  doingUsers: Record<string, string[]>
}

export function poolStats(tasks: Task[], claims: Record<string, Claim>, sets: PaperSets): PoolStats {
  const { audited, ownedUnreviewed, problems: bad } = sets
  const all: PoolStats = { ...zero(), byTopic: {}, doingUsers: {} }
  for (const task of tasks) {
    const topic = str(task.topic)
    const row = (all.byTopic[topic] ||= zero())
    const state = poolState(task, claims, audited, ownedUnreviewed)
    for (const r of [all, row]) {
      r.total += 1
      r[state] += 1
      if (bad.has(task.id)) r.problems += 1
    }
    const user = str(claims[task.id]?.user)
    if (state === 'doing' && user) {
      const list = (all.doingUsers[topic] ||= [])
      if (!list.some((u) => term(u) === term(user))) list.push(user)
    }
  }
  Object.values(all.doingUsers).forEach((list) => list.sort((a, b) => a.localeCompare(b)))
  return all
}

/** 参与者：有 Lean 分的人，加上正在领题的人。 */
export function participants(leaderboard: LeaderboardEntry[], claims: Record<string, Claim>): number {
  const users = new Set<string>()
  leaderboard.forEach((b) => { if (b.user && num(b.points) > 0) users.add(term(b.user)) })
  Object.values(claims).forEach((c) => { if (c.user && c.status === 'claimed') users.add(term(c.user)) })
  return users.size
}
