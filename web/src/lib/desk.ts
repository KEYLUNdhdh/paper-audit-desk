import type { Claim, LeanClaim, LeanData, Task } from './types'
import { poolState } from './stats'
import { bool, str } from './format'

export const isDoing = (claims: Record<string, Claim>, id: string): boolean => {
  const s = claims[id]?.status
  return s === 'claimed' || s === 'check'
}

export const isOpen = (claims: Record<string, Claim>, id: string): boolean => {
  const c = claims[id]
  return !c || c.status === 'check' || (c.status === 'done' && (c.leads || []).length > 0)
}

export type TagTone = 'vermilion' | 'amber' | 'mineral' | 'neutral' | 'spot'

export interface Tag {
  label: string
  tone: TagTone
}

export function statusTag(claims: Record<string, Claim>, id: string): Tag {
  const c = claims[id]
  // 旧档案只有领取记录，无法据此推断整篇归属或接力资格。
  if (!c) return { label: '暂无领取记录', tone: 'neutral' }
  if (c.status === 'claimed') return { label: '@' + str(c.user) + ' 在做', tone: 'amber' }
  if (c.status === 'check') return { label: '待交叉复核', tone: 'amber' }
  if (c.status === 'done' && (c.leads || []).length) {
    return { label: (c.leads || []).length + ' 条历史线索待形式化', tone: 'amber' }
  }
  return { label: '已审完', tone: 'neutral' }
}

/**
 * 论文详情的状态标签：先按 stats.poolState（和首页、赏金榜同一口径）判断，再用领取记录补细节。
 * 已有归属 = 整篇交过、但还没有命题过审（含等审和审核没通过被搁着的），不说「在做」。
 */
export function paperTag(task: Task | undefined, claims: Record<string, Claim>, audited: Set<string>,
                         ownedUnreviewed: ReadonlyMap<string, string>, id: string): Tag {
  const owner = ownedUnreviewed.get(id)
  if (audited.has(id)) return { label: '已审', tone: 'mineral' }
  if (claims[id]?.status === 'claimed') return statusTag(claims, id)
  if (owner) return { label: '已有归属 · @' + str(owner) + '，还没有命题过审', tone: 'neutral' }
  if (task && poolState(task, claims, audited, ownedUnreviewed) === 'open') return { label: '可领取', tone: 'spot' }
  return statusTag(claims, id)
}

export const own = (a?: { user?: string }, b?: { user?: string }): boolean =>
  str(a?.user).toLowerCase() === str(b?.user).toLowerCase()

/** 等价搭档要算数，对方那条必须已过审或是独立第二版（和 tools/ci.py 的 VALID_PARTNER_STATUSES 同口径）。 */
export const VALID_PARTNER_STATUSES: ReadonlySet<string> = new Set(['second', 'frozen', 'proved', 'refuted'])

export function isConfirmedClaim(c: LeanClaim, lean?: LeanData | null): boolean {
  if (c.status !== 'refuted') return false
  const claims = lean?.claims || {}
  return (c.equiv || []).some((e) => {
    const other = claims[e.other]
    return other && VALID_PARTNER_STATUSES.has(str(other.status)) && !own(other, c)
  })
}

/** 有人对这条确认提出异议（status=open）：公示暂停，不算确认。 */
export const hasOpenReport = (c: LeanClaim): boolean =>
  (c.reports || []).some((r) => str(r.status) === 'open')

/** 开着的只有公示前的自动写法复核（没人提异议）。 */
export const onlyGateReview = (c: LeanClaim): boolean =>
  hasOpenReport(c) && (c.reports || []).every((r) => str(r.status) !== 'open' || !!r.auto)

/**
 * Lean 确认有问题：Lean 证伪 + 独立第二版证明等价 + 没有异议，
 * 并且已通过重算核对（旧记录用 checked）或自动关卡（judge.passed）。过了关卡就公示，没有公示期。
 */
export function isLeanDone(c: LeanClaim, lean?: LeanData | null): boolean {
  if (!isConfirmedClaim(c, lean) || hasOpenReport(c)) return false
  if (c.checked) return true
  return bool(c.judge?.passed)
}

export const LEAN_STATUS: Record<string, Tag> = {
  pending: { label: '待复核', tone: 'neutral' },
  disputed: { label: '有争议', tone: 'amber' },
  frozen: { label: '已冻结 · 可证明或证伪', tone: 'amber' },
  proved: { label: 'Lean 证明成立', tone: 'mineral' },
  refuted: { label: 'Lean 证伪 · 待第二版等价', tone: 'amber' },
  retired: { label: '已作废', tone: 'neutral' },
  second: { label: '审计台 AI 第二版 · 只用来证等价', tone: 'neutral' },
}
