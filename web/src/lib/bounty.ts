import type { Claim, Direction, Task } from './types'
import { auditWorth, bountyOf, isLandmark, num, str } from './format'
import type { Tag } from './desk'
import { poolState } from './stats'

export interface BountyEntry {
  task: Task
  id: string
  title: string
  citations: number
  /** 醒目标签（知名作者、里程碑）；没有时为空串。不参与排序。 */
  spotlight: string
  tail: Tag
}

/**
 * 行尾状态：历史线索优先于赏金、待交叉复核与可领取。
 * 顺序与 tools/ci.py 的线索优先口径一致（实质性线索 > 其他线索 > 无线索）。
 */
export function bountyTail(claim: Claim | undefined, citations: number, landmark = false): Tag {
  const leads = claim?.leads || []
  if (leads.length) return { label: `历史线索 ${leads.length} 条`, tone: 'vermilion' }
  const bounty = bountyOf(citations, landmark)
  if (bounty > 1) return { label: `赏金 ×${bounty} · 约 ${auditWorth(bounty)} 分`, tone: 'amber' }
  if (claim?.status === 'check') return { label: '待交叉复核', tone: 'amber' }
  return { label: '可领取', tone: 'mineral' }
}

/** 按 task.topic 从 directions 取方向名；找不到时返回空串，调用方自行省略。 */
export function directionName(directions: Direction[], topic?: string): string {
  const hit = directions.find((d) => d.id === topic)
  return str(hit?.name)
}

/**
 * 赏金榜候选集：和首页「可领取」同一口径（stats.poolState === 'open'）。
 * 排序：只按引用数降序（知名论文优先）；历史线索只在行尾标出，不再提前。
 * 数据有 2000+ 条，调用方必须 useMemo 包住。
 */
export function bountyEntries(tasks: Task[], claims: Record<string, Claim>, audited: Set<string> = new Set(),
                              unreviewedOwners?: ReadonlyMap<string, string>): BountyEntry[] {
  const out: BountyEntry[] = []
  for (const task of tasks) {
    if (poolState(task, claims, audited, unreviewedOwners) !== 'open') continue
    const citations = num(task.citations)
    out.push({
      task,
      id: task.id,
      title: str(task.title),
      citations,
      spotlight: str(task.spotlight),
      tail: bountyTail(claims[task.id], citations, isLandmark(task.spotlight)),
    })
  }
  return out.sort((a, b) => b.citations - a.citations)
}
