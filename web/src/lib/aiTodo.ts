import type { AiUsageRow, LeanData, Proposal } from './types'
import { VALID_PARTNER_STATUSES } from './desk'

/**
 * 审计台 AI 现在排着的活，照搬 tools/ai_desk.py 的 todo()、misformal_todo()、main_todo() 和 sweep() 的两条车道：那边改了规则，这里要一起改。
 * lean.json 里 AI 记的重试次数（ai_review、ai_hunt……）没进 LeanClaim 类型，这里按宽松对象读。
 */
const AI_USER = 'desk-ai'
const TRIES = 3 // 同一件事最多跨几轮巡检重试
/** 交一份审一份（与 tools/lean_desk.py 的 PEER_SECOND 一致）：第二版由参与者交，AI 不再写第二版、找反例，只做不调模型的自动等价和裁判。 */
export const PEER_SECOND = true
/** 冻结也交给复核（lean_desk.PEER_FREEZE）：待审命题等参与者写第二版、证等价；24 小时没人接才轮到 AI 审核。 */
export const PEER_FREEZE = true
/** 一次性清仓（lean_desk.PEER_CUTOFF）：交一份审一份上线前交的形式化照老办法全由审计台 AI 做——待审的立刻审核，
 * 证伪和审计包证明缺第二版的由 AI 盲写、证等价；不派人。已经派出去的复核照旧、AI 不抢。 */
export const PEER_CUTOFF = '2026-12-15T06:49:57Z'
const REVIEW_FALLBACK_HOURS = 24 // lean_desk.REVIEW_FALLBACK_HOURS
const DUTY_HOURS = 24 // lean_desk.DUTY_HOURS：复核租期
const PEER_GRACE_HOURS = 48 // 参与者的第二版交上来后，留给大家证等价的时间；过了才裁判（lean_desk.PEER_GRACE_HOURS）
const HUNT_TRIES = 3 // 找反例：没做完的最多试三轮；AI 判断成立的不再试
const HUNT_PER_PAPER = 5 // 与 ai_desk._cap_hunts 一致，已用掉的名额也算在内
/** 没有巡检记录时的默认每轮配额，和 ai_desk.py 的 LIMITS 一致。 */
const LIMITS: Record<string, number> = { review: 10, misformal: 5, main: 30, cover: 30, hunt: 3, second: 3, differ: 3, judge: 3, screen: 30 }

type Rec = Record<string, any> // eslint-disable-line @typescript-eslint/no-explicit-any

export interface TodoItem {
  id: string
  paper: string
  label: string
  user: string
  issue: number
  /** 并进来的子类的名字（申诉、判两版不同），展开列表里标出来。 */
  tag?: string
}

export type LaneKey = 'fast' | 'slow'

export interface TodoStage {
  key: 'review' | 'judge' | 'misformal' | 'screen' | 'cover' | 'main' | 'hunt' | 'second'
  lane: LaneKey
  label: string
  what: string
  /** 排着等 AI 做的。 */
  items: TodoItem[]
  /** AI 试满次数还没做完、不再做的（要人看）。 */
  gaveUp: number
  /** 只用于找反例：AI 判断命题成立、不再找的（等人用 Lean 证明成立）。 */
  holds?: number
  /** 每轮巡检最多做几件。 */
  limit: number
  /** 按每轮配额清完要几轮。 */
  rounds: number
  /** 并进这一类的子类：审核里的申诉（共用配额）、第二版里的判两版不同（自己的配额）。 */
  sub?: { label: string; count: number; limit?: number }
}

export interface TodoLane {
  key: LaneKey
  label: string
  what: string
  stages: TodoStage[]
  total: number
  /** 这条车道最慢的那一类要几轮清完。 */
  rounds: number
  /** 这条车道最近几轮平均每轮用时（分钟）、花费（元）。 */
  minutesPerRound: number | null
  costPerRound: number | null
}

export interface AiAuthError {
  provider: string
  error: string
  lane: string
  at: string
}

export interface AiTodoModel {
  lanes: TodoLane[]
  /** 两条车道的所有类，按巡检顺序。 */
  stages: TodoStage[]
  total: number
  /** 清完两条车道要花的钱（元）；没有待办，或有活的车道缺花费记录时为 null。 */
  cost: number | null
  remaining: number | null
  lastRound: string | null
  /** 各车道最近一轮出现的渠道不可用（密钥失效或额度用完）；恢复后新一轮无报错即自动消失。 */
  authErrors: AiAuthError[]
}

const tries = (x: Rec | undefined, k = 'tries') => Number((x || {})[k] || 0)
const lower = (v: unknown) => String(v || '').toLowerCase()

function equivalent(c: Rec, claims: Record<string, Rec>): boolean {
  return (c.equiv || []).some((e: Rec) => {
    const d = claims[e.other]
    return d && VALID_PARTNER_STATUSES.has(String(d.status)) && lower(d.user) !== lower(c.user)
  })
}

function confirmed(c: Rec, claims: Record<string, Rec>): boolean {
  if (c.status !== 'refuted') return false
  return (c.equiv || []).some((e: Rec) => {
    const d = claims[e.other]
    return d && VALID_PARTNER_STATUSES.has(String(d.status)) && lower(d.user) !== lower(c.user)
  })
}

const secondId = (cid: string) => {
  const [fid, name] = cid.split('.')
  return `${fid}s${(name || '').split('_')[1]}`
}

const roundsOf = (n: number, limit: number) => (n ? Math.ceil(n / Math.max(1, limit)) : 0)

// ci.same 除了忽略大小写和多余空白，也按编号认出 “Theorem 7” 和 “Thm. 7”。
const kinds = new Map<string, string>()
for (const group of ['theorem thm', 'lemma lem', 'proposition prop', 'corollary cor', 'example ex',
  'definition def', 'conjecture', 'remark', 'table', 'figure', 'algorithm', 'construction',
  'claim', 'observation', 'equation eq eqs']) {
  const names = group.split(' ')
  for (const name of names) kinds.set(name, names[0])
}

function labelAtoms(label: string) {
  const atoms = new Set<string>()
  let kind: string | undefined
  for (const token of label.match(/[a-z]+|\d+(?:\.\d+)*/g) || []) {
    if (/^\d/.test(token)) {
      if (kind) atoms.add(kind + ' ' + token)
    } else if (token !== 'and' && token !== 'or') {
      kind = kinds.get(token) || kinds.get(token.replace(/s+$/, ''))
    }
  }
  return atoms
}

function capHunts(forms: Rec[], claims: Rec[], candidates: Rec[]) {
  const main = new Map<string, string>()
  const spent = new Map<string, number>()
  const groups = new Map<string, Rec[]>()
  const norm = (s: unknown) => lower(s).trim().replace(/\s+/g, ' ')
  for (const f of forms) {
    const label = norm(f.coverage?.main)
    if (label && f.paper && !main.has(f.paper)) main.set(f.paper, label)
  }
  for (const c of claims) {
    if (c.ai_hunt?.holds || tries(c.ai_hunt) >= HUNT_TRIES || c.result?.user === AI_USER) {
      spent.set(c.paper, (spent.get(c.paper) || 0) + 1)
    }
  }
  for (const c of candidates) {
    const group = groups.get(c.paper) || []
    group.push(c)
    groups.set(c.paper, group)
  }
  const selected: Rec[] = []
  for (const [paper, group] of groups) {
    const left = HUNT_PER_PAPER - (spent.get(paper) || 0)
    if (left <= 0) continue
    if (group.length > left) {
      const label = main.get(paper)
      const atoms = labelAtoms(label || '')
      const priority = (c: Rec) => {
        const name = norm(c.label)
        const isMain = label && (label === name || [...labelAtoms(name)].some((a) => atoms.has(a)))
        return (isMain ? 0 : 2) + (tries(c.ai_hunt) ? 0 : 1)
      }
      group.sort((a, b) => priority(a) - priority(b) || a.id.localeCompare(b.id))
    }
    selected.push(...group.slice(0, left))
  }
  return selected
}

export function buildAiTodo(
  lean: LeanData | null | undefined,
  usage?: AiUsageRow[] | null,
  proposals?: Proposal[] | null,
  { peerSecond = PEER_SECOND, peerFreeze = PEER_FREEZE && peerSecond, now = Date.now(), duties = null, cutoff = PEER_CUTOFF }:
    { peerSecond?: boolean; peerFreeze?: boolean; now?: number; duties?: Record<string, { at?: string }> | null; cutoff?: string } = {},
): AiTodoModel {
  const claims = (lean?.claims || {}) as Record<string, Rec>
  const forms = (lean?.forms || {}) as Record<string, Rec>
  const cs = Object.values(claims)
  const fs = Object.values(forms)

  const byForm = new Map<string, Rec[]>()
  cs.forEach((c) => { const l = byForm.get(c.form) || []; l.push(c); byForm.set(c.form, l) })

  const human = (x: Rec) => x.user !== AI_USER
  const alive = new Set(cs.filter((c) => ['frozen', 'proved', 'refuted'].includes(c.status)).map((c) => c.form))

  // ---- 快车道：等着回复的人在等的活 ----
  // 审核：有待审命题、AI 还没审过的形式化
  // 交一份审一份（lean_desk.review_due_forms）：只有交上来超过 24 小时、还有待审命题没人交第二版、
  // 也没有派出去还在租期里的复核的，才轮到 AI 兜底审核
  const hoursSince = (at: unknown) => { const t0 = Date.parse(String(at || '')); return Number.isFinite(t0) ? (now - t0) / 3600e3 : Infinity }
  const leased = (cid: string) => !!duties?.[cid] && hoursSince(duties[cid].at) < DUTY_HOURS
  // 清仓批次（lean_desk.legacy）：形式化在截止时间之前交
  const legacy = (c: Rec) => { const at = String((forms[c.form] || {}).at || ''); return !!at && at < cutoff }
  const blindSecond = (c: Rec) => (forms[secondId(c.id)] || {}).second_of === c.id
  const unreviewed = (c: Rec) => c.status === 'pending' && !(c.reviews || []).some((r: Rec) => r.user === AI_USER)
  // AI 审核按整份形式化审：这份里有人在写或刚交第二版（不到 24 小时）时整份先不审
  const inReview = (c: Rec) => leased(c.id) || (blindSecond(c) && hoursSince(forms[secondId(c.id)].at) < REVIEW_FALLBACK_HOURS)
  const dueClaim = (f: Rec, c: Rec) => (legacy(c) && !blindSecond(c)) || (hoursSince(f.at) >= REVIEW_FALLBACK_HOURS
    && (!forms[secondId(c.id)] || hoursSince(forms[secondId(c.id)].at) >= REVIEW_FALLBACK_HOURS))
  const reviewAll = fs.filter((f: Rec): boolean => {
    if (!human(f)) return false
    const open = (byForm.get(f.id) || []).filter(unreviewed)
    if (!peerFreeze) return open.length > 0
    return !open.some(inReview) && open.some((c) => dueClaim(f, c))
  })
  const review = reviewAll.filter((f) => tries(f.ai_review) < TRIES)
  // 申诉和审核共用 review 配额，排在审核后面（todo() 的 forms + appeals）
  const appealAll = cs.filter((c) => (c.appeal || {}).status === 'open')
  const appeal = appealAll.filter((c) => tries(c.appeal) < TRIES)

  // 定性：已确认、还没过自动关卡的（先证伪的先做，oldest_first）
  const judgeAll = cs.filter((c) => confirmed(c, claims) && !c.judge)   // 维护者核对过的也要定性（和 ai_desk.todo 同口径）
  const judge = judgeAll.filter((c) => Number(c.judge_tries || 0) < TRIES)
    .sort((a, b) => String((a.result || {}).at || '').localeCompare(String((b.result || {}).at || '')) || String(a.id).localeCompare(String(b.id)))

  // 形式化错误报告：有未处理报告、没作废的命题，报告早的先做（misformal_todo()）
  const firstOpen = (c: Rec) => {
    const xs = (c.reports || []).filter((r: Rec) => r.status === 'open').map((r: Rec) => Number(r.issue || 0))
    return xs.length ? Math.min(...xs) : null
  }
  const misformalAll = cs.filter((c) => c.status !== 'retired' && firstOpen(c) != null)
  const misformal = misformalAll.filter((c) => tries(c.ai_misformal) < TRIES)
    .sort((a, b) => (firstOpen(a) as number) - (firstOpen(b) as number))

  // 推荐的论文：判断能不能用 Lean 审计（screens()，先推荐的先判）
  const screenAll = ((proposals || []) as Rec[]).filter((p) => p.status === 'pending')
  const screen = screenAll.filter((p) => Number(p.tries || 0) < TRIES)

  // ---- 慢车道：要编译 Lean 的活 ----
  // 补清点覆盖率：早期没清点的形式化（有存活命题才值得补）
  const coverAll = fs.filter((f) => human(f) && !f.second_of && !f.all_skipped && alive.has(f.id)
    && !((f.coverage || {}).results))
  const cover = coverAll.filter((f) => tries(f.ai_cover) < TRIES)

  // 补标主定理：清点过、还没标主定理、有活命题的形式化（main_todo()）
  const mainAll = fs.filter((f) => human(f) && !f.second_of && alive.has(f.id)
    && (f.coverage || {}).results && !('main' in (f.coverage || {})))
  const main = mainAll.filter((f) => tries(f.ai_main) < TRIES)

  // 与 lean_desk.superseded_forms / dirty_forms / active_second_claims 保持一致：
  // 同一提交者重交新版后，旧版不再排进 hunt 和 proved second；仍带 disputed 的脏提交暂缓 proved second
  const latestFormByOwnerPaper = new Map<string, Rec>()
  fs.filter(human).forEach((f) => {
    if (!f.paper) return
    const k = `${lower(f.user)}|${f.paper}`
    const prev = latestFormByOwnerPaper.get(k)
    if (!prev || Number(f.issue || 0) > Number(prev.issue || 0)) latestFormByOwnerPaper.set(k, f)
  })
  const latestFormIds = new Set([...latestFormByOwnerPaper.values()].map((f) => f.id))
  const superseded = new Set(fs.filter((f) => human(f) && f.paper && !latestFormIds.has(f.id)).map((f) => f.id))
  const dirty = new Set(cs.filter((c) => c.status === 'disputed').map((c) => c.form))
  const latestRefutedLabels = new Set(
    cs.filter((c) => c.status === 'refuted' && !superseded.has(c.form))
      .map((c) => {
        const f = forms[c.form] || {}
        return `${lower(f.user)}|${f.paper || ''}|${lower(c.label).trim()}`
      }),
  )

  // 找反例：冻结了、还没人证明或证伪的命题（跳过已被新版覆盖的旧提交）
  const huntAll = cs.filter((c) => c.status === 'frozen' && !c.result && !c.attached && human(c) && !superseded.has(c.form))
  const huntHolds = huntAll.filter((c) => (c.ai_hunt || {}).holds)
  const candidates = huntAll.filter((c) => !c.ai_hunt?.holds && tries(c.ai_hunt) < HUNT_TRIES)
  const hunt = capHunts(fs, cs, candidates)
  // 名额之外的候选没有试满次数。
  const huntExhausted = huntAll.length - huntHolds.length - candidates.length

  // 第二版与等价：证伪的命题，和审计包里干净最新版上证明成立的命题，还差独立第二版等价的；证伪的先做
  const needsSecond = (c: Rec) => c.status === 'refuted' || (c.status === 'proved' && !!(forms[c.form] || {}).package)
    || (peerFreeze && c.status === 'pending' && human(c) && !(forms[c.form] || {}).second_of && !superseded.has(c.form)
      && (!legacy(c) || (forms[secondId(c.id)] || {}).second_of === c.id))
  // 待审命题只认和派来的盲写第二版证出的等价（lean_desk.blind_equivalent）
  const blindEquivalent = (c: Rec) => {
    const b = claims[secondId(c.id) + '.claim_1']
    return !!b && (forms[secondId(c.id)] || {}).second_of === c.id && b.status !== 'retired' && lower(b.user) !== lower(c.user)
      && (c.equiv || []).some((e: Rec) => e.other === b.id)
  }
  const activeSecond = (c: Rec) => {
    if (!needsSecond(c) || (c.status === 'pending' ? blindEquivalent(c) : equivalent(c, claims))) return false
    if (c.status === 'proved') return !superseded.has(c.form) && !dirty.has(c.form)
    if (c.status === 'refuted' && superseded.has(c.form)) {
      const f = forms[c.form] || {}
      return !latestRefutedLabels.has(`${lower(f.user)}|${f.paper || ''}|${lower(c.label).trim()}`)
    }
    return true
  }
  // 交一份审一份：没有第二版的等参与者交，不算 AI 待办；清仓批次由 AI 写（派出去还在租期里的除外）
  const secondAll = cs.filter(activeSecond).filter((c) => !peerSecond || !!forms[secondId(c.id)] || (legacy(c) && !leased(c.id)))
  const second = secondAll.filter((c) => (forms[secondId(c.id)] ? tries(c.ai_equiv) : tries(c.ai_second)) < TRIES)
  const graceOver = (c: Rec) => {
    const f = forms[secondId(c.id)] || {}
    if (!peerSecond || lower(f.user) === AI_USER) return true
    // 等价被作废过的，从作废那一刻重新留时间（同 ai_desk.peer_grace_over）
    const since = [String(f.at || ''), ...((c.vacuous_equiv || []) as Rec[]).map((v) => String(v.revoked_at || ''))].sort().pop() || ''
    const t0 = Date.parse(since)
    return !Number.isFinite(t0) || now - t0 >= PEER_GRACE_HOURS * 3600e3
  }
  // 两版哪里不同：等价试满还没证出的，两家模型对照原文判断是哪一版读错了（differ()）。是第二版的后续，并进第二版这一类
  const differAll = secondAll.filter((c) => !c.differ
    && !!forms[secondId(c.id)] && tries(c.ai_equiv) >= TRIES && graceOver(c))
  const differ = differAll.filter((c) => tries(c.ai_differ) < TRIES)

  const issueOf = (x: Rec) => Number(x.issue || (x.result || {}).issue || forms[x.form]?.issue || 0)
  const fromForm = (f: Rec): TodoItem => ({
    id: f.id, paper: String(f.paper || ''), user: String(f.user || ''), issue: issueOf(f),
    label: `${(byForm.get(f.id) || []).length} 条命题`,
  })
  const fromClaim = (c: Rec, tag?: string): TodoItem => ({
    id: c.id, paper: String(c.paper || ''), user: String(c.user || ''), issue: issueOf(c), label: String(c.label || ''),
    ...(tag ? { tag } : {}),
  })
  const fromProposal = (p: Rec): TodoItem => ({
    id: String(p.id), paper: String(p.id), user: String(p.user || ''), issue: Number(p.issue || 0), label: String(p.title || ''),
  })
  const newest = (xs: TodoItem[]) => xs.sort((a, b) => b.issue - a.issue)
  const refutedFirst = (xs: Rec[], tag?: string) => [
    ...newest(xs.filter((c) => c.status === 'refuted').map((c) => fromClaim(c, tag))),
    ...newest(xs.filter((c) => c.status !== 'refuted').map((c) => fromClaim(c, tag))),
  ]

  const rows = (usage || []).filter((r) => r && r.at).slice().sort((a, b) => a.at.localeCompare(b.at))
  const last = rows[rows.length - 1]
  const limits = { ...LIMITS, ...(last?.limits || {}) }
  const avg = (xs: number[]) => (xs.length ? xs.reduce((a, b) => a + b, 0) / xs.length : null)
  // 每条车道按自己最近 5 轮估；分车道之前（没有 lane）的记录只在这条车道还没有自己的记录时顶上
  const laneRows = (k: LaneKey) => {
    const own = rows.filter((r) => r.lane === k)
    return (own.length ? own : rows.filter((r) => !r.lane || r.lane === 'all')).slice(-5)
  }
  const bill = [...rows].reverse().find((r) => typeof r.used === 'number' && typeof r.total === 'number')

  // 当每轮总时长上限把单轮实际完成件数截在理论配额以下时，按最近几轮真实完成量（饱和轮次）算轮数，避免预计时间过度乐观
  const effectivePerRound = (laneKey: LaneKey, key: string, limit: number) => {
    const rs = laneRows(laneKey)
    const backlogKey = key === 'second' ? 'second' : key === 'review' ? 'review' : key === 'judge' ? 'judge' : null
    const samples = rs
      .filter((r) => {
        const done = Number(r.done?.[key] || 0)
        if (done <= 0) return false
        const left = backlogKey
          ? Number(r.backlog?.[backlogKey] || 0) + (key === 'second' ? Number(r.backlog?.equiv || 0) : 0)
          : 0
        return Boolean(r.budget_reached) || left > 0
      })
      .map((r) => Number(r.done?.[key] || 0))
    const mean = avg(samples)
    return mean == null ? limit : Math.max(1, Math.min(limit, Math.round(mean)))
  }

  const stage = (lane: LaneKey, key: TodoStage['key'], label: string, what: string, items: TodoItem[], all: number, limit: number, keep = false): TodoStage => {
    const cap = effectivePerRound(lane, key, limit)
    return {
      key, lane, label, what, items: keep ? items : newest(items), gaveUp: all - items.length, limit: cap, rounds: roundsOf(items.length, cap),
    }
  }

  const reviewStage: TodoStage = {
    ...stage('fast', 'review', '审核新提交', peerFreeze
      ? '交上来 24 小时还没人复核的形式化（12-15 交一份审一份上线前交的一次性清仓，不等）：AI 逐条对照原文，冻结或标为有争议；提交者申诉的命题换一家模型再看一次'
      : '大家交的形式化：逐条对照原文，冻结或标为有争议；提交者申诉的命题换一家模型再看一次',
      [...newest(review.map(fromForm)), ...newest(appeal.map((c) => fromClaim(c, '申诉')))],
      reviewAll.length + appealAll.length, limits.review, true),
    ...(appealAll.length ? { sub: { label: '复审申诉', count: appeal.length } } : {}),
  }
  const secondItems = refutedFirst(second)
  const differItems = refutedFirst(differ, '判两版不同')
  const secondCap = effectivePerRound('slow', 'second', limits.second)
  const differCap = effectivePerRound('slow', 'differ', limits.differ)
  const secondStage: TodoStage = {
    ...stage('slow', 'second', '第二版与等价', peerSecond
      ? '第二版由参与者交（交一份审一份）：AI 先试一次不调模型的自动等价；参与者的第二版 48 小时没人证出、或 AI 以前写的第二版证不出的，两家模型对照原文判断哪一版读错了。12-15 上线前交的一次性清仓：AI 盲写第二版、调模型证等价'
      : '已证伪的命题和审计包里证明成立的命题，AI 盲写独立第二版并证明等价；等价试满没证出的，两家模型对照原文判断哪一版读错了',
      [...secondItems, ...differItems], secondAll.length, limits.second, true),
    rounds: Math.max(roundsOf(secondItems.length, secondCap), roundsOf(differItems.length, differCap)),
    ...(differAll.length ? { sub: { label: '两版不同、判谁读错', count: differItems.length, limit: differCap } } : {}),
  }

  const fast: TodoStage[] = [
    reviewStage,
    stage('fast', 'judge', '定性与关卡', '两版等价已确认的问题：核对版本、Python 重算、定性', judge.map((c) => fromClaim(c)), judgeAll.length, limits.judge, true),
    stage('fast', 'misformal', '形式化错误报告', '有人报告某条命题写错了：AI 不看报告、独立复审这一条', misformal.map((c) => fromClaim(c)), misformalAll.length, limits.misformal, true),
    stage('fast', 'screen', '判断推荐论文', '别人推荐的论文：能不能用 Lean 审计，能的进审计池', screen.map(fromProposal), screenAll.length, limits.screen, true),
  ]
  const slow: TodoStage[] = [
    stage('slow', 'cover', '补清点覆盖率', '早期的形式化，补清点论文里哪些结论没编码', cover.map(fromForm), coverAll.length, limits.cover),
    stage('slow', 'main', '补标主定理', '清点过的形式化，补标哪条是论文的主定理（算分要用）',
      main.map((f) => ({ ...fromForm(f), label: `${((f.coverage || {}).results || []).length} 条结论` })), mainAll.length, limits.main),
    ...(peerSecond ? [] : [{ ...stage('slow', 'hunt', '冻结命题找反例', '已冻结、还没人证明或证伪的命题，AI 试着证伪', hunt.map((c) => fromClaim(c)), hunt.length + huntExhausted, limits.hunt),
      holds: huntHolds.length }]),
    secondStage,
  ]

  const lane = (key: LaneKey, label: string, what: string, stages: TodoStage[]): TodoLane => {
    const rs = laneRows(key)
    return {
      key, label, what, stages,
      total: stages.reduce((a, s) => a + s.items.length, 0),
      rounds: Math.max(0, ...stages.map((s) => s.rounds)),
      minutesPerRound: avg(rs.filter((r) => typeof r.seconds === 'number').map((r) => (r.seconds as number) / 60)),
      costPerRound: avg(rs.filter((r) => typeof r.cost === 'number').map((r) => r.cost as number)),
    }
  }
  const lanes = [
    lane('fast', '审核与反馈', '提交审核、自动复核、错误报告与推荐初筛', fast),
    lane('slow', 'Lean 编译', '清点结论、查找反例与独立重写', slow),
  ]
  const busy = lanes.filter((l) => l.rounds > 0)
  const cost = !busy.length || busy.some((l) => l.costPerRound == null) ? null : busy.reduce((a, l) => a + l.rounds * (l.costPerRound as number), 0)

  const latestByLane = new Map<string, AiUsageRow>()
  rows.forEach((r) => latestByLane.set(r.lane || 'all', r))
  const authErrors: AiAuthError[] = []
  const seenAuth = new Set<string>()
  for (const [laneKey, r] of latestByLane.entries()) {
    for (const [provider, err] of Object.entries(r.auth_errors || {})) {
      if (!seenAuth.has(provider)) {
        seenAuth.add(provider)
        authErrors.push({ provider, error: String(err), lane: laneKey, at: r.at })
      }
    }
  }

  return {
    lanes,
    stages: [...fast, ...slow],
    total: lanes.reduce((a, l) => a + l.total, 0),
    cost,
    remaining: bill ? Math.max(0, (bill.total as number) - (bill.used as number)) : null,
    lastRound: last?.at || null,
    authErrors,
  }
}

/** 北京时间的「12-11 17:08」。 */
export function bjTime(iso: string | number): string {
  const d = new Date(iso)
  if (Number.isNaN(d.getTime())) return '—'
  const p = new Intl.DateTimeFormat('zh-CN', {
    timeZone: 'Asia/Shanghai', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', hour12: false,
  }).formatToParts(d)
  const g = (t: string) => p.find((x) => x.type === t)?.value || ''
  return `${g('month')}-${g('day')} ${g('hour')}:${g('minute')}`
}
