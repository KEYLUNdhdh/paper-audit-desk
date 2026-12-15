import { describe, expect, it } from 'vitest'
import { bjTime, buildAiTodo } from '../src/lib/aiTodo'
import type { AiUsageRow, LeanData } from '../src/lib/types'

// 规则照搬 tools/ai_desk.py 的 todo()、misformal_todo()、main_todo()：每类一条该进、一条不该进。
const lean = {
  forms: {
    A1: { id: 'A1', paper: '2401.00001', user: 'alice', issue: 1 },
    A2: { id: 'A2', paper: '2401.00002', user: 'bob', issue: 2 },
    A3: { id: 'A3', paper: '2401.00003', user: 'carol', issue: 3, ai_review: { tries: 3 } },
    A4: { id: 'A4', paper: '2401.00004', user: 'dave', issue: 4, coverage: { results: [1] } },
    A5: { id: 'A5', paper: '2401.00005', user: 'erin', issue: 5, package: true, coverage: { results: [1] } },
    A1s1: { id: 'A1s1', paper: '2401.00001', user: 'desk-ai', second_of: 'A1.claim_1' },
  },
  claims: {
    // A1：已冻结、已证伪，没盲写第二版 → 找反例 0，第二版 1；没清点 → 补清点
    'A1.claim_1': { id: 'A1.claim_1', form: 'A1', paper: '2401.00001', user: 'alice', status: 'refuted', reviews: [], equiv: [], result: { issue: 10 } },
    'A1.claim_2': { id: 'A1.claim_2', form: 'A1', paper: '2401.00001', user: 'alice', status: 'frozen', reviews: [] },
    // A5：审计包里证明成立 → 也要第二版，排在证伪的后面（即使更新）；A4.claim_5 是审计包之前的证明 → 不要
    'A5.claim_1': { id: 'A5.claim_1', form: 'A5', paper: '2401.00005', user: 'erin', status: 'proved', reviews: [], equiv: [], result: { issue: 20 } },
    'A4.claim_5': { id: 'A4.claim_5', form: 'A4', paper: '2401.00004', user: 'dave', status: 'proved', reviews: [], equiv: [], result: { issue: 21 } },
    // A2：待审、AI 没审过 → 审核
    'A2.claim_1': { id: 'A2.claim_1', form: 'A2', paper: '2401.00002', user: 'bob', status: 'pending', reviews: [] },
    // A3：待审但 AI 试满 → 放弃
    'A3.claim_1': { id: 'A3.claim_1', form: 'A3', paper: '2401.00003', user: 'carol', status: 'pending', reviews: [] },
    // A4：冻结，AI 判断成立 → 不再找；已清点 → 不补
    'A4.claim_1': { id: 'A4.claim_1', form: 'A4', paper: '2401.00004', user: 'dave', status: 'frozen', reviews: [], ai_hunt: { tries: 1, holds: true } },
    // A4.claim_3：冻结，没做完一轮 → 接着找；A4.claim_4：没做完已试满三轮 → 试满没做完
    'A4.claim_3': { id: 'A4.claim_3', form: 'A4', paper: '2401.00004', user: 'dave', status: 'frozen', reviews: [], ai_hunt: { tries: 1, holds: false } },
    'A4.claim_4': { id: 'A4.claim_4', form: 'A4', paper: '2401.00004', user: 'dave', status: 'frozen', reviews: [], ai_hunt: { tries: 3, holds: false } },
    // A4.claim_2：证伪 + 他人独立第二版等价 → 已确认，等定性
    'A4.claim_2': { id: 'A4.claim_2', form: 'A4', paper: '2401.00004', user: 'dave', status: 'refuted', reviews: [], equiv: [{ other: 'A1s1.claim_1' }] },
    'A1s1.claim_1': { id: 'A1s1.claim_1', form: 'A1s1', paper: '2401.00001', user: 'desk-ai', status: 'refuted', reviews: [], equiv: [{ other: 'A4.claim_2' }], checked: { user: 'x' } },
  },
} as unknown as LeanData

const usage: AiUsageRow[] = [
  { at: '2026-12-11T08:00:00Z', seconds: 600, cost: 2, limits: { review: 1, hunt: 1 } },
  { at: '2026-12-11T09:00:00Z', seconds: 1800, cost: 4, used: 100, total: 1000, limits: { review: 1, hunt: 1, second: 1 } },
]

// 分车道之后：每条车道按自己的记录估
const laned: AiUsageRow[] = [
  ...usage,
  { at: '2026-12-11T10:00:00Z', lane: 'fast', seconds: 120, cost: 1, limits: { review: 1, hunt: 1, second: 1 } },
  { at: '2026-12-11T10:05:00Z', lane: 'fast', seconds: 240, cost: 3, limits: { review: 1, hunt: 1, second: 1 } },
  { at: '2026-12-11T11:00:00Z', lane: 'slow', seconds: 3600, cost: 10, used: 200, total: 1000, limits: { review: 1, hunt: 1, second: 1 } },
]

describe('buildAiTodo', () => {
  const m = buildAiTodo(lean, usage, undefined, { peerSecond: false })
  const by = Object.fromEntries(m.stages.map((s) => [s.key, s]))

  it('sorts work into the same queues as the sweep', () => {
    expect(by.review.items.map((x) => x.id)).toEqual(['A2'])
    expect(by.review.gaveUp).toBe(1)
    expect(by.hunt.items.map((x) => x.id).sort()).toEqual(['A1.claim_2', 'A4.claim_3'])
    expect(by.hunt.holds).toBe(1)
    expect(by.hunt.gaveUp).toBe(1)
    expect(by.second.items.map((x) => x.id)).toEqual(['A1.claim_1', 'A5.claim_1'])
    expect(by.judge.items.map((x) => x.id).sort()).toEqual(['A1s1.claim_1', 'A4.claim_2'])   // 维护者核对过（checked）但没定性的也要定性
    expect(by.cover.items.map((x) => x.id)).toEqual(['A1'])
    expect(by.main.items.map((x) => x.id)).toEqual(['A5', 'A4'])
    expect(by.review.sub).toBeUndefined()
    expect(m.total).toBe(10)
  })

  it('groups stages into the fast and slow lanes of the sweep', () => {
    expect(m.lanes.map((l) => l.key)).toEqual(['fast', 'slow'])
    expect(m.lanes[0].stages.map((s) => s.key)).toEqual(['review', 'judge', 'misformal', 'screen'])
    expect(m.lanes[1].stages.map((s) => s.key)).toEqual(['cover', 'main', 'hunt', 'second'])
    expect(m.lanes[0].total).toBe(3)
    expect(m.lanes[1].total).toBe(7)
  })

  it('estimates rounds, time and cost from the latest limits', () => {
    expect(by.review.limit).toBe(1)
    expect(by.cover.limit).toBe(30) // 没配就用默认
    expect(m.lanes[1].rounds).toBe(2) // 找反例 2 件、每轮 1 件
    // 没有分车道的记录时，两条车道都用旧记录
    expect(m.lanes[0].minutesPerRound).toBe(20)
    expect(m.lanes[1].costPerRound).toBe(3)
    expect(m.cost).toBe(1 * 3 + 2 * 3)
    expect(m.remaining).toBe(900)
  })

  it('estimates each lane from its own rounds once lanes exist', () => {
    const l = buildAiTodo(lean, laned, undefined, { peerSecond: false })
    expect(l.lanes[0].minutesPerRound).toBe(3)
    expect(l.lanes[0].costPerRound).toBe(2)
    expect(l.lanes[1].minutesPerRound).toBe(60)
    expect(l.cost).toBe(1 * 2 + 2 * 10)
    expect(l.remaining).toBe(800)
  })

  it('reserves hunt slots by paper for the main theorem and earlier attempts', () => {
    const form = { id: 'A10', paper: 'p', user: 'alice', coverage: { main: 'Theorem 7', results: ['Theorem 7'] } }
    const claims = Array.from({ length: 8 }, (_, i) => ({
      id: `A10.claim_${i + 1}`, form: form.id, paper: 'p', user: 'alice', status: 'frozen', label: `Thm. ${i + 1}`,
    }))
    Object.assign(claims[0], { ai_hunt: { holds: true } })
    Object.assign(claims[1], { ai_hunt: { tries: 3 } })
    Object.assign(claims[2], { status: 'refuted', result: { user: 'desk-ai' } })
    Object.assign(claims[7], { ai_hunt: { tries: 1 } })
    const data = {
      forms: { A10: form },
      claims: { ...Object.fromEntries(claims.map((c) => [c.id, c])), 'A11.claim_1': { id: 'A11.claim_1', form: 'A11', paper: 'q', status: 'frozen' } },
    }
    const hunt = buildAiTodo(data, usage, undefined, { peerSecond: false }).stages.find((s) => s.key === 'hunt')!
    expect(hunt.items.map((i) => i.id).sort()).toEqual(['A10.claim_7', 'A10.claim_8', 'A11.claim_1'])
    expect(hunt.gaveUp).toBe(1)
    expect(hunt.holds).toBe(1)
    expect(hunt.rounds).toBe(3)
  })

  it('folds appeals into review and differ into second', () => {
    const extra = structuredClone(lean) as unknown as { forms: Record<string, object>; claims: Record<string, object> }
    // 申诉：共用审核配额，排在审核后面
    extra.claims['A4.claim_3'] = { ...extra.claims['A4.claim_3'], appeal: { status: 'open' } }
    // A5 的第二版已写、等价试满 → 判两版不同
    extra.forms.A5s1 = { id: 'A5s1', paper: '2401.00005', user: 'desk-ai', second_of: 'A5.claim_1' }
    extra.claims['A5.claim_1'] = { ...extra.claims['A5.claim_1'], ai_equiv: { tries: 3 } }
    const x = buildAiTodo(extra as unknown as LeanData, usage, undefined, { peerSecond: false })
    const b = Object.fromEntries(x.stages.map((s) => [s.key, s]))
    expect(b.review.items.map((i) => [i.id, i.tag])).toEqual([['A2', undefined], ['A4.claim_3', '申诉']])
    expect(b.review.sub).toEqual({ label: '复审申诉', count: 1 })
    expect(b.second.items.map((i) => [i.id, i.tag])).toEqual([['A1.claim_1', undefined], ['A5.claim_1', '判两版不同']])
    expect(b.second.sub).toEqual({ label: '两版不同、判谁读错', count: 1, limit: 3 })
    expect(b.second.rounds).toBe(1)
    expect(b.second.gaveUp).toBe(0)
  })

  it('counts an exhausted comparison only once in the second-version stage', () => {
    const extra = structuredClone(lean) as unknown as { claims: Record<string, Record<string, unknown>> }
    const claim = extra.claims['A1.claim_1']
    claim.ai_equiv = { tries: 3 }
    claim.ai_differ = { tries: 3 }
    const stage = buildAiTodo(extra as unknown as LeanData, usage, undefined, { peerSecond: false }).stages.find((s) => s.key === 'second')!
    expect(stage.items.map((item) => item.id)).toEqual(['A5.claim_1'])
    expect(stage.gaveUp).toBe(1)
  })

  it('queues misformalisation reports oldest first', () => {
    const extra = structuredClone(lean) as unknown as { claims: Record<string, Record<string, unknown>> }
    extra.claims['A1.claim_2'].reports = [{ issue: 40, status: 'open' }]
    extra.claims['A4.claim_3'].reports = [{ issue: 30, status: 'open' }, { issue: 50, status: 'closed' }]
    extra.claims['A4.claim_4'].reports = [{ issue: 20, status: 'open' }]
    extra.claims['A4.claim_4'].ai_misformal = { tries: 3 }
    const mf = buildAiTodo(extra as unknown as LeanData, usage, undefined, { peerSecond: false }).stages.find((s) => s.key === 'misformal')!
    expect(mf.items.map((i) => i.id)).toEqual(['A4.claim_3', 'A1.claim_2'])
    expect(mf.gaveUp).toBe(1)
  })

  it('queues pending proposals in submission order', () => {
    const props = [
      { id: '2501.00002', status: 'pending', issue: 9 },
      { id: '2501.00001', status: 'pending', issue: 5, tries: 3 },
      { id: '2501.00003', status: 'pending', issue: 7 },
      { id: '2501.00004', status: 'accepted' },
    ]
    const p = buildAiTodo(lean, usage, props, { peerSecond: false }).stages.find((s) => s.key === 'screen')!
    expect(p.items.map((x) => x.id)).toEqual(['2501.00002', '2501.00003'])
    expect(p.gaveUp).toBe(1)
    expect(p.limit).toBe(30)
  })

  it('copes with no data', () => {
    const e = buildAiTodo(null, null, null, { peerSecond: false })
    expect(e.total).toBe(0)
    expect(e.lanes.every((l) => l.rounds === 0 && l.minutesPerRound == null)).toBe(true)
    expect(e.cost).toBeNull()
  })

  it('surfaces latest 401/403 auth_errors and clears once recovered', () => {
    const broken: AiUsageRow[] = [
      ...laned,
      { at: '2026-12-12T01:00:00Z', lane: 'fast', seconds: 30, auth_errors: { free: 'HTTP 401: invalid key' } },
    ]
    const b = buildAiTodo(lean, broken, undefined, { peerSecond: false })
    expect(b.authErrors).toEqual([{ provider: 'free', error: 'HTTP 401: invalid key', lane: 'fast', at: '2026-12-12T01:00:00Z' }])
    const recovered: AiUsageRow[] = [
      ...broken,
      { at: '2026-12-12T01:20:00Z', lane: 'fast', seconds: 25 },
    ]
    expect(buildAiTodo(lean, recovered, undefined, { peerSecond: false }).authErrors).toEqual([])
  })

  it('estimates rounds from actual saturated throughput instead of theoretical limit', () => {
    const bigLean = structuredClone(lean) as unknown as { forms: Record<string, object>; claims: Record<string, object> }
    for (let i = 10; i < 110; i++) {
      bigLean.claims[`A1.claim_${i}`] = {
        id: `A1.claim_${i}`, form: 'A1', paper: '2401.00001', user: 'alice',
        status: 'refuted', reviews: [], equiv: [], result: { issue: i },
      }
    }
    // 理论 limit=160，但实测在总时长上限内每轮只能做 25 条，且还有积压
    const realistic: AiUsageRow[] = [
      { at: '2026-12-13T08:00:00Z', lane: 'slow', seconds: 2400, limits: { second: 160, differ: 24 }, done: { second: 25 }, budget_reached: true, backlog: { second: 200, equiv: 10 } },
      { at: '2026-12-13T09:00:00Z', lane: 'slow', seconds: 2400, limits: { second: 160, differ: 24 }, done: { second: 25 }, budget_reached: true, backlog: { second: 180, equiv: 10 } },
    ]
    const res = buildAiTodo(bigLean as unknown as LeanData, realistic, undefined, { peerSecond: false })
    const sec = res.stages.find((s) => s.key === 'second')!
    expect(sec.limit).toBe(25)
    expect(sec.rounds).toBe(Math.ceil(102 / 25))
  })

  it('excludes superseded forms and dirty-form proved claims from second and hunt queues', () => {
    const dup = structuredClone(lean) as unknown as { forms: Record<string, Record<string, unknown>>; claims: Record<string, Record<string, unknown>> }
    // A5 旧版（issue 5）被同作者新版 A6（issue 6）覆盖；A7 带 disputed（脏提交）
    dup.forms.A6 = { id: 'A6', paper: '2401.00005', user: 'erin', issue: 6, package: true, coverage: { results: [1] } }
    dup.claims['A6.claim_1'] = { id: 'A6.claim_1', form: 'A6', paper: '2401.00005', user: 'erin', label: 'T1', status: 'proved', reviews: [], equiv: [], result: { issue: 6 } }
    dup.forms.A7 = { id: 'A7', paper: '2401.00007', user: 'frank', issue: 7, package: true, coverage: { results: [1, 2, 3] } }
    dup.claims['A7.claim_1'] = { id: 'A7.claim_1', form: 'A7', paper: '2401.00007', user: 'frank', label: 'T1', status: 'proved', reviews: [], equiv: [], result: { issue: 7 } }
    dup.claims['A7.claim_2'] = { id: 'A7.claim_2', form: 'A7', paper: '2401.00007', user: 'frank', label: 'T2', status: 'refuted', reviews: [], equiv: [], result: { issue: 7 } }
    dup.claims['A7.claim_3'] = { id: 'A7.claim_3', form: 'A7', paper: '2401.00007', user: 'frank', label: 'T3', status: 'disputed', reviews: [] }
    const res = buildAiTodo(dup as unknown as LeanData, usage, undefined, { peerSecond: false })
    const secIds = res.stages.find((s) => s.key === 'second')!.items.map((x) => x.id)
    expect(secIds).toContain('A6.claim_1')     // 干净新版进 second
    expect(secIds).not.toContain('A5.claim_1') // 被覆盖旧版不进 second
    expect(secIds).not.toContain('A7.claim_1') // 脏提交的 proved 暂缓
    expect(secIds).toContain('A7.claim_2')     // 脏提交的 refuted 照常进 second
  })

  it('formats Beijing time', () => {
    expect(bjTime('2026-12-11T17:08:25Z')).toBe('12-12 01:08')
  })
})

describe('peer second mode (交一份审一份)', () => {
  it('drops hunts, leaves seconds without a version to participants, and waits 48h before judging a participant second', () => {
    const now = Date.parse('2026-12-15T12:00:00Z')
    const data = {
      forms: {
        A1: { id: 'A1', paper: '1', user: 'alice' },
        A1s1: { id: 'A1s1', paper: '1', user: 'bob', second_of: 'A1.claim_1', at: '2026-12-15T00:00:00Z' },
        A2: { id: 'A2', paper: '2', user: 'carol' },
      },
      claims: {
        'A1.claim_1': { id: 'A1.claim_1', form: 'A1', paper: '1', user: 'alice', status: 'refuted', equiv: [], ai_equiv: { tries: 3 } },
        'A1s1.claim_1': { id: 'A1s1.claim_1', form: 'A1s1', paper: '1', user: 'bob', status: 'second', equiv: [] },
        'A2.claim_1': { id: 'A2.claim_1', form: 'A2', paper: '2', user: 'carol', status: 'refuted', equiv: [] },
        'A2.claim_2': { id: 'A2.claim_2', form: 'A2', paper: '2', user: 'carol', status: 'frozen', reviews: [] },
      },
    } as unknown as LeanData
    const keys = (m: ReturnType<typeof buildAiTodo>) => m.lanes[1].stages.map((s) => s.key)
    const m = buildAiTodo(data, [], null, { now })
    expect(keys(m)).toEqual(['cover', 'main', 'second'])
    const second = m.stages.find((s) => s.key === 'second')!
    expect(second.items).toEqual([])   // A2 等参与者写第二版；A1 的第二版还在 48 小时宽限期内
    const later = buildAiTodo(data, [], null, { now: now + 48 * 3600e3 }).stages.find((s) => s.key === 'second')!
    expect(later.items.map((i) => [i.id, i.tag])).toEqual([['A1.claim_1', '判两版不同']])
    // 等价被作废过的：宽限从作废那一刻重新算（同 ai_desk.peer_grace_over）
    const revoked = structuredClone(data) as unknown as { claims: Record<string, Record<string, unknown>> }
    revoked.claims['A1.claim_1'].vacuous_equiv = [{ other: 'A1s1.claim_1', revoked_at: '2026-12-17T11:00:00Z' }]
    const at = (n: number) => buildAiTodo(revoked as unknown as LeanData, [], null, { now: n }).stages.find((s) => s.key === 'second')!.items.map((i) => i.id)
    expect(at(now + 48 * 3600e3)).toEqual([])
    expect(at(Date.parse('2026-12-19T11:00:00Z'))).toEqual(['A1.claim_1'])
  })

  it('does not count an equivalence whose partner is disputed (same rule as ci.equivalent)', () => {
    const now = Date.parse('2026-12-15T12:00:00Z')
    const mk = (status: string) => ({
      forms: { A1: { id: 'A1', paper: '1', user: 'alice' }, A1s1: { id: 'A1s1', paper: '1', user: 'desk-ai', second_of: 'A1.claim_1' }, A9: { id: 'A9', paper: '1', user: 'bob' } },
      claims: {
        'A1.claim_1': { id: 'A1.claim_1', form: 'A1', paper: '1', user: 'alice', status: 'refuted', equiv: [{ other: 'A9.claim_1' }], ai_equiv: { tries: 3 } },
        'A1s1.claim_1': { id: 'A1s1.claim_1', form: 'A1s1', paper: '1', user: 'desk-ai', status: 'second', equiv: [] },
        'A9.claim_1': { id: 'A9.claim_1', form: 'A9', paper: '1', user: 'bob', status, equiv: [{ other: 'A1.claim_1' }] },
      },
    }) as unknown as LeanData
    const ids = (d: LeanData) => buildAiTodo(d, [], null, { now }).stages.find((s) => s.key === 'second')!.items.map((i) => i.id)
    expect(ids(mk('frozen'))).toEqual([])               // 搭档有效：已经等价，不用再做
    expect(ids(mk('disputed'))).toEqual(['A1.claim_1']) // 搭档有争议：不算等价，还要判
  })
})

describe('peer freeze mode (冻结也交给复核)', () => {
  it('reviews a form only after 24h without a participant second, and lists pending claims with a second for auto-equiv', () => {
    const now = Date.parse('2026-12-15T12:00:00Z')
    const lean = (formAt: string, withSecond: boolean, secondAt = '2026-12-15T00:00:00Z') => ({
      forms: {
        A1: { id: 'A1', paper: '1', user: 'alice', at: formAt },
        ...(withSecond ? { A1s1: { id: 'A1s1', paper: '1', user: 'bob', second_of: 'A1.claim_1', at: secondAt } } : {}),
      },
      claims: {
        'A1.claim_1': { id: 'A1.claim_1', form: 'A1', paper: '1', user: 'alice', status: 'pending', reviews: [], equiv: [] },
        ...(withSecond ? { 'A1s1.claim_1': { id: 'A1s1.claim_1', form: 'A1s1', paper: '1', user: 'bob', status: 'second', equiv: [] } } : {}),
      },
    }) as unknown as LeanData
    const cutoff = '2000-01-01T00:00:00Z'   // 清仓截止挪到很早：这里测的是交一份审一份
    const review = (d: LeanData) => buildAiTodo(d, [], null, { now, cutoff }).stages.find((s) => s.key === 'review')!
    const second = (d: LeanData) => buildAiTodo(d, [], null, { now, cutoff }).stages.find((s) => s.key === 'second')!
    expect(review(lean('2026-12-15T00:00:00Z', false)).items).toEqual([])
    expect(review(lean('2026-12-10T00:00:00Z', false)).items.map((i) => i.id)).toEqual(['A1'])
    expect(review(lean('2026-12-10T00:00:00Z', true)).items).toEqual([])
    // 第二版也交上来超过 24 小时还没冻结（证不出等价、裁判判不出）：AI 兜底审核
    expect(review(lean('2026-12-10T00:00:00Z', true, '2026-12-11T00:00:00Z')).items.map((i) => i.id)).toEqual(['A1'])
    expect(second(lean('2026-12-15T00:00:00Z', true)).items.map((i) => i.id)).toEqual(['A1.claim_1'])
    // 派出去、还在租期里的复核：不兜底；租期过了才兜底（同 lean_desk.review_due_forms）
    const withDuty = (at: string) => buildAiTodo(lean('2026-12-10T00:00:00Z', false), [], null,
      { now, cutoff, duties: { 'A1.claim_1': { at } } }).stages.find((s) => s.key === 'review')!.items.map((i) => i.id)
    expect(withDuty('2026-12-15T02:00:00Z')).toEqual([])
    expect(withDuty('2026-12-14T02:00:00Z')).toEqual(['A1'])
  })

  it('clears the backlog: forms before the cutoff are reviewed at once and refuted claims get an AI second', () => {
    const now = Date.parse('2026-12-15T12:00:00Z')
    const lean = {
      forms: {
        A1: { id: 'A1', paper: '1', user: 'alice', at: '2026-12-15T06:00:00Z' },   // 截止前交：清仓
        A2: { id: 'A2', paper: '2', user: 'carl', at: '2026-12-15T08:00:00Z' },    // 截止后交：交一份审一份
      },
      claims: {
        'A1.claim_1': { id: 'A1.claim_1', form: 'A1', paper: '1', user: 'alice', status: 'pending', reviews: [], equiv: [] },
        'A1.claim_2': { id: 'A1.claim_2', form: 'A1', paper: '1', user: 'alice', status: 'refuted', result: { issue: 1 }, reviews: [], equiv: [] },
        'A2.claim_1': { id: 'A2.claim_1', form: 'A2', paper: '2', user: 'carl', status: 'pending', reviews: [], equiv: [] },
        'A2.claim_2': { id: 'A2.claim_2', form: 'A2', paper: '2', user: 'carl', status: 'refuted', result: { issue: 2 }, reviews: [], equiv: [] },
      },
    } as unknown as LeanData
    const m = (duties = {}) => buildAiTodo(lean, [], null, { now, duties })
    const ids = (k: string, d = {}) => m(d).stages.find((s) => s.key === k)!.items.map((i) => i.id)
    expect(ids('review')).toEqual(['A1'])                 // 不等 24 小时
    expect(ids('review', { 'A1.claim_1': { at: '2026-12-15T10:00:00Z' } })).toEqual([])   // 清仓前派出去的复核还在写：整份先不审
    expect(ids('second')).toEqual(['A1.claim_2'])         // AI 盲写第二版；A2 的等参与者
    expect(ids('second', { 'A1.claim_2': { at: '2026-12-15T10:00:00Z' } })).toEqual([])   // 派出去还在租期里：AI 不抢
  })
})
