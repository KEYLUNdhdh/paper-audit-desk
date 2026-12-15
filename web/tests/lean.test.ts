import { describe, expect, it } from 'vitest'
import {
  filterLeanEntries,
  groupClaimsByForm,
  leanClaimNotices,
  leanFileUrl,
  leanFormEntries,
  leanFormNotices,
  leanFormTag,
  leanKpis,
  withLeanText,
  leanStatusTag,
  searchLeanEntries,
} from '../src/lib/lean'
import type { LeanClaim, LeanData, LeanForm } from '../src/lib/types'

const form = (id: string, paper: string, issue: number, extra: Partial<LeanForm> = {}): LeanForm => ({
  id,
  paper,
  issue,
  user: 'alice',
  version: 'v1',
  ...extra,
})

const claim = (id: string, formId: string, status: string, extra: Partial<LeanClaim> = {}): LeanClaim => ({
  id,
  form: formId,
  paper: '1000.0001',
  status,
  label: 'Theorem 1',
  user: 'bob',
  ...extra,
})

function sample(): LeanData {
  return {
    forms: {
      A1: form('A1', '1000.0001', 3),
      A2: form('A2', '1000.0002', 2),
      A3: form('A3', '1000.0003', 1, { all_skipped: true }),
      A4: form('A4', '1000.0004', 0, { all_skipped: 'True' }),
    },
    claims: {
      'A1.claim_10': claim('A1.claim_10', 'A1', 'pending'),
      'A1.claim_1': claim('A1.claim_1', 'A1', 'frozen'),
      'A2.claim_1': claim('A2.claim_1', 'A2', 'proved', { user: 'dave' }),
      'A1.claim_2': claim('A1.claim_2', 'A1', 'frozen'),
      'A1.claim_3': claim('A1.claim_3', 'A1', 'proved'),
      'A1.claim_4': claim('A1.claim_4', 'A1', 'refuted', {
        checked: { user: 'carol' },
        equiv: [{ other: 'A2.claim_1' }],
      }),
    },
  }
}

describe('leanKpis', () => {
  it('counts formalised forms and claim statuses', () => {
    expect(leanKpis(sample())).toEqual({ forms: 2, frozen: 2, proved: 2, done: 1 })
  })

  it('handles missing data', () => {
    expect(leanKpis(null)).toEqual({ forms: 0, frozen: 0, proved: 0, done: 0 })
  })
})

describe('leanStatusTag', () => {
  const lean = sample()

  it('puts Lean 确认 before the double-proof label', () => {
    expect(leanStatusTag(lean.claims!['A1.claim_4'], lean)).toEqual({ label: 'Lean 确认有问题', tone: 'vermilion' })
  })

  it('walks the judge gate: waiting > done, no publicity wait', () => {
    const refuted = { ...lean.claims!['A1.claim_4'], checked: undefined }
    expect(leanStatusTag(refuted, lean)).toEqual({ label: 'Lean 确认 · 等自动关卡', tone: 'amber' })

    // 过了关卡就公示，旧数据里 publish_at 在未来的也一样
    const oldPublishing = { ...refuted, judge: { passed: true, publish_at: '2099-01-01T00:00:00Z' } }
    expect(leanStatusTag(oldPublishing, lean)).toEqual({ label: 'Lean 确认有问题', tone: 'vermilion' })

    const published = { ...refuted, judge: { passed: true, publish_at: '2020-01-01T00:00:00Z' } }
    expect(leanStatusTag(published, lean)).toEqual({ label: 'Lean 确认有问题', tone: 'vermilion' })
  })

  it('pauses a published confirmation when someone objects', () => {
    const disputed = {
      ...lean.claims!['A1.claim_4'],
      checked: undefined,
      judge: { passed: true, publish_at: '2020-01-01T00:00:00Z' },
      reports: [{ status: 'open', issue: 1641 }],
    }
    expect(leanStatusTag(disputed, lean)).toEqual({ label: 'Lean 确认 · 有异议，已撤下公示', tone: 'amber' })
    expect(leanKpis(lean).done).toBe(1)
  })

  it('reports a corrected version or a failed gate', () => {
    const refuted = { ...lean.claims!['A1.claim_4'], checked: undefined }
    expect(leanStatusTag({ ...refuted, judge: { version: { corrected_in: 'v4' } } }, lean)).toEqual({
      label: '已在 v4 改正',
      tone: 'neutral',
    })
    expect(leanStatusTag({ ...refuted, judge: { recompute: { ok: false } } }, lean)).toEqual({
      label: 'Lean 确认 · 自动关卡没通过',
      tone: 'neutral',
    })
  })

  it('falls back to the shared status tags', () => {
    expect(leanStatusTag(lean.claims!['A1.claim_1'], lean)).toEqual({
      label: '已冻结 · 可证明或证伪',
      tone: 'amber',
    })
    expect(leanStatusTag(claim('X.claim_1', 'X', 'second'), lean)).toEqual({
      label: '审计台 AI 第二版 · 只用来证等价',
      tone: 'neutral',
    })
    expect(leanStatusTag(claim('X.claim_1', 'X', 'weird'), lean)).toEqual({ label: 'weird', tone: 'neutral' })
  })
})

describe('groupClaimsByForm', () => {
  it('groups by form and sorts claims naturally by id', () => {
    const grouped = groupClaimsByForm(sample().claims)
    expect([...grouped.keys()].sort()).toEqual(['A1', 'A2'])
    expect(grouped.get('A1')!.map((c) => c.id)).toEqual([
      'A1.claim_1',
      'A1.claim_2',
      'A1.claim_3',
      'A1.claim_4',
      'A1.claim_10',
    ])
    expect(grouped.get('A2')!.map((c) => c.id)).toEqual(['A2.claim_1'])
  })

  it('returns an empty map without claims', () => {
    expect(groupClaimsByForm(undefined).size).toBe(0)
  })
})

describe('leanFormEntries', () => {
  const titles = { '1000.0001': 'Paper One', '1000.0002': 'Paper Two' }
  const entries = leanFormEntries(sample(), titles)

  it('sorts forms by issue descending', () => {
    expect(entries.map((e) => e.id)).toEqual(['A1', 'A2', 'A3', 'A4'])
  })

  it('resolves titles and groups claims into the entry', () => {
    expect(entries[0].title).toBe('Paper One')
    expect(entries[0].claims).toHaveLength(5)
    expect(entries[2].title).toBe('')
  })

  it('tags skipped and normal forms differently', () => {
    expect(entries[0].tag).toEqual({ label: '5 条 · @alice', tone: 'neutral' })
    expect(entries[2].allSkipped).toBe(true)
    expect(entries[2].tag).toEqual({ label: '暂时没法形式化 · @alice', tone: 'neutral' })
    expect(leanFormTag(true, 0, 'bob')).toEqual({ label: '暂时没法形式化 · @bob', tone: 'neutral' })
  })
})

describe('按首页读数筛选命题', () => {
  const data = sample()
  data.forms!.A2.user = 'desk-ai'
  const entries = leanFormEntries(data)
  it('参与者提交排除第二版和整篇跳过', () => {
    expect(filterLeanEntries(entries, 'forms', data).map(e => e.id)).toEqual(['A1'])
    expect(filterLeanEntries(entries, 'all', data)).toBe(entries)
  })
  it.each(['proved', 'frozen', 'done'] as const)('%s 的条数和顶部读数一致，不混入同份提交的其他命题', key => {
    const rows = filterLeanEntries(entries, key, data)
    expect(rows.flatMap(row => row.claims)).toHaveLength(leanKpis(data)[key])
    expect(rows[0].tag.label).toContain(rows[0].claims.length + ' 条')
    expect(rows[0].claims.every(c => c.status === (key === 'done' ? 'refuted' : key))).toBe(true)
    expect(entries[0].claims).toHaveLength(5)
  })
  it('筛选后可检索用户和命题编号', () => {
    const rows = filterLeanEntries(entries, 'frozen', data)
    expect(searchLeanEntries(rows, '@ALICE')).toHaveLength(1)
    expect(searchLeanEntries(rows, 'A1.claim_2')).toHaveLength(1)
    expect(searchLeanEntries(rows, 'A1.claim_3')).toHaveLength(0)
  })
})

describe('searchLeanEntries', () => {
  const titles = { '1000.0001': 'Ness-Helleseth function', '1000.0003': 'Skipped paper' }
  const entries = leanFormEntries(sample(), titles)

  it('matches form id, paper id, title and claim label', () => {
    expect(searchLeanEntries(entries, 'a2').map((e) => e.id)).toEqual(['A2'])
    expect(searchLeanEntries(entries, 'https://arxiv.org/abs/1000.0003v2').map(e => e.id)).toEqual(['A3'])
    expect(searchLeanEntries([{ ...entries[0], paper: 'math/0207208' }], 'math.NT/0207208').map(e => e.paper)).toEqual(['math/0207208'])
    expect(searchLeanEntries(entries, '1000.0003').map((e) => e.id)).toEqual(['A3'])
    expect(searchLeanEntries(entries, 'ness').map((e) => e.id)).toEqual(['A1'])
    expect(searchLeanEntries(entries, 'theorem 1').map((e) => e.id)).toEqual(['A1', 'A2'])
  })

  it('returns every entry for an empty query and none for a miss', () => {
    expect(searchLeanEntries(entries, '  ')).toBe(entries)
    expect(searchLeanEntries(entries, 'no-such-thing')).toEqual([])
  })
})

describe('lean issue notices', () => {
  it('offers prove/refute only for frozen claims, plus misformal unless retired', () => {
    const frozen = leanClaimNotices(claim('A1.claim_1', 'A1', 'frozen'))
    expect(frozen.map((n) => n.key)).toEqual(['prove', 'refute', 'misformal'])
    expect(frozen[0].title).toBe('prove A1.claim_1')
    expect(frozen[0].body).toContain('theorem solution : Audit.A1.claim_1 := by')
    expect(frozen[1].title).toBe('refute A1.claim_1')
    expect(frozen[1].body).toContain('theorem solution : ¬ Audit.A1.claim_1 := by')
    expect(frozen[2].body).toContain('形式化哪里和原文不一致')
    expect(leanClaimNotices(claim('A1.claim_2', 'A1', 'pending')).map((n) => n.key)).toEqual(['misformal'])
    expect(leanClaimNotices(claim('A1.claim_3', 'A1', 'retired'))).toEqual([])
  })

  it('gives form-level review/formalise entries, with a different body when all skipped', () => {
    const normal = leanFormNotices(form('A1', '1000.0001', 3), false)
    expect(normal.map((n) => n.title)).toEqual(['review A1', 'formalise 1000.0001'])
    expect(normal[0].body).toContain('按清单逐条审核')
    expect(normal[1].body).toContain('独立再形式化一遍')
    const skipped = leanFormNotices(form('A3', '1000.0003', 1), true)
    expect(skipped).toHaveLength(1)
    expect(skipped[0].title).toBe('formalise 1000.0003')
    expect(skipped[0].body).toContain('觉得上面的理由不成立')
  })

  it('builds the repository Lean file URL', () => {
    expect(leanFileUrl('A1')).toBe('https://github.com/lizaixi01/paper-audit-desk/blob/main/lean/Audit/A1.lean')
  })
})

describe('withLeanText', () => {
  const lean = {
    forms: { A1: { id: 'A1', paper: 'p' }, A2: { id: 'A2', paper: 'q', skipped: [{ label: 'own', why: 'kept' }] } },
    claims: { 'A1.claim_1': { id: 'A1.claim_1', form: 'A1', paper: 'p', label: 'Thm 1' }, 'A1.claim_2': { id: 'A1.claim_2', form: 'A1', paper: 'p', plain: 'already' } },
  }
  it('returns the list as is until the text arrives', () => {
    expect(withLeanText(lean, null)).toBe(lean)
    expect(withLeanText(null, { claims: {} })).toBeNull()
  })
  it('puts plain text and skipped results back without touching what the data already has', () => {
    const out = withLeanText(lean, {
      claims: { 'A1.claim_1': '白话', 'A1.claim_2': 'other' },
      forms: { A1: [{ label: 'Lemma 2', why: '不成立' }], A2: [{ label: 'x', why: 'y' }] },
    })!
    expect(out.claims!['A1.claim_1']).toEqual({ id: 'A1.claim_1', form: 'A1', paper: 'p', label: 'Thm 1', plain: '白话' })
    expect(out.claims!['A1.claim_2']).toBe(lean.claims['A1.claim_2'])
    expect(out.forms!.A1.skipped).toEqual([{ label: 'Lemma 2', why: '不成立' }])
    expect(out.forms!.A2).toBe(lean.forms.A2)
    expect(lean.claims['A1.claim_1']).not.toHaveProperty('plain')
  })
})
