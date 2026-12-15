import { describe, expect, it } from 'vitest'
import { claimOwner } from '../src/lib/owners'

describe('claimOwner', () => {
  const data = {
    owners: { 'A1.claim_1': ['Bob', 'duty'], 'A1.claim_2': ['', 'review'], 'A1.claim_3': ['desk-ai', 'gate'] } as Record<string, [string, string]>,
    says: { duty: '复核：照原文盲写第二版', review: '等派人复核', gate: '公示前对照原文复核写法' },
  }
  it('translates backend owners only', () => {
    expect(claimOwner(data, 'A1.claim_1')).toEqual({ who: 'Bob', ai: false, code: 'duty', say: '复核：照原文盲写第二版' })
    expect(claimOwner(data, 'A1.claim_2')).toMatchObject({ who: '', ai: false, say: '等派人复核' })
    expect(claimOwner(data, 'A1.claim_3')).toMatchObject({ ai: true })
    expect(claimOwner(data, 'A9.claim_1')).toBeNull()
    expect(claimOwner(null, 'A1.claim_1')).toBeNull()
    expect(claimOwner({ owners: { x: ['a', 'zzz'] } }, 'x')?.say).toBe('zzz')
  })
})
