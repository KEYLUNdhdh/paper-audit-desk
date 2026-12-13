import { describe, expect, it } from 'vitest'
import { arxivUrl, claimPrompt } from '../src/lib/site'

describe('arxivUrl', () => {
  it('keeps the slash in old-style ids like math/0301343', () => {
    expect(arxivUrl('math/0301343')).toBe('https://arxiv.org/abs/math/0301343')
  })

  it('leaves new-style ids alone and still encodes odd characters', () => {
    expect(arxivUrl('2501.01234')).toBe('https://arxiv.org/abs/2501.01234')
    expect(arxivUrl('a b')).toBe('https://arxiv.org/abs/a%20b')
  })
})

describe('claimPrompt', () => {
  it('reflects the 1–50 bounty scale and landmark floor of ×20', () => {
    expect(claimPrompt('1607.00133', 'T', 10910, 'AI 理论')).toContain('赏金 ×34.8')
    expect(claimPrompt('1604.03655', 'T', 208, 'AI 理论', true)).toContain('赏金 ×20')
    expect(claimPrompt('math/0409186', 'T', 17078, '数论与代数', true)).toContain('赏金 ×43.6')
  })
})
