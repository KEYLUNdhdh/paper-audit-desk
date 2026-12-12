import { describe, expect, it } from 'vitest'
import { arxivUrl } from '../src/lib/site'

describe('arxivUrl', () => {
  it('keeps the slash in old-style ids like math/0301343', () => {
    expect(arxivUrl('math/0301343')).toBe('https://arxiv.org/abs/math/0301343')
  })

  it('leaves new-style ids alone and still encodes odd characters', () => {
    expect(arxivUrl('2501.01234')).toBe('https://arxiv.org/abs/2501.01234')
    expect(arxivUrl('a b')).toBe('https://arxiv.org/abs/a%20b')
  })
})
