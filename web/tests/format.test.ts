import { describe, expect, it } from 'vitest'
import { FAME_MAX, LANDMARK_FAME, auditWorth, bountyOf, bool, leadRank, num, paperQuery, pct, relTime, term } from '../src/lib/format'

describe('num', () => {
  it('coerces JSON strings and rejects junk', () => {
    expect(num('111')).toBe(111)
    expect(num('')).toBe(0)
    expect(num(null)).toBe(0)
    expect(num('x')).toBe(0)
  })
})

describe('bool', () => {
  it('accepts the string booleans used by data/*.json', () => {
    expect(bool('True')).toBe(true)
    expect(bool(true)).toBe(true)
    expect(bool('False')).toBe(false)
    expect(bool(null)).toBe(false)
  })
})

describe('term', () => {
  it('trims, lowercases and strips a leading @', () => {
    expect(term('  @Alice ')).toBe('alice')
  })
})

describe('paperQuery', () => {
  it('normalizes old-style arXiv subcategory ids before searching', () => {
    expect(paperQuery('math.NT/0207208')).toBe('math/0207208')
    expect(paperQuery('https://ARXIV.ORG/pdf/math.NT/0207208v3.PDF#page=2')).toBe('math/0207208')
    expect(paperQuery('arXiv:hep-th/9212084v1')).toBe('hep-th/9212084')
    expect(paperQuery('math.NT/notes')).toBe('math.nt/notes')
  })
})

describe('bountyOf', () => {
  it('is √citations ÷ 3 between 1 and 50, with landmark floor 20, like tools/ci.py fame', () => {
    expect(FAME_MAX).toBe(50)
    expect(LANDMARK_FAME).toBe(20)
    expect(bountyOf(100)).toBe(3.3)
    expect(bountyOf('1000')).toBe(10.5)
    expect(bountyOf(50)).toBe(2.4)
    expect(bountyOf(9)).toBe(1)
    expect(bountyOf(null)).toBe(1)
    expect(bountyOf(3600)).toBe(20)
    expect(bountyOf(4551)).toBe(22.5)
    expect(bountyOf(10000)).toBe(33.3)
    expect(bountyOf(10910)).toBe(34.8)
    expect(bountyOf(17078, true)).toBe(43.6)
    expect(bountyOf(22500)).toBe(50)
    expect(bountyOf(1e6)).toBe(50)
    expect(bountyOf(1e6, true)).toBe(50)
    expect(bountyOf(3, true)).toBe(20)
    expect(bountyOf(208, true)).toBe(20)
    expect(auditWorth(43.6)).toBe(2180)
  })
})

describe('pct', () => {
  it('formats progress with one decimal', () => {
    expect(pct(1, 3)).toBe('33.3%')
    expect(pct(0, 0)).toBe('0%')
  })
})

describe('leadRank', () => {
  it('ranks substantive leads first', () => {
    expect(leadRank({ leads: [{ severity: '实质性' }] })).toBe(0)
    expect(leadRank({ leads: [{ severity: '轻微' }] })).toBe(1)
    expect(leadRank({})).toBe(2)
  })
})

describe('relTime', () => {
  const now = Date.parse('2026-12-11T12:00:00Z')
  const ago = (ms: number) => new Date(now - ms).toISOString()

  it('covers just now, minutes, hours and days', () => {
    expect(relTime(ago(30_000), now)).toBe('刚刚')
    expect(relTime(ago(5 * 60_000), now)).toBe('5 分钟前')
    expect(relTime(ago(3 * 3_600_000), now)).toBe('3 小时前')
    expect(relTime(ago(2 * 86_400_000), now)).toBe('2 天前')
  })

  it('rounds down at unit boundaries', () => {
    expect(relTime(ago(59_000), now)).toBe('刚刚')
    expect(relTime(ago(60_000), now)).toBe('1 分钟前')
    expect(relTime(ago(59 * 60_000), now)).toBe('59 分钟前')
    expect(relTime(ago(60 * 60_000), now)).toBe('1 小时前')
    expect(relTime(ago(24 * 3_600_000), now)).toBe('1 天前')
  })

  it('falls back to a date after 30 days and handles missing/future values', () => {
    expect(relTime(ago(30 * 86_400_000), now)).toBe('30 天前')
    expect(relTime(ago(31 * 86_400_000), now)).toBe('2026-11-10')
    expect(relTime(ago(-60_000), now)).toBe('刚刚')
    expect(relTime('', now)).toBe('—')
    expect(relTime('not-a-date', now)).toBe('—')
  })
})

