import { describe, expect, it } from 'vitest'
import { doiUrl, venueText } from '../src/components/PubMark'

describe('doiUrl', () => {
  it('keeps slashes and encodes # < > ; in old SICI DOIs', () => {
    expect(doiUrl('10.1016/j.ic.2017.06.001')).toBe('https://doi.org/10.1016/j.ic.2017.06.001')
    const url = doiUrl('10.1002/(SICI)1097-0118(199601)21:1<1::AID-JGT1>3.0.CO;2-#')
    expect(url).not.toContain('#')
    expect(url.startsWith('https://doi.org/10.1002/')).toBe(true)
    expect(decodeURIComponent(url.slice('https://doi.org/'.length))).toBe('10.1002/(SICI)1097-0118(199601)21:1<1::AID-JGT1>3.0.CO;2-#')
  })
})

describe('venueText', () => {
  const cvpr = { venue: '2021 IEEE/CVF Conference on Computer Vision and Pattern Recognition (CVPR)', venue_short: 'CVPR', venue_year: 2021 }
  it('uses short name + year in lists', () => {
    expect(venueText(cvpr)).toBe('CVPR 2021')
    expect(venueText({ venue: 'Journal of the American Mathematical Society', venue_short: 'J. Amer. Math. Soc.', venue_year: 2012 })).toBe('J. Amer. Math. Soc. 2012')
    expect(venueText({ venue: 'Discrete Mathematics' })).toBe('Discrete Mathematics')
  })
  it('uses the full name in the drawer without repeating short name or year', () => {
    expect(venueText(cvpr, true)).toBe(cvpr.venue)
    expect(venueText({ venue: 'Journal of the American Mathematical Society', venue_short: 'J. Amer. Math. Soc.', venue_year: 2012 }, true))
      .toBe('Journal of the American Mathematical Society（J. Amer. Math. Soc.），2012')
    expect(venueText({ venue: 'Algebra Number Theory 9 (2015) 2167-2196', venue_year: 2015 })).toBe('Algebra Number Theory 9 (2015) 2167-2196')
    // 名称里的年份和 Crossref 年份不同时，不拼出两个年份
    expect(venueText({ venue: 'Journal of the American Mathematical Society (2010)', venue_short: 'J. Amer. Math. Soc.', venue_year: 2012 }, true))
      .toBe('Journal of the American Mathematical Society (2010)（J. Amer. Math. Soc.）')
    expect(venueText({ venue: 'To appear in Foo (2024)', venue_year: 2025 })).toBe('To appear in Foo (2024)')
    expect(venueText({ venue: 'X (2010)', venue_short: 'X', venue_year: 2012 })).toBe('X 2012')
  })
})
