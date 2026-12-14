import { describe, expect, it } from 'vitest'
import { doiUrl } from '../src/components/PubMark'

describe('doiUrl', () => {
  it('keeps slashes and encodes # < > ; in old SICI DOIs', () => {
    expect(doiUrl('10.1016/j.ic.2017.06.001')).toBe('https://doi.org/10.1016/j.ic.2017.06.001')
    const url = doiUrl('10.1002/(SICI)1097-0118(199601)21:1<1::AID-JGT1>3.0.CO;2-#')
    expect(url).not.toContain('#')
    expect(url.startsWith('https://doi.org/10.1002/')).toBe(true)
    expect(decodeURIComponent(url.slice('https://doi.org/'.length))).toBe('10.1002/(SICI)1097-0118(199601)21:1<1::AID-JGT1>3.0.CO;2-#')
  })
})
