import { expect, it } from 'vitest'
import { submissionHours } from '../src/lib/submissionHours'
const sample = [
  { id: 'A1', paper: 'a', at: '2026-12-11T15:50:00Z', user: 'ada' },
  { id: 'A2', paper: 'a', at: '2026-12-11T16:10:00Z', user: 'desk-ai' },
  { id: 'A3', paper: 'b', at: '2026-12-11T16:12:00Z', all_skipped: true },
  { id: 'A4', paper: 'c', at: '2026-12-11T16:13:00Z' },
  { id: 'A5', paper: 'c', at: '2026-12-10T16:12:00Z' },
  { id: 'A6', paper: 'c', at: 'bad' },
]
it('buckets through the last recorded minute, including zero hours and a date change', () => {
  const bins = submissionHours(sample, '2026-12-12 00:12', 24, false)
  expect(bins).toHaveLength(24)
  expect(bins.at(-2)).toMatchObject({ day: '12-11', hour: '23', entries: [sample[0]] })
  expect(bins.at(-1)).toMatchObject({ day: '12-12', hour: '00', entries: sample.slice(1, 3) })
  expect(bins.flatMap(b => b.entries)).toHaveLength(3)
})
it('uses the paper index definition of a participant and handles unavailable timestamps', () => {
  expect(submissionHours(sample, '2026-12-12 00:12', 12, true).flatMap(b => b.entries)).toEqual([sample[0]])
  expect(submissionHours(sample, '', 36, false)).toEqual([])
})
