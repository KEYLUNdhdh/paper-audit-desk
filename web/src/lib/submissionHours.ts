import type { LeanForm } from './types'
import { participantForm } from './lean'

export type SubmissionWindow = 12 | 24 | 36
const HOUR = 3600000

// Group by Beijing clock hour, anchored to the data timestamp, never to the viewer's clock.
export function submissionHours(forms: LeanForm[], updated: string, hours: SubmissionWindow, peopleOnly: boolean) {
  const end = Date.parse(updated.replace(' ', 'T') + ':59+08:00')
  if (!Number.isFinite(end)) return []
  const start = (Math.floor(end / HOUR) + 1 - hours) * HOUR
  const bins = Array.from({ length: hours }, (_, i) => {
    const date = new Date(start + (i + 8) * HOUR).toISOString()
    return { day: date.slice(5, 10), hour: date.slice(11, 13), entries: [] as LeanForm[] }
  })
  for (const form of forms) {
    if (!form.at || (peopleOnly && !participantForm(form))) continue
    const time = Date.parse(form.at)
    if (time < start || time > end || !Number.isFinite(time)) continue
    bins[Math.floor((time - start) / HOUR)].entries.push(form)
  }
  return bins
}
