import { expect, it } from 'vitest'
import { FORMAT, mergeRefs } from '../src/lib/store'

const NOW = '2026-12-15T12:00:00.000Z'
const OLD = { format: FORMAT, savedAt: '2026-12-14T08:00:00.000Z', refs: { tasks: 'tasks@"a"', lean: 'lean@"b"' } }

it('saves a complete group with fresh refs and the current time', () => {
  expect(mergeRefs(OLD, ['tasks', 'lean'], { tasks: '"c"', lean: '"d"' }, NOW))
    .toEqual({ refs: { tasks: 'tasks@"c"', lean: 'lean@"d"' }, savedAt: NOW })
})

it('keeps the previous version of a file that did not arrive, and the previous time', () => {
  expect(mergeRefs(OLD, ['tasks', 'lean'], { tasks: '"c"' }, NOW))
    .toEqual({ refs: { tasks: 'tasks@"c"', lean: 'lean@"b"' }, savedAt: OLD.savedAt })
})

it('saves nothing when a file is missing and there is no usable earlier copy', () => {
  expect(mergeRefs(undefined, ['tasks', 'lean'], { tasks: '"c"' }, NOW)).toBeNull()
  expect(mergeRefs({ ...OLD, format: FORMAT - 1 }, ['tasks', 'lean'], { tasks: '"c"' }, NOW)).toBeNull()
})

it('uses the save time as the version of a file without ETag', () => {
  expect(mergeRefs(undefined, ['tasks'], { tasks: '' }, NOW)?.refs).toEqual({ tasks: 'tasks@' + NOW })
})
