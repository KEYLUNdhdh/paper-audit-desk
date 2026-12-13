import { afterEach, expect, it, vi } from 'vitest'
import { cachedData, loadData } from '../src/lib/data'

afterEach(() => vi.unstubAllGlobals())

it('ignores a late response after switching to a different page', async () => {
  const old = new AbortController()
  const current = new AbortController()
  let release!: (response: Response) => void
  const pending = new Promise<Response>(resolve => { release = resolve })
  const fetcher = vi.fn().mockReturnValueOnce(pending).mockResolvedValueOnce(Response.json({ statements: 5 }))
  vi.stubGlobal('fetch', fetcher)
  const stale = loadData('overview', old.signal)
  old.abort()
  expect(await loadData('overview', current.signal)).toEqual({ statements: 5 })
  release(Response.json({ statements: 1 }))
  expect(await stale).toBeNull()
  expect(cachedData('overview')).toEqual({ statements: 5 })
  expect(fetcher.mock.calls[0][1].signal).toBe(old.signal)
})

it('can read proofs without repeating the download if workers are unavailable', async () => {
  const fetcher = vi.fn(async () => Response.json({ forms: {}, claims: {} }))
  vi.stubGlobal('fetch', fetcher)
  vi.stubGlobal('Worker', class {
    constructor() { throw new Error('Blocked by policy') }
  })
  expect(await loadData('lean', new AbortController().signal)).toEqual({ forms: {}, claims: {} })
  expect(fetcher).toHaveBeenCalledOnce()
})
