import { afterEach, expect, it, vi } from 'vitest'
import { bundledText, loadPart, partId } from '../src/lib/content'
import { createHash } from 'node:crypto'

const marker = (s: string) => 'sha256:' + createHash('sha256').update(s).digest('hex')
afterEach(() => { vi.unstubAllGlobals() })

it('leaves embedded and refreshed data inline, and accepts only local content hashes', async () => {
  const request = vi.fn()
  vi.stubGlobal('fetch', request)
  for (const text of ['{"claims":{}}', 'sha256:../../foo', 'https://example.com', 'sha256:' + 'x'.repeat(64)]) {
    expect(partId(text)).toBeUndefined()
    expect(await loadPart(text)).toBe(text)
    expect(bundledText(text)).toBe(text)
  }
  expect(request).not.toHaveBeenCalled()
})

it('loads one verified UTF-8 copy per asset, sharing simultaneous requests', async () => {
  const text = '论文与 Lean 命题'
  const key = marker(text)
  const request = vi.fn(async () => new Response(text))
  vi.stubGlobal('fetch', request)
  expect(bundledText(key)).toBeUndefined()
  expect(await Promise.all([loadPart(key), loadPart(key)])).toEqual([text, text])
  expect(await loadPart(key)).toBe(text)
  expect(bundledText(key)).toBe(text)
  expect(request).toHaveBeenCalledTimes(1)
  expect(request).toHaveBeenCalledWith('./files/' + key.slice(7) + '.txt', expect.anything())
})

it('does not cache a missing or mismatched file and permits retry', async () => {
  const key = marker('correct')
  const request = vi.fn()
    .mockResolvedValueOnce(new Response(null, { status: 404 }))
    .mockResolvedValueOnce(new Response('corrupt'))
    .mockResolvedValueOnce(new Response('correct'))
  vi.stubGlobal('fetch', request)
  await expect(loadPart(key)).rejects.toThrow('Unable')
  await expect(loadPart(key)).rejects.toThrow('Invalid')
  expect(bundledText(key)).toBeUndefined()
  expect(await loadPart(key)).toEqual('correct')
})
