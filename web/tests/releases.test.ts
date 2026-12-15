import { afterEach, describe, expect, it, vi } from 'vitest'
import { allowedPath, blobId, fetchOverview, RateLimited, nextRelease, probe, type Files, type Release } from '../src/lib/releases'

const summary = (updated: string) => JSON.stringify({ updated, audited: [], statements: 0, found: [], confirmed: [] })
const first = '2026-12-12 11:35'
const second = '2026-12-13 20:50'
const overview = 'data/overview.json'
const revision = 'f'.repeat(40)
const names = 'activity agents ai_usage badges claims directions findings leaderboard lean lean_credits lean_queue overview papers proposals submissions tasks'
const hash = (value: string) => blobId(new TextEncoder().encode(value))

function initial(): Release {
  const files: Files = {}
  const hashes: Files = {}
  for (const name of names.split(' ')) {
    const path = 'data/' + name + '.json'
    files[path] = path === overview ? summary(first) : '[]'
    hashes[path] = 'a'.repeat(40)
  }
  return { files, hashes }
}

async function github(changes: Files, corrupt?: string) {
  const { hashes } = initial()
  for (const [path, body] of Object.entries(changes)) hashes[path] = await hash(body)
  const tree = Object.entries(hashes).map(([path, sha]) => ({ path, sha, type: 'blob' }))
  const requests: string[] = []
  vi.stubGlobal('fetch', vi.fn(async (url: string) => {
    const parsed = new URL(url)
    if (parsed.pathname.endsWith('/ref/heads/main')) return Response.json({ object: { sha: revision } })
    if (parsed.hostname === 'api.github.com') {
      expect(parsed.pathname.endsWith('/trees/' + revision)).toBe(true)
      return Response.json({ tree, truncated: false })
    }
    const path = parsed.pathname.split(parsed.searchParams.has('desk') ? '/main/' : '/' + revision + '/')[1]
    requests.push(path)
    return new Response(path === corrupt ? '{}' : changes[path])
  }))
  return requests
}

afterEach(() => vi.unstubAllGlobals())

describe('公开仓库数据同步', () => {
  it('按 Git blob 格式校验原始字节，排除脚本和非报告路径', async () => {
    expect(await hash('')).toBe('e69de29bb2d1d6434b8b29ae775ad8c2e48c5391')
    expect(allowedPath('reports/2507.06655.md')).toBe(true)
    for (const path of ['reports/../other.md', 'web/index.html', 'data/extra.json', 'reports/a.md?url=x']) {
      expect(allowedPath(path)).toBe(false)
    }
  })

  it('「我的进度」数据可以缺省；有了就同步，格式不对就拒收', async () => {
    expect(allowedPath('data/progress.json')).toBe(true)
    const progress = JSON.stringify({ schema: 1, stages: ['写成 Lean'], kinds: {}, users: {} })
    await github({ [overview]: summary(second) })   // main 上还没有 progress.json：照常同步
    expect((await nextRelease(initial(), second)).files['data/progress.json']).toBeUndefined()
    await github({ [overview]: summary(second), 'data/progress.json': progress })
    expect((await nextRelease(initial(), second)).files['data/progress.json']).toBe(progress)
    await github({ [overview]: summary(second), 'data/progress.json': '[]' })
    await expect(nextRelease(initial(), second)).rejects.toThrow()
  })

  it('命题「谁负责」数据（owners.json）可以缺省；有了就同步，格式不对就拒收', async () => {
    expect(allowedPath('data/owners.json')).toBe(true)
    const owners = JSON.stringify({ schema: 1, owners: { 'A1.claim_1': ['bob', 'duty'] }, says: { duty: '复核' } })
    await github({ [overview]: summary(second) })
    expect((await nextRelease(initial(), second)).files['data/owners.json']).toBeUndefined()
    await github({ [overview]: summary(second), 'data/owners.json': owners })
    expect((await nextRelease(initial(), second)).files['data/owners.json']).toBe(owners)
    await github({ [overview]: summary(second), 'data/owners.json': '{"owners":[]}' })
    await expect(nextRelease(initial(), second)).rejects.toThrow()
  })

  it('同一提交只查询分支，不重复下载论文文件和目录', async () => {
    const current = { ...initial(), revision }
    const requests = await github({})
    expect(await nextRelease(current)).toBe(current)
    expect(requests).toEqual([])
    expect(fetch).toHaveBeenCalledTimes(1)
  })

  it('轻量检查仅获取概览，随后只同步变更和移除的文件', async () => {
    const current = initial()
    current.files['reports/old.md'] = 'old'
    current.hashes['reports/old.md'] = 'a'.repeat(40)
    const requests = await github({ [overview]: summary(second), 'reports/new.md': '新证据', 'web/app.js': 'not data' })
    expect(await probe(Date.now())).toBe(second)
    expect(requests.splice(0)).toEqual([overview])
    const next = await nextRelease(current, second)
    expect(requests.sort()).toEqual([overview, 'reports/new.md'])
    expect(next.files['reports/new.md']).toBe('新证据')
    expect(next.files['reports/old.md']).toBeUndefined()
    expect(next.files['data/lean.json']).toBe(current.files['data/lean.json'])
    expect(current.files[overview]).toBe(summary(first))
  })

  it('下载中途主分支变化、格式不符或版本落后时保留原数据', async () => {
    const current = initial()
    await github({ [overview]: summary(second), 'data/tasks.json': '[{"id":"test"}]' }, 'data/tasks.json')
    await expect(nextRelease(current)).rejects.toThrow('Mismatched')
    await github({ [overview]: summary(second), 'data/tasks.json': '[]' })
    await expect(nextRelease(current)).rejects.toThrow('Invalid data')
    await github({ [overview]: summary('2026-11-01 00:01') })
    await expect(nextRelease(current)).rejects.toThrow('Outdated')
    await github({})
    await expect(nextRelease({ ...current, revision }, second)).rejects.toThrow('not ready')
    expect(current).toEqual(initial())
  })

  it('短暂断开时重试一次，限流时不重试', async () => {
    const get = vi.fn().mockRejectedValueOnce(new TypeError('network reset'))
      .mockResolvedValueOnce(Response.json({ object: { sha: revision } }))
      .mockResolvedValueOnce(new Response(null, { status: 403 }))
    vi.stubGlobal('fetch', get)
    const current = { ...initial(), revision }
    expect(await nextRelease(current)).toBe(current)
    await expect(nextRelease(current)).rejects.toThrow('403')
    expect(get).toHaveBeenCalledTimes(3)
  })

  it('GitHub 限流或返回不完整目录时中止同步', async () => {
    for (const response of [new Response(null, { status: 403 }), Response.json({ truncated: true, tree: [] }), Response.json({ tree: [] })]) {
      vi.stubGlobal('fetch', async (url: string) => url.endsWith('/ref/heads/main')
        ? Response.json({ object: { sha: revision } }) : response)
      await expect(nextRelease(initial())).rejects.toThrow()
    }
  })
})

it('checks progress at 15-second boundaries and rejects incomplete counts', async () => {
  const requests: string[] = []
  vi.stubGlobal('fetch', vi.fn(async (url: string) => {
    requests.push(url)
    return Response.json({ ...JSON.parse(summary(second)), statements: requests.length === 1 ? 4526 : -1 })
  }))
  expect((await fetchOverview(14999)).statements).toBe(4526)
  await expect(fetchOverview(15000)).rejects.toThrow('Invalid overview')
  expect(requests[0]).toContain('overview.json?desk=0')
  expect(requests[1]).toContain('overview.json?desk=1')
})

it('retains the server retry time when the GitHub API reports a rate limit', async () => {
  const until = Math.floor(Date.now() / 1000) + 600
  vi.stubGlobal('fetch', async () => new Response(null, {
    status: 403, headers: { 'x-ratelimit-remaining': '0', 'x-ratelimit-reset': String(until) },
  }))
  const err = await nextRelease(initial()).catch(error => error)
  expect(err).toBeInstanceOf(RateLimited)
  expect(err.until).toBe(until * 1000)
})
