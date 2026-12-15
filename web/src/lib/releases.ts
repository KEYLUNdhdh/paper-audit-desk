// The exporter and the browser use the same public data contract. Never load
// application code, actions, or URLs supplied by a tree entry.
import type { DataName, Overview } from './types.ts'

const repo = 'lizaixi01/paper-audit-desk'
const raw = 'https://raw.githubusercontent.com/' + repo + '/'
const git = 'https://api.github.com/repos/' + repo + '/git/'
const datasets = [
  'activity', 'agents', 'ai_usage', 'badges', 'claims', 'directions', 'findings',
  'leaderboard', 'lean', 'lean_credits', 'lean_queue', 'overview', 'papers',
  'owners', 'progress', 'proposals', 'submissions', 'tasks', 'duties',
] satisfies DataName[]
const paths = new Set(datasets.map(name => 'data/' + name + '.json'))
// 新加的数据文件在机器人第一次写出之前 main 上没有：允许缺省，页面自己显示「还在生成」。
const optional = new Set(['data/progress.json', 'data/owners.json', 'data/duties.json'])
export type Files = Record<string, string>
export interface Release { revision?: string; hashes: Files; files: Files }

export function allowedPath(path: string) {
  return paths.has(path) || /^reports\/[a-z0-9][\w.-]*\.md$/i.test(path)
}

const object = (v: unknown): v is Record<string, unknown> => !!v && typeof v === 'object' && !Array.isArray(v)
const text = (v: unknown) => typeof v === 'string' && v.length > 0

export function validDataset(path: string, v: unknown) {
  switch (path) {
    case 'data/overview.json':
      return object(v) && typeof v.updated === 'string' && /^\d{4}-\d\d-\d\d \d\d:\d\d$/.test(v.updated)
        && (v.owned_unreviewed === undefined || (object(v.owned_unreviewed) && Object.values(v.owned_unreviewed).every(text)))
        && Array.isArray(v.audited) && Array.isArray(v.found) && Array.isArray(v.confirmed)
    case 'data/lean.json':
      return object(v) && object(v.forms) && object(v.claims)
        && Object.values(v.forms).every(row => object(row) && text(row.id) && text(row.paper))
        && Object.values(v.claims).every(row => object(row) && text(row.id) && text(row.paper) && text(row.form))
    case 'data/claims.json': return object(v) && Object.values(v).every(object)
    case 'data/progress.json': return object(v) && object(v.users) && object(v.kinds) && Array.isArray(v.stages)
    case 'data/owners.json': return object(v) && object(v.owners) && object(v.says)
    case 'data/duties.json': return object(v) && Object.values(v).every(row => object(row) && text(row.user) && text(row.at))
    case 'data/activity.json': return object(v) && object(v.users)
    case 'data/agents.json':
      return object(v) && [v.models, v.harnesses, v.matrix].every(list => Array.isArray(list) && list.every(object))
    case 'data/tasks.json':
    case 'data/directions.json':
    case 'data/papers.json':
      return Array.isArray(v) && v.length > 0 && v.every(row => object(row) && text(row.id))
    default: return paths.has(path) && Array.isArray(v) && v.every(object)
  }
}

export function publicationTime(files: Files): string {
  return JSON.parse(files['data/overview.json']).updated
}

// GitHub's blob ID covers the exact bytes, including the length of the UTF-8 body.
export async function blobId(body: Uint8Array) {
  const header = new TextEncoder().encode('blob ' + body.length + '\0')
  const data = new Uint8Array(header.length + body.length)
  data.set(header)
  data.set(body, header.length)
  const result = await crypto.subtle.digest('SHA-1', data)
  return Array.from(new Uint8Array(result), b => b.toString(16).padStart(2, '0')).join('')
}

async function get(url: string, timeout: number) {
  const options: RequestInit = {
    signal: AbortSignal.timeout(timeout), cache: 'no-store', referrerPolicy: 'no-referrer', credentials: 'omit',
  }
  // A transient reset should not discard the entire batch. Share the timeout
  // across both attempts, and never retry a rate-limit or other HTTP error.
  const response = await fetch(url, options).catch(async error => {
    if (!(error instanceof TypeError) || options.signal?.aborted) throw error
    await new Promise(resolve => setTimeout(resolve, 500))
    return fetch(url, options)
  })
  if (!response.ok) {
    if (response.status === 429 || (response.status === 403 && response.headers.get('x-ratelimit-remaining') === '0')) {
      const reset = Number(response.headers.get('x-ratelimit-reset')) * 1000
      const retry = Number(response.headers.get('retry-after')) * 1000
      throw new RateLimited(Math.max(reset || 0, Date.now() + (retry || 60_000)))
    }
    throw Error('GitHub HTTP ' + response.status)
  }
  return response
}

export class RateLimited extends Error {
  until: number
  constructor(until: number) {
    super('GitHub rate limit')
    this.until = until
  }
}

export async function fetchOverview(now: number, url = raw + 'main/data/overview.json') {
  const response = await get(url + '?desk=' + Math.floor(now / 15_000), 12_000)
  const overview = await response.json()
  if (!validDataset('data/overview.json', overview)
    || !Number.isSafeInteger(overview.statements) || overview.statements < 0
    || !overview.audited.every(text)
    || !overview.found.every((row: unknown) => object(row) && text(row.paper) && text(row.stage))) {
    throw Error('Invalid overview')
  }
  return overview as Overview & { updated: string }
}

export async function probe(now: number) {
  return (await fetchOverview(now)).updated
}

async function index(revision: string) {
  const response = await get(git + 'trees/' + revision + '?recursive=1', 15000)
  const tree = await response.json()
  if (tree.truncated || !Array.isArray(tree.tree)) throw Error('Incomplete tree')
  const hashes: Files = {}
  for (const item of tree.tree) {
    if (item.type !== 'blob' || !allowedPath(item.path)) continue
    if (!/^[0-9a-f]{40}$/.test(item.sha)) throw Error('Invalid blob ID')
    hashes[item.path] = item.sha
  }
  if ([...paths].some(path => !hashes[path] && !optional.has(path))) throw Error('Missing dataset')
  return hashes
}

// Resolve main exactly once. Both the tree and its files must point at that
// commit, even if another commit lands or the branch CDN is still catching up.
export async function nextRelease(current: Release, minimumTime?: string): Promise<Release> {
  const ref = await (await get(git + 'ref/heads/main', 12000)).json()
  const revision = ref.object?.sha
  if (typeof revision !== 'string' || !/^[0-9a-f]{40}$/.test(revision)) throw Error('Invalid GitHub revision')
  if (current.revision === revision) {
    if (minimumTime && publicationTime(current.files) < minimumTime) throw Error('GitHub index not ready')
    return current
  }
  const hashes = await index(revision)
  const files: Files = {}
  const changed: string[] = []
  for (const path in hashes) {
    if (hashes[path] === current.hashes[path] && current.files[path] !== undefined) files[path] = current.files[path]
    else changed.push(path)
  }
  async function download() {
    while (changed.length) {
      const path = changed.pop()!
      const response = await get(raw + revision + '/' + path, 45000)
      const bytes = new Uint8Array(await response.arrayBuffer())
      if (await blobId(bytes) !== hashes[path]) throw Error('Mismatched GitHub blob: ' + path)
      const value = new TextDecoder('utf-8', { fatal: true }).decode(bytes)
      if (paths.has(path)) {
        const data = JSON.parse(value)
        if (!validDataset(path, data)) throw Error('Invalid data: ' + path)
        files[path] = JSON.stringify(data)
      } else files[path] = value
    }
  }
  await Promise.all(Array.from({ length: Math.min(4, changed.length) }, download))
  const stamp = publicationTime(files)
  if ((minimumTime && stamp < minimumTime) || (current.files['data/overview.json'] && stamp < publicationTime(current.files))) {
    throw Error('Outdated GitHub release')
  }
  return { revision, hashes, files }
}
