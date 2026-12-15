import { bundledText, readContent, snapshot } from './content'
import type { DataName, DataMap, LeanData } from './types'
import LeanWorker from './lean.worker?worker&inline'
import { readGroup, writeGroup, type SavedFile } from './store'

/** 运行时数据缓存：只缓存解析后的对象。数据每次用 cache: 'no-cache' 向服务器核对，
 *  没变时服务器回 304、不重新下载；变了才取新的。 */
const memo = new Map<DataName, unknown>()
const decoded = new Map<DataName, { source: string; value: unknown }>()

export const dataPath = (name: DataName) => 'data/' + name + '.json'

// Keep the small embedded datasets immediately available. Uncached proofs
// and external parts go through loadData after render, even on file: URLs.
export function snapshotData(name: DataName): unknown {
  const source = snapshot?.[dataPath(name)]
  if (!source) return null
  const saved = decoded.get(name)
  if (saved?.source === source) return saved.value
  if (name === 'lean') return null
  const text = bundledText(source)
  if (!text) return null
  const value: unknown = JSON.parse(text)
  decoded.set(name, { source, value })
  return value
}

export const dataUrl = (name: DataName): string =>
  import.meta.env.BASE_URL + dataPath(name)

// 网页的 lean 读瘦身版 data/lean_list.json（tools/web_data.py 生成：删掉网页不读的长文本，
// 白话说明和跳过理由另放 lean_text.json），压缩后约为 lean.json 的十分之一。
// 还没生成时退回完整的 lean.json（自带文字）。离线快照仍按 lean.json 打包。
const LEAN_LIST = 'data/lean_list.json'
const NO_CACHE: RequestInit = { cache: 'no-cache' }

async function fetchData(name: DataName, signal: AbortSignal) {
  if (name === 'lean' && !snapshot) {
    const slim = await readContent(import.meta.env.BASE_URL + LEAN_LIST, { ...NO_CACHE, signal })
    if (slim.ok || signal.aborted) return slim
  }
  return readContent(dataUrl(name), { ...NO_CACHE, signal })
}

// A proof catalogue can exceed 18 MB. Let the browser share its Blob with a
// worker so JSON decoding doesn't block an incoming route or the next click.
async function parseLean(blob: Blob, signal: AbortSignal) {
  signal.throwIfAborted()
  let worker: Worker | undefined
  let abort: (() => void) | undefined
  try {
    worker = new LeanWorker()
    const parser = worker
    return await new Promise<LeanData | null>((resolve, reject) => {
      parser.onmessage = e => resolve(e.data)
      parser.onerror = parser.onmessageerror = reject
      abort = () => {
        parser.terminate()
        worker = undefined
        resolve(null)
      }
      signal.addEventListener('abort', abort, { once: true })
      parser.postMessage(blob)
    })
  } catch {
    // A restrictive content security policy can forbid workers.
    signal.throwIfAborted()
    return new Response(blob).json()
  } finally {
    if (abort) signal.removeEventListener('abort', abort)
    worker?.terminate()
  }
}

async function readData<K extends DataName>(name: K, signal: AbortSignal, source?: string): Promise<DataMap[K] | null> {
  try {
    const res = await fetchData(name, signal)
    if (!res.ok || signal.aborted) return null
    // 服务器给的版本标记：本机存的是同一版本就不重写（见 store.ts）。
    const tag = res.headers.get('etag') || res.headers.get('last-modified') || ''
    const blob = await res.blob()
    const parsed = await parseBlob(name, blob, signal)
    if (signal.aborted || parsed == null) return null
    if (snapshot) {
      // The live export can switch releases while this worker is running.
      if (!source || snapshot[dataPath(name)] !== source) return null
      decoded.set(name, { source, value: parsed })
    } else {
      memo.set(name, parsed)
      fetched.set(name, { blob, tag })
    }
    return parsed as DataMap[K]
  } catch {
    return null
  }
}

// Multiple panels can request the same release in one render. Keep one worker
// per source, but let each panel unsubscribe without cancelling its neighbours.
type LeanReader = (value: LeanData | null) => void
const pendingLean = new Map<string, { controller: AbortController; readers: Set<LeanReader> }>()

function startLean(source: string) {
  const job = { controller: new AbortController(), readers: new Set<LeanReader>() }
  pendingLean.set(source, job)
  void readData('lean', job.controller.signal, source).then(value => {
    if (pendingLean.get(source) !== job) return
    pendingLean.delete(source)
    for (const finish of job.readers) finish(value)
  })
  return job
}

function sharedLean(source: string, signal: AbortSignal): Promise<LeanData | null> {
  if (signal.aborted) return Promise.resolve(null)
  const cached = snapshotData('lean') as LeanData | null
  if (cached) return Promise.resolve(cached)
  const job = pendingLean.get(source) ?? startLean(source)
  return new Promise(resolve => {
    const finish: LeanReader = value => {
      signal.removeEventListener('abort', cancel)
      resolve(value)
    }
    const cancel = () => {
      job.readers.delete(finish)
      if (!job.readers.size) {
        pendingLean.delete(source)
        job.controller.abort()
      }
      resolve(null)
    }
    job.readers.add(finish)
    signal.addEventListener('abort', cancel, { once: true })
  })
}

export function loadData<K extends DataName>(name: K, signal: AbortSignal): Promise<DataMap[K] | null> {
  const source = snapshot?.[dataPath(name)]
  if (name === 'lean' && source) return sharedLean(source, signal) as Promise<DataMap[K] | null>
  // 离线快照没有打包的文件（如 lean_text，快照里的 lean.json 自带文字）不去网上取。
  if (snapshot && !source) return Promise.resolve(null)
  return readData(name, signal, source)
}

// 回访秒开（见 store.ts）：本次会话从网上取到的每份原始文件，整组取齐后由 useData 存进本机。
const fetched = new Map<DataName, SavedFile>()

async function parseBlob(name: DataName, blob: Blob, signal: AbortSignal): Promise<unknown> {
  // lean / lean_text 各有几 MB：交给 worker 解析，不卡主线程。
  if ((name === 'lean' || name === 'lean_text') && typeof Worker !== 'undefined') return parseLean(blob, signal)
  return JSON.parse(await blob.text())
}

/** 存下这一组：got 是这次从网上取到的那几份，其余沿用本机上次存的（见 store.ts writeGroup）。 */
export function saveGroup(key: string, names: readonly DataName[], got: readonly DataName[]): void {
  const files: Record<string, SavedFile> = {}
  for (const n of got) {
    const f = fetched.get(n)
    if (f) files[n] = f
  }
  if (Object.keys(files).length) void writeGroup(key, names, files)
}

// 同一组被几个组件同时要（如看板上两个面板都要 lean）时，只读、只解析一次。
const reading = new Map<string, Promise<{ savedAt: string; data: Record<string, unknown> } | null>>()

/** 读本机存的整组旧数据并解析；任何一份缺失或解析失败都返回 null（宁可不用，不交半份）。 */
export function savedGroup(key: string, names: readonly DataName[]) {
  let job = reading.get(key)
  if (!job) {
    job = (async () => {
      const group = await readGroup(key, names)
      if (!group) return null
      try {
        const signal = new AbortController().signal
        const values = await Promise.all(names.map(n => parseBlob(n, group.files[n].blob, signal)))
        if (values.some(v => v == null)) return null
        return { savedAt: group.savedAt, data: Object.fromEntries(names.map((n, i) => [n, values[i]])) }
      } catch {
        return null
      }
    })().finally(() => reading.delete(key))
    reading.set(key, job)
  }
  return job
}

export function cachedData<K extends DataName>(name: K): DataMap[K] | undefined {
  return memo.get(name) as DataMap[K] | undefined
}
