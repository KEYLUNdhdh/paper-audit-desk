import { bundledText, readContent, snapshot } from './content'
import type { DataName, DataMap, LeanData } from './types'
import LeanWorker from './lean.worker?worker&inline'

/** 运行时数据缓存：只缓存解析后的对象，数据仍然每次 cache: 'no-store' 取最新。 */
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
    const res = await readContent(dataUrl(name), { cache: 'no-store', signal })
    if (!res.ok || signal.aborted) return null
    const parsed = name === 'lean' && typeof Worker !== 'undefined'
      ? await parseLean(await res.blob(), signal)
      : await res.json()
    if (signal.aborted || parsed == null) return null
    if (snapshot) {
      // The live export can switch releases while this worker is running.
      if (!source || snapshot[dataPath(name)] !== source) return null
      decoded.set(name, { source, value: parsed })
    } else {
      memo.set(name, parsed)
    }
    return parsed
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
  return readData(name, signal, source)
}

export function cachedData<K extends DataName>(name: K): DataMap[K] | undefined {
  return memo.get(name) as DataMap[K] | undefined
}
