import { bundledText, readContent, snapshot } from './content'
import type { DataName, DataMap, LeanData } from './types'
import LeanWorker from './lean.worker?worker&inline'

/** 运行时数据缓存：只缓存解析后的对象，数据仍然每次 cache: 'no-store' 取最新。 */
const memo = new Map<DataName, unknown>()
const decoded = new Map<DataName, { source: string; value: unknown }>()

// Unchanged JSON is parsed at most once, even when several routes use it.
export function snapshotData(name: DataName): unknown {
  const source = bundledText(snapshot?.['data/' + name + '.json'])
  if (!source) return null
  const saved = decoded.get(name)
  if (saved?.source === source) return saved.value
  const value: unknown = JSON.parse(source)
  decoded.set(name, { source, value })
  return value
}

export const dataUrl = (name: DataName): string =>
  `${import.meta.env.BASE_URL}data/${name}.json`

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
      abort = () => resolve(null)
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

export async function loadData<K extends DataName>(name: K, signal: AbortSignal): Promise<DataMap[K] | null> {
  try {
    const res = await readContent(dataUrl(name), { cache: 'no-store', signal })
    if (!res.ok || signal.aborted) return null
    const parsed = name === 'lean' && typeof Worker !== 'undefined'
      ? await parseLean(await res.blob(), signal)
      : await res.json()
    if (signal.aborted || parsed == null) return null
    memo.set(name, parsed)
    return parsed
  } catch {
    return null
  }
}

export function cachedData<K extends DataName>(name: K): DataMap[K] | undefined {
  return memo.get(name) as DataMap[K] | undefined
}
