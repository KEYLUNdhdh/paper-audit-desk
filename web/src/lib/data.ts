import { bundledText, readContent, snapshot } from './content'
import type { DataName, DataMap } from './types'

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

export async function loadData<K extends DataName>(name: K): Promise<DataMap[K] | null> {
  const url = dataUrl(name)
  try {
    const res = await readContent(url, { cache: 'no-store' })
    if (!res.ok) return null
    const parsed = (await res.json()) as DataMap[K]
    memo.set(name, parsed)
    return parsed
  } catch {
    return null
  }
}

export function cachedData<K extends DataName>(name: K): DataMap[K] | undefined {
  return memo.get(name) as DataMap[K] | undefined
}
