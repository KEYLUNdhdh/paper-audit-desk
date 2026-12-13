import { useCallback, useEffect, useMemo, useRef, useState } from 'react'
import { cachedData, dataPath, loadData, snapshotData } from './data'
import { snapshot } from './content'
import { refresh, useFileVersion } from './live'
import type { DataMap, DataName } from './types'

type Loaded<T extends readonly DataName[]> = {
  [K in T[number]]: DataMap[K] | null
}

export interface DataState<T extends readonly DataName[]> {
  data: Partial<Loaded<T>>
  loading: boolean
  error: boolean
  retry: () => void
}

/**
 * 并行加载一组 JSON。required 中任何一个缺失都进入错误态；
 * 先展示会话内缓存（切页不闪），随后用网络结果替换。
 */
export function useData<T extends readonly DataName[]>(
  names: T,
  required: readonly T[number][] = [],
): DataState<T> {
  const key = names.join('|')
  const version = useFileVersion(names.map(dataPath))
  const [nonce, setNonce] = useState(0)
  const [settled, setSettled] = useState('')
  const request = [key, version, nonce].join(':')
  const local = useMemo(() => {
    if (!snapshot) return null
    return Object.fromEntries(names.map(n => [n, snapshotData(n)])) as Partial<Loaded<T>>
  }, [key, version, settled])
  const namesRef = useRef(names)
  namesRef.current = names
  const requiredRef = useRef(required)
  requiredRef.current = required

  const [state, setState] = useState<{ data: Partial<Loaded<T>>; loading: boolean; error: boolean }>(() => {
    const initial: Record<string, unknown> = {}
    for (const n of names) initial[n] = cachedData(n) ?? null
    const missing = required.some((n) => !initial[n])
    return { data: initial as Partial<Loaded<T>>, loading: missing, error: false }
  })
  const pending = useMemo(() => local
    ? names.filter((n: T[number]) => local[n] == null && snapshot?.[dataPath(n)])
    : [], [local])
  useEffect(() => {
    if (!pending.length || request === settled) return
    const controller = new AbortController()
    void Promise.all(pending.map(n => loadData(n, controller.signal))).then(() => {
      if (!controller.signal.aborted) setSettled(request)
    })
    return () => controller.abort()
  }, [pending, request, settled])

  useEffect(() => {
    if (snapshot) return
    const list = namesRef.current
    const req = requiredRef.current

    if (!list.length) {
      setState(s => s.loading || s.error || Object.keys(s.data).length ? { data: {}, loading: false, error: false } : s)
      return
    }
    const controller = new AbortController()
    setState(s => s.loading ? s : { ...s, loading: true, error: false })
    Promise.all(list.map(n => loadData(n, controller.signal))).then((values) => {
      if (controller.signal.aborted) return
      const next: Record<string, unknown> = {}
      list.forEach((n, i) => { next[n] = values[i] })
      const missing = req.some((n) => !next[n])
      setState({ data: next as Partial<Loaded<T>>, loading: false, error: missing })
    })
    return () => controller.abort()
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [key, nonce])

  const retry = useCallback(() => setNonce((n) => n + 1), [])
  if (local) {
    const loading = pending.length > 0 && request !== settled
    return {
      data: local, loading, error: !loading && required.some(n => !local[n]),
      retry: pending.length ? retry : () => { void refresh() },
    }
  }
  return { ...state, retry }
}
