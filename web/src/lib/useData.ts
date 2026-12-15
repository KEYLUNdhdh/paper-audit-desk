import { useCallback, useEffect, useMemo, useRef, useState } from 'react'
import { cachedData, dataPath, loadData, saveGroup, savedGroup, snapshotData } from './data'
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
  /** 网络没取到、正在显示本机存的旧数据时，是那份数据存下的时间（ISO）；否则空串。 */
  stale: string
  retry: () => void
}

/**
 * 并行加载 names：不在 late 里的全部到齐后一次 deliver；late 里的各自到了单独 deliver。
 * 返回全部结果（加载失败的是 null）。
 */
export async function loadInGroups(
  names: readonly DataName[],
  late: readonly DataName[],
  load: (name: DataName) => Promise<unknown>,
  deliver: (part: Record<string, unknown>) => void,
): Promise<Record<string, unknown>> {
  const next: Record<string, unknown> = {}
  const lateSet = new Set(late)
  const get = (n: DataName) => load(n).then((value) => { next[n] = value })
  const early = names.filter(n => !lateSet.has(n))
  const waits = names.filter(n => lateSet.has(n)).map(n => get(n).then(() => deliver({ [n]: next[n] })))
  if (early.length) waits.push(Promise.all(early.map(get)).then(() => deliver(Object.fromEntries(early.map(n => [n, next[n]])))))
  await Promise.all(waits)
  return next
}

/**
 * 并行加载一组 JSON。required 中任何一个缺失都进入错误态；
 * 先展示会话内缓存（切页不闪），随后用网络结果替换。
 *
 * late：可以晚到的大文件（如论文页的 lean）。其余文件到齐后先一起交给页面，
 * late 里的各自到了再交。页面必须对 late 里的数据单独显示加载态，
 * 不能拿缺它的半份数据算数字；不确定就别放进 late，默认全部到齐才交。
 */
export function useData<T extends readonly DataName[]>(
  names: T,
  required: readonly T[number][] = [],
  late: readonly T[number][] = [],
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
  const lateRef = useRef(late)
  lateRef.current = late

  const [state, setState] = useState<{ data: Partial<Loaded<T>>; loading: boolean; error: boolean; stale: string }>(() => {
    const initial: Record<string, unknown> = {}
    for (const n of names) initial[n] = cachedData(n) ?? null
    const missing = required.some((n) => !initial[n])
    return { data: initial as Partial<Loaded<T>>, loading: missing, error: false, stale: '' }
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
      setState(s => s.loading || s.error || Object.keys(s.data).length ? { data: {}, loading: false, error: false, stale: '' } : s)
      return
    }
    const controller = new AbortController()
    setState(s => s.loading ? s : { ...s, loading: true, error: false, stale: '' })
    // 回访秒开（见 store.ts）：这组数据在页面上一份都还没有时，先把本机存的整组旧数据一次交出，
    // 网络结果到了再替换。页面上已有会话内的新数据时不用旧的，免得新旧混在一起。
    let fromNetwork = false
    let savedAt = ''
    let snapshotData: Record<string, unknown> | null = null
    const empty = list.every(n => cachedData(n) == null)
    const stored = empty ? savedGroup(key, list).then((saved) => {
      if (!saved || controller.signal.aborted || fromNetwork) return
      savedAt = saved.savedAt
      snapshotData = saved.data
      setState(s => ({ ...s, data: { ...s.data, ...saved.data } as Partial<Loaded<T>> }))
    }) : Promise.resolve()
    // 非 late 的文件到齐后一起交（互相依赖算数字，不能半份先交）；late 的各自到了再交。
    // loading 仍表示「还有没到的」，error 等全部结束后再判定必需的是否缺。
    loadInGroups(list, lateRef.current, n => loadData(n, controller.signal), (part) => {
      if (controller.signal.aborted) return
      const got = Object.fromEntries(Object.entries(part).filter(([, v]) => v != null))
      if (!Object.keys(got).length) return
      fromNetwork = true
      setState(s => ({ ...s, data: { ...s.data, ...got } }))
    }).then(async (next) => {
      // 非 late 的文件互相依赖算数字，必须这次全取到才存；late 的（页面本来就单独显示、可以晚到）
      // 没取到时沿用本机上次存的版本（中途离开页面、大文件断线也不丢掉已取到的那批）。见 store.ts。
      const got = list.filter(n => next[n] != null)
      if (list.every(n => next[n] != null || lateRef.current.includes(n))) saveGroup(key, list, got)
      await stored   // 本机旧数据先落地（读取本身限时），免得它在最终结果之后才到
      if (controller.signal.aborted) return
      const missing = list.some((n) => next[n] == null)
      const failed = req.some((n) => next[n] == null)
      // 用过本机快照、网络又有没取到的：整组退回快照，不拿快照的单份去补网络的新数据（新旧不混）。
      if (missing && snapshotData) {
        const whole = snapshotData
        setState({ data: whole as Partial<Loaded<T>>, loading: false, error: true, stale: savedAt })
        return
      }
      // 没用快照：网络没取到的保留页面上已有的（会话内）数据，必需的缺了就报错。
      setState((s) => {
        const data: Record<string, unknown> = {}
        const prev = s.data as Record<string, unknown>
        for (const n of list) data[n] = next[n] ?? prev[n] ?? null
        return { data: data as Partial<Loaded<T>>, loading: false, error: failed, stale: '' }
      })
    })
    return () => controller.abort()
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [key, nonce])

  const retry = useCallback(() => setNonce((n) => n + 1), [])
  if (local) {
    const loading = pending.length > 0 && request !== settled
    return {
      data: local, loading, error: !loading && required.some(n => !local[n]), stale: '',
      retry: pending.length ? retry : () => { void refresh() },
    }
  }
  return { ...state, retry }
}
