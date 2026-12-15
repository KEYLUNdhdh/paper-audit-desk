// 回访秒开：把每组数据（一次 useData 要的那几个 data/*.json）最近一次完整取到的原始文件
// 存在本机 IndexedDB。再打开页面时先拿这组旧数据显示，同时照常向服务器核对，新的到了就替换。
//
// - 整组读：一组里的文件一起交给页面。
// - 互相依赖算数字的文件必须同一次取齐才存（useData 判定）；只有 late 的大文件（页面本来就
//   单独显示、可以晚到，如论文页的 lean）没取到时，沿用上次存的版本，其余照存新的。
// - 不随前端发版作废：线上数据本来就和前端分开发布（sync-pages），新前端本来就要能读旧一点的数据。
//   只有数据格式改得让旧文件会把新代码弄坏时，才把 FORMAT 加一，旧快照整批丢掉。
// - 存原始 Blob：不在主线程结构化复制十几 MB 的对象；同一文件同一版本（ETag）几组共用一份，
//   没有组再引用的旧版本随写入一起删掉。
// - 读取限时：IndexedDB 卡住（个别浏览器的已知问题）就当没有，页面照常走网络。
// 只存公开数据，不存账号信息。离线快照模式另有自己的存储，不走这里。

/** 本机快照的数据格式版本：只在旧文件的格式会让新前端出错时加一。 */
export const FORMAT = 1

const DB = 'paper-audit-desk-data'
const GROUPS = 'groups'
const BLOBS = 'blobs'
const READ_TIMEOUT = 1500

export interface SavedFile { blob: Blob; tag: string }
export interface SavedGroup { savedAt: string; files: Record<string, SavedFile> }
interface GroupRecord { format: number; savedAt: string; refs: Record<string, string> }

let opening: Promise<IDBDatabase | null> | null = null

function open(): Promise<IDBDatabase | null> {
  if (typeof indexedDB === 'undefined') return Promise.resolve(null)
  opening ??= withTimeout(new Promise<IDBDatabase | null>((resolve) => {
    try {
      const req = indexedDB.open(DB, 1)
      req.onupgradeneeded = () => {
        req.result.createObjectStore(GROUPS)
        req.result.createObjectStore(BLOBS)
      }
      req.onsuccess = () => {
        const db = req.result
        db.onversionchange = () => { db.close(); opening = null }
        resolve(db)
      }
      // 隐私模式、存储被禁用或配额满：当作没有本机存储。
      req.onerror = req.onblocked = () => resolve(null)
    } catch {
      resolve(null)
    }
  }), READ_TIMEOUT)
  return opening
}

export function withTimeout<T>(p: Promise<T | null>, ms: number): Promise<T | null> {
  return Promise.race([p, new Promise<null>(r => setTimeout(() => r(null), ms))])
}

const done = (req: IDBRequest) => new Promise<unknown>((resolve) => {
  req.onsuccess = () => resolve(req.result)
  req.onerror = () => resolve(undefined)
})

const blobKey = (name: string, tag: string) => name + '@' + tag

/**
 * 这次要存的引用：取到的用新版本，没取到的沿用上次存的（同一格式版本）。仍缺文件返回 null。
 * savedAt 是最后一次整组都取到的时间：这次只取到一部分时保留上次的时间。
 */
export function mergeRefs(
  old: { format: number; savedAt: string; refs: Record<string, string> } | undefined,
  names: readonly string[],
  tags: Record<string, string>,
  now: string,
): { refs: Record<string, string>; savedAt: string } | null {
  const prev = old?.format === FORMAT ? old.refs : {}
  const refs: Record<string, string> = {}
  for (const n of names) {
    // 没有 ETag 的文件用存入时间当版本，不和别组共用。
    const ref = n in tags ? blobKey(n, tags[n] || now) : prev[n]
    if (!ref) return null
    refs[n] = ref
  }
  const complete = names.every(n => n in tags)
  return { refs, savedAt: complete || !old || old.format !== FORMAT ? now : old.savedAt }
}

/** 读一组旧数据：没有、格式版本不同、缺文件、读取超时都返回 null。 */
export async function readGroup(key: string, names: readonly string[]): Promise<SavedGroup | null> {
  const db = await open()
  if (!db) return null
  return withTimeout((async () => {
    try {
      const tx = db.transaction([GROUPS, BLOBS], 'readonly')
      const record = await done(tx.objectStore(GROUPS).get(key)) as GroupRecord | undefined
      if (!record || record.format !== FORMAT || names.some(n => !record.refs?.[n])) return null
      const files: Record<string, SavedFile> = {}
      for (const n of names) {
        const blob = await done(tx.objectStore(BLOBS).get(record.refs[n]))
        if (!(blob instanceof Blob)) return null
        files[n] = { blob, tag: record.refs[n].slice(n.length + 1) }
      }
      return { savedAt: record.savedAt, files }
    } catch {
      return null
    }
  })(), READ_TIMEOUT)
}

/**
 * 存一组数据：files 是这次从网上取到的（可能只是 names 的一部分），没取到的沿用上次存的版本。
 * 拼起来仍缺文件（第一次来就断了一份）就不存这一组。和已存的完全一样只更新时间。失败（配额满等）就算了。
 */
export async function writeGroup(key: string, names: readonly string[], files: Record<string, SavedFile>): Promise<void> {
  const db = await open()
  if (!db) return
  try {
    const tx = db.transaction([GROUPS, BLOBS], 'readwrite')
    tx.onerror = tx.onabort = (e) => e.preventDefault()
    const groups = tx.objectStore(GROUPS)
    const blobs = tx.objectStore(BLOBS)
    const old = await done(groups.get(key)) as GroupRecord | undefined
    const now = new Date().toISOString()
    const merged = mergeRefs(old, names, Object.fromEntries(Object.entries(files).map(([n, f]) => [n, f.tag])), now)
    if (!merged) return
    const { refs, savedAt } = merged
    const complete = names.every(n => files[n])
    if (old?.format === FORMAT && names.every(n => old.refs[n] === refs[n])
      && Object.keys(old.refs).length === names.length) {
      if (complete) groups.put({ ...old, savedAt }, key)
      return
    }
    const have = new Set(await done(blobs.getAllKeys()) as string[] ?? [])
    for (const [n, f] of Object.entries(files)) if (!have.has(refs[n])) blobs.put(f.blob, refs[n])
    groups.put({ format: FORMAT, savedAt, refs } satisfies GroupRecord, key)
    // 清理：别的格式版本留下的组，以及没有组再引用的文件版本。
    const all = await done(groups.getAll()) as GroupRecord[] ?? []
    const keys = await done(groups.getAllKeys()) as string[] ?? []
    const used = new Set(Object.values(refs))
    all.forEach((g, i) => {
      if (keys[i] === key) return
      if (g.format !== FORMAT) groups.delete(keys[i])
      else Object.values(g.refs).forEach(r => used.add(r))
    })
    for (const k of have) if (!used.has(k)) blobs.delete(k)
  } catch {
    // 事务开不了：放弃这一次。
  }
}
