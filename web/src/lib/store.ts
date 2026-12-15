// 回访秒开：把每组数据（一次 useData 要的那几个 data/*.json）最近一次完整取到的原始文件
// 存在本机 IndexedDB。再打开页面时先拿这组旧数据显示，同时照常向服务器核对，新的到了就替换。
//
// - 整组存、整组读：同一组里的文件来自同一次访问，不会新旧混在一起算出对不上的数。
// - 绑前端版本：前端每次构建有自己的 BUILD，版本不同的旧快照直接丢弃，旧格式数据碰不到新代码。
// - 存原始 Blob：不在主线程结构化复制十几 MB 的对象；同一文件同一版本（ETag）几组共用一份，
//   没有组再引用的旧版本随写入一起删掉。
// - 读取限时：IndexedDB 卡住（个别浏览器的已知问题）就当没有，页面照常走网络。
// 只存公开数据，不存账号信息。离线快照模式另有自己的存储，不走这里。

declare const __DESK_BUILD__: string
export const BUILD = typeof __DESK_BUILD__ === 'string' ? __DESK_BUILD__ : 'dev'

const DB = 'paper-audit-desk-data'
const GROUPS = 'groups'
const BLOBS = 'blobs'
const READ_TIMEOUT = 1500

export interface SavedFile { blob: Blob; tag: string }
export interface SavedGroup { savedAt: string; files: Record<string, SavedFile> }
interface GroupRecord { build: string; savedAt: string; refs: Record<string, string> }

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

/** 读一组旧数据：没有、前端版本不同、缺文件、读取超时都返回 null。 */
export async function readGroup(key: string, names: readonly string[]): Promise<SavedGroup | null> {
  const db = await open()
  if (!db) return null
  return withTimeout((async () => {
    try {
      const tx = db.transaction([GROUPS, BLOBS], 'readonly')
      const record = await done(tx.objectStore(GROUPS).get(key)) as GroupRecord | undefined
      if (!record || record.build !== BUILD || names.some(n => !record.refs?.[n])) return null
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

/** 存一组刚完整取到的数据；和已存的完全一样就不写。失败（配额满等）就算了。 */
export async function writeGroup(key: string, files: Record<string, SavedFile>): Promise<void> {
  const db = await open()
  if (!db) return
  try {
    const tx = db.transaction([GROUPS, BLOBS], 'readwrite')
    tx.onerror = tx.onabort = (e) => e.preventDefault()
    const groups = tx.objectStore(GROUPS)
    const blobs = tx.objectStore(BLOBS)
    const refs: Record<string, string> = {}
    // 没有 ETag 的文件用存入时间当版本，不和别组共用。
    const now = new Date().toISOString()
    for (const [n, f] of Object.entries(files)) refs[n] = blobKey(n, f.tag || now)
    const old = await done(groups.get(key)) as GroupRecord | undefined
    if (old?.build === BUILD && Object.keys(refs).every(n => old.refs[n] === refs[n])
      && Object.keys(old.refs).length === Object.keys(refs).length) {
      // 内容没变：只更新存入时间，提示里的时间就是最后一次和服务器核对上的时间。
      groups.put({ ...old, savedAt: now }, key)
      return
    }
    const have = new Set(await done(blobs.getAllKeys()) as string[] ?? [])
    for (const [n, f] of Object.entries(files)) if (!have.has(refs[n])) blobs.put(f.blob, refs[n])
    groups.put({ build: BUILD, savedAt: now, refs } satisfies GroupRecord, key)
    // 清理：别的前端版本留下的组，以及没有组再引用的文件版本。
    const all = await done(groups.getAll()) as GroupRecord[] ?? []
    const keys = await done(groups.getAllKeys()) as string[] ?? []
    const used = new Set(Object.values(refs))
    all.forEach((g, i) => {
      if (keys[i] === key) return
      if (g.build !== BUILD) groups.delete(keys[i])
      else Object.values(g.refs).forEach(r => used.add(r))
    })
    for (const k of have) if (!used.has(k)) blobs.delete(k)
  } catch {
    // 事务开不了：放弃这一次。
  }
}
