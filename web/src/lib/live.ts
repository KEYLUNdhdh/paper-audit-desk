import { useSyncExternalStore } from 'react'
import { snapshot } from './content'
import { allowedPath, RateLimited, nextRelease, probe, publicationTime, type Files, type Release } from './releases'

// Only published, web-served exports opt in. Offline copies and the regular
// Vite application keep reading their respective local files.
const base: Files = JSON.parse(snapshot?.['desk-release'] ?? '{}')
export const live = !!snapshot?.['desk-release'] && /^https?:$/.test(location.protocol)
const minute = 60_000
const listeners = new Set<() => void>()
const notify = () => listeners.forEach(fn => fn())
function subscribe(fn: () => void) {
  listeners.add(fn)
  return () => { listeners.delete(fn) }
}

let current: Release = { revision: snapshot?.['desk-commit'], hashes: base, files: snapshot ?? {} }
let status: 'idle' | 'checking' | 'stale' = 'idle'
let lastCheck = 0
let lastIndex = 0
let nextIndex = Date.now() + 5 * minute
let blockedUntil = 0
let running: Promise<void> | undefined

export function usePublicationStatus() {
  return useSyncExternalStore(subscribe, () => status)
}

// A refreshed leaderboard should not reset a reader's open report or search.
export function useFileVersion(paths: string[]) {
  return useSyncExternalStore(subscribe, () => paths.map(path => current.hashes[path]).join('|'))
}

function publish(release: Release) {
  if (!snapshot) return
  for (const path in current.hashes) if (!(path in release.hashes)) delete snapshot[path]
  Object.assign(snapshot, release.files)
  current = release
  notify()
}

// Store only changes relative to the built-in release. One IDB transaction
// preserves the preceding copy if a write fails or the tab closes mid-update.
interface Saved extends Release { base: string }

function cache(value?: Saved): Promise<Saved | undefined> {
  return new Promise((resolve, reject) => {
    const open = indexedDB.open('paper-audit-desk-public', 1)
    open.onupgradeneeded = () => open.result.createObjectStore('editions')
    open.onerror = () => reject(open.error)
    open.onblocked = () => reject(new Error('Cache busy'))
    open.onsuccess = () => {
      const db = open.result
      const tx = db.transaction('editions', value ? 'readwrite' : 'readonly')
      const store = tx.objectStore('editions')
      const read = !value ? store.get('latest') : undefined
      if (value) store.put(value, 'latest')
      tx.oncomplete = () => resolve(read?.result)
      tx.onabort = tx.onerror = () => reject(tx.error)
      db.close()
    }
  })
}

async function restore() {
  if (!snapshot) return
  const saved = await cache()
  if (!saved || saved.base !== snapshot['desk-release']) return
  const files: Files = {}
  for (const path in saved.hashes) {
    if (!allowedPath(path)) return
    const value = saved.hashes[path] === base[path] ? snapshot[path] : saved.files[path]
    if (!value) return
    files[path] = value
  }
  if (!lastIndex && publicationTime(files) >= publicationTime(current.files)) {
    publish({ revision: saved.revision, hashes: saved.hashes, files })
  }
}

async function update(force: boolean) {
  const now = Date.now()
  lastCheck = now
  if (now < blockedUntil) return
  status = 'checking'
  notify()
  try {
    // The small public overview is a change hint, never an independent data
    // update. Periodic tree checks also catch report-only or same-minute edits.
    const stamp = force || now >= nextIndex ? undefined : await probe(now)
    if (!stamp || stamp > publicationTime(current.files)) {
      const next = await nextRelease(current, stamp)
      lastIndex = now
      nextIndex = now + 5 * minute
      if (next !== current) {
        publish(next)
        const files: Files = {}
        for (const path in next.hashes) {
          if (base[path] !== next.hashes[path]) files[path] = next.files[path]
        }
        void cache({ base: snapshot!['desk-release'], revision: next.revision, hashes: next.hashes, files }).catch(() => {})
      }
    }
    status = 'idle'
  } catch (error) {
    if (error instanceof RateLimited) blockedUntil = error.until
    // No writes on a partial, inconsistent or unreachable release.
    status = 'stale'
  }
  notify()
}

export function refresh(force = true) {
  if (!live || running) return running
  running = update(force).finally(() => { running = undefined })
  return running
}

export function startUpdates() {
  if (!live) return
  let ready = false
  const resume = () => {
    if (ready && !document.hidden && Date.now() - lastCheck > 15_000) void refresh(false)
  }
  const reconnect = () => { if (!document.hidden) void refresh(true) }
  document.addEventListener('visibilitychange', resume)
  window.addEventListener('pageshow', resume)
  window.addEventListener('online', reconnect)
  setInterval(resume, minute)
  void Promise.race([restore(), new Promise(resolve => setTimeout(resolve, 2000))])
    .catch(() => {}).finally(() => { ready = true; resume() })
}
