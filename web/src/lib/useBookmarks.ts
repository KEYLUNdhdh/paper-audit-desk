import { useSyncExternalStore } from 'react'

const key = 'paper-audit-desk.bookmarks'
function read() {
  try {
    const ids: unknown = JSON.parse(localStorage.getItem(key) || '[]')
    return new Set<string>(Array.isArray(ids) ? ids.filter(id => typeof id === 'string') : [])
  } catch {
    return new Set<string>()
  }
}

let saved = read()
let temporary = false
const listeners = new Set<() => void>()
function notify() { listeners.forEach(fn => fn()) }
function sync(event: StorageEvent) {
  if (event.key !== key && event.key !== null) return
  saved = read()
  temporary = false
  notify()
}
function subscribe(listener: () => void) {
  if (!listeners.size) window.addEventListener('storage', sync)
  listeners.add(listener)
  return () => {
    listeners.delete(listener)
    if (!listeners.size) window.removeEventListener('storage', sync)
  }
}

function toggle(id: string) {
  const next = new Set(saved)
  if (next.has(id)) next.delete(id)
  else next.add(id)
  saved = next
  try {
    localStorage.setItem(key, JSON.stringify([...next]))
    temporary = false
  } catch {
    temporary = true
  }
  notify()
}

export function useBookmarks() {
  const ids = useSyncExternalStore(subscribe, () => saved)
  return { ids, toggle, temporary }
}
