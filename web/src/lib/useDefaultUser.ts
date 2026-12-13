import { useSyncExternalStore } from 'react'

// A local preference, not a GitHub sign-in. Visiting a profile must not change it.
const key = 'desk-me'
let temporary: string | undefined

function read() {
  if (temporary !== undefined) return temporary
  try {
    return localStorage.getItem(key) || ''
  } catch {
    return ''
  }
}

function subscribe(refresh: () => void) {
  const sync = (e: StorageEvent) => {
    if (e.key === key || e.key === null) refresh()
  }
  window.addEventListener('storage', sync)
  window.addEventListener('desk-user-change', refresh)
  return () => {
    window.removeEventListener('storage', sync)
    window.removeEventListener('desk-user-change', refresh)
  }
}

export function remember(user: string) {
  try {
    if (user) localStorage.setItem(key, user)
    else localStorage.removeItem(key)
    temporary = undefined
  } catch {
    temporary = user
  }
  window.dispatchEvent(new Event('desk-user-change'))
}

export const useDefaultUser = () => useSyncExternalStore(subscribe, read)
