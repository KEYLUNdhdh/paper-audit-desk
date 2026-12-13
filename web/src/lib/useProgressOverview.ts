import { useCallback, useEffect, useRef, useState } from 'react'
import { snapshot } from './content'
import { dataUrl } from './data'
import { live } from './live'
import { fetchOverview } from './releases'
import type { Overview } from './types'

// The small summary can refresh while the verified, multi-file edition is
// downloading. Never write an unversioned file into that edition or its cache.
const enabled = live || !snapshot
const interval = 15_000

export function useProgressOverview(initial?: Overview | null) {
  const [latest, setLatest] = useState<Overview>()
  const [status, setStatus] = useState<'idle' | 'checking' | 'stale'>('idle')
  const pending = useRef(false)
  const check = useCallback(async () => {
    if (!enabled || pending.current || document.hidden) return
    pending.current = true
    setStatus('checking')
    try {
      const source = live || location.hostname === 'lizaixi01.github.io' ? undefined : dataUrl('overview')
      const next = await fetchOverview(Date.now(), source)
      setLatest(old => old?.updated && old.updated > next.updated ? old : next)
      setStatus('idle')
    } catch {
      setStatus('stale')
    } finally {
      pending.current = false
    }
  }, [])

  useEffect(() => {
    if (!enabled) return
    if (live || location.hostname === 'lizaixi01.github.io') void check()
    const timer = window.setInterval(check, interval)
    document.addEventListener('visibilitychange', check)
    window.addEventListener('online', check)
    return () => {
      window.clearInterval(timer)
      document.removeEventListener('visibilitychange', check)
      window.removeEventListener('online', check)
    }
  }, [check])

  const overview = latest?.updated && latest.updated >= (initial?.updated ?? '') ? latest : initial
  return { overview, sync: enabled ? { status, check } : undefined }
}
