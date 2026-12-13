import { useEffect, useLayoutEffect, useState, type RefObject } from 'react'
import { useLocation, useNavigationType } from 'react-router-dom'

// Keep only the last few in-tab history entries. Separate visits to the same
// URL should not inherit a search, an expanded list or a scroll position.
type Visit = {
  top?: number
  state: Map<string, unknown>
}
const visits = new Map<string, Visit>()

function useVisitKey() {
  const { key, pathname, search, hash } = useLocation()
  return key === 'default' ? pathname + search + hash : key
}

function visit(key: string) {
  const existing = visits.get(key)
  if (existing) return existing
  if (visits.size >= 32) visits.delete(visits.keys().next().value!)
  const entry: Visit = { state: new Map() }
  visits.set(key, entry)
  return entry
}

export function useReturning() {
  const key = useVisitKey()
  const action = useNavigationType()
  return action === 'POP' && (visits.get(key)?.top ?? 0) > 0
}

// Restore only lazy panels the reader actually saw. Mounting all panels on
// Back changes the page height when a directory jump skipped one of them.
export function useVisitedPanel(name: string, visible: boolean) {
  const key = useVisitKey()
  useLayoutEffect(() => {
    if (visible) visit(key).state.set(name, true)
  }, [key, name, visible])
  return visible || visits.get(key)?.state.get(name) === true
}

// For local view preferences that are not already in the URL. Form contents,
// account choices and clipboard text are deliberately excluded.
export function useVisitState<T>(name: string, initial: T) {
  const key = useVisitKey()
  const [value, setValue] = useState<T>(() => {
    const saved = visits.get(key)?.state
    return saved?.has(name) ? saved.get(name) as T : initial
  })
  useLayoutEffect(() => { visit(key).state.set(name, value) }, [key, name, value])
  return [value, setValue] as const
}

// Save a drawer only while it remains open. Closing it or changing its query
// deliberately discards the offset. showModal must run before scrollTop is set.
export function useDrawerPosition(ref: RefObject<HTMLDivElement | null>, open: boolean, list?: string, resetOn?: string) {
  const key = useVisitKey()
  useEffect(() => {
    const element = ref.current
    if (!element) return
    if (!list) {
      if (open) element.scrollTop = 0
      return
    }
    const state = visit(key).state
    const field = 'drawer:' + list
    if (!open) {
      state.delete(field)
      return
    }
    const saved = state.get(field) as { resetOn?: string; top: number } | undefined
    element.scrollTop = saved && saved.resetOn === resetOn ? saved.top : 0
    const save = () => state.set(field, { resetOn, top: element.scrollTop })
    save()
    element.addEventListener('scroll', save, { passive: true })
    return () => element.removeEventListener('scroll', save)
  }, [key, list, open, ref, resetOn])
}

export function usePagePosition() {
  const key = useVisitKey()
  const action = useNavigationType()
  const { pathname, state } = useLocation()

  useLayoutEffect(() => {
    const previous = history.scrollRestoration
    history.scrollRestoration = 'manual'
    return () => { history.scrollRestoration = previous }
  }, [])

  // A pathname change replaces the outlet. A filter edit on the current page
  // should leave the active input and viewport alone.
  useLayoutEffect(() => {
    // Capture the requested section in the entering view. Pages still correct
    // the anchor after async data arrives. History restoration below wins on Back.
    const main = document.getElementById('main')
    const target = state?.menuAnchor ? document.getElementById(state.menuAnchor) : null
    if (target && main?.contains(target)) target.scrollIntoView({ block: 'start', behavior: 'instant' })
    else window.scrollTo({ top: 0, behavior: 'instant' })
    main?.focus({ preventScroll: true })
  }, [pathname])

  useLayoutEffect(() => {
    const current = visit(key)
    const savedTop = action === 'POP' ? current.top : undefined
    let top = savedTop ?? window.scrollY
    const remember = () => { top = window.scrollY }
    if (savedTop !== undefined) window.scrollTo({ top: savedTop, behavior: 'instant' })
    window.addEventListener('scroll', remember, { passive: true })
    return () => {
      window.removeEventListener('scroll', remember)
      current.top = top
    }
  }, [action, key])
}
