import { useLayoutEffect, useRef } from 'react'

// Capture only on an explicit view change. Search keystrokes, async data
// refreshes and the first render leave the reading position untouched.
export function useRowMotion(selector: string, view: string) {
  const list = useRef<HTMLDivElement>(null)
  const before = useRef<Map<Element, number> | null>(null)
  const animations = useRef<Animation[]>([])

  function remember() {
    const node = list.current
    if (!node || matchMedia('(prefers-reduced-motion: reduce)').matches) return
    const top = node.getBoundingClientRect().top
    const rows = new Map<Element, number>()
    for (const row of node.querySelectorAll(selector)) {
      rows.set(row, row.getBoundingClientRect().top - top)
    }
    before.current = rows
    animations.current.forEach(animation => animation.cancel())
  }

  useLayoutEffect(() => {
    const node = list.current
    const old = before.current
    before.current = null
    if (!node || !old || matchMedia('(prefers-reduced-motion: reduce)').matches) return
    const top = node.getBoundingClientRect().top
    const moves = Array.from(node.querySelectorAll(selector), row => {
      const box = row.getBoundingClientRect()
      return { row, box, offset: (old.get(row) ?? NaN) - (box.top - top) }
    })
    const active: Animation[] = []
    for (const { row, box, offset } of moves) {
      if (box.bottom < 0 || box.top > innerHeight || Math.abs(offset) < 1) continue
      // A long jump through several other rows makes the text hard to track.
      const nearby = Math.abs(offset) <= Math.min(180, box.height * 1.5)
      const y = nearby ? offset : offset < 0 ? -7 : 7
      active.push(row.animate([
        { transform: 'translateY(' + y + 'px)', opacity: nearby ? .83 : .42 },
        { transform: 'translateY(0px)', opacity: 1 },
      ], { duration: nearby ? 280 : 190, easing: 'cubic-bezier(.2,.78,.18,1)' }))
    }
    animations.current = active
    return () => active.forEach(animation => animation.cancel())
  }, [selector, view])

  return [list, remember] as const
}
