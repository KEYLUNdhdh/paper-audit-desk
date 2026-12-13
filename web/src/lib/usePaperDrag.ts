import { useRef } from 'react'
import type { PointerEvent } from 'react'

// Let the browser handle vertical scrolling and zoom. Take the pointer only
// after an intentional horizontal drag, so ordinary links keep working.
export function usePaperDrag(onTurn: (direction: -1 | 1) => void, { tilt = true } = {}) {
  const start = useRef<{ id: number; x: number; y: number } | null>(null)
  const dragged = useRef(false)

  function reset(el: HTMLElement) {
    el.style.removeProperty('--turn-x')
    el.style.removeProperty('--turn-y')
    el.style.removeProperty('--drag')
    delete el.dataset.dragging
    start.current = null
  }

  return {
    onPointerDown(event: PointerEvent<HTMLElement>) {
      if (!event.isPrimary || event.button !== 0) return
      start.current = { id: event.pointerId, x: event.clientX, y: event.clientY }
      dragged.current = false
    },
    onPointerMove(event: PointerEvent<HTMLElement>) {
      if (!event.isPrimary) return
      const el = event.currentTarget
      const motion = !window.matchMedia('(prefers-reduced-motion: reduce)').matches
      const from = start.current
      if (from?.id === event.pointerId) {
        const dx = event.clientX - from.x
        if (!dragged.current && Math.abs(dx) > Math.max(7, Math.abs(event.clientY - from.y))) {
          dragged.current = true
          el.dataset.dragging = 'true'
          el.setPointerCapture(event.pointerId)
        }
        if (dragged.current && motion) el.style.setProperty('--drag', Math.max(-46, Math.min(46, dx * .32)) + 'px')
      } else if (tilt && event.pointerType === 'mouse' && motion) {
        const box = el.getBoundingClientRect()
        el.style.setProperty('--turn-x', (0.5 - (event.clientY - box.top) / box.height) * 10 + 'deg')
        el.style.setProperty('--turn-y', ((event.clientX - box.left) / box.width - .5) * 14 + 'deg')
      }
    },
    onPointerUp(event: PointerEvent<HTMLElement>) {
      const from = start.current
      if (from?.id !== event.pointerId) return
      const dx = event.clientX - from.x
      const dy = event.clientY - from.y
      if (Math.abs(dx) > Math.max(34, Math.abs(dy) * 1.25)) onTurn(dx > 0 ? -1 : 1)
      reset(event.currentTarget)
    },
    onDragStart(event: React.DragEvent) { event.preventDefault() },
    onClickCapture(event: React.MouseEvent) {
      if (dragged.current && event.detail) event.preventDefault()
    },
    onPointerCancel(event: PointerEvent<HTMLElement>) { reset(event.currentTarget) },
    onPointerLeave(event: PointerEvent<HTMLElement>) {
      if (!event.currentTarget.hasPointerCapture(event.pointerId)) reset(event.currentTarget)
    },
  }
}
