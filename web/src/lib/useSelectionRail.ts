import { useCallback, useLayoutEffect, useRef } from 'react'

// Measure the real target, including its label and count. Never clone controls or
// change tab order. Without a selection the original control styles still work.
function place(group: HTMLElement) {
  const item = group.querySelector<HTMLElement>(
    ':scope > [aria-current="page"], :scope > [aria-pressed="true"], :scope > [data-rail-current]',
  ) ?? group.querySelector('input:checked')?.closest('label')
  if (!item?.offsetWidth) {
    delete group.dataset.rail
    return
  }
  group.dataset.rail = ''
  group.style.setProperty('--rail-x', item.offsetLeft + 'px')
  group.style.setProperty('--rail-w', item.offsetWidth + 'px')
}

export function useSelectionRail(value: string | number | boolean) {
  const host = useRef<HTMLElement | null>(null)
  const attach = useCallback((node: HTMLElement | null) => {
    host.current = node
    if (!node) return
    place(node)
    const observer = new ResizeObserver(() => place(node))
    observer.observe(node)
    for (const child of node.children) observer.observe(child)
    return () => {
      observer.disconnect()
      host.current = null
    }
  }, [])
  useLayoutEffect(() => {
    if (host.current) place(host.current)
  }, [value])
  return attach
}
