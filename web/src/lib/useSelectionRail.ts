import { useCallback, useLayoutEffect, useRef } from 'react'

// Measure the real target, including its label and count. Never clone controls or
// change tab order. Without a selection the original control styles still work.
function place(group: HTMLElement) {
  const item = group.querySelector<HTMLElement>(
    ':scope > [aria-current="page"], :scope > [aria-pressed="true"], :scope > [data-rail-current]',
  ) ?? group.querySelector('input:checked')?.closest('label')
  // The rail makes this group the offset parent on first attachment.
  if (item && !group.hasAttribute('data-rail')) group.dataset.rail = ''
  const width = item?.offsetWidth
  if (!item || !width) {
    delete group.dataset.rail
    return
  }
  // Finish measuring before changing any styles in the group.
  const left = item.offsetLeft
  group.style.setProperty('--rail-x', left + 'px')
  group.style.setProperty('--rail-width', String(width))
}

export function useSelectionRail(value: string | number | boolean) {
  const host = useRef<HTMLElement | null>(null)
  const attach = useCallback((node: HTMLElement | null) => {
    host.current = node
    if (!node) return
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
