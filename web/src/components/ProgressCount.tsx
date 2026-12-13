import { useEffect, useRef, useState } from 'react'
import { useInView } from '../lib/useInView'
import { fmtInt } from '../lib/format'

const numbers = new Intl.NumberFormat('en-US')

/** Animate the visible copy only. Screen readers always get the exact total. */
export default function ProgressCount({ target }: { target: number }) {
  const [element, inView] = useInView<HTMLSpanElement>('0px')
  const [reduced, setReduced] = useState(() => matchMedia('(prefers-reduced-motion: reduce)').matches)
  const current = useRef(0)
  const started = useRef(false)

  useEffect(() => {
    const motion = matchMedia('(prefers-reduced-motion: reduce)')
    const update = () => setReduced(motion.matches)
    motion.addEventListener('change', update)
    return () => motion.removeEventListener('change', update)
  }, [])

  useEffect(() => {
    const node = element.current
    if (!node || (!inView && !reduced)) return
    const from = current.current
    if (target === from) return
    const duration = started.current ? 620 : 1450
    const draw = (value: number) => {
      if (current.current === value) return
      current.current = value
      node.textContent = numbers.format(value)
    }
    if (reduced) {
      started.current = true
      draw(target)
      return
    }

    let frame: number
    let start: number | undefined
    const tick = (time: number) => {
      started.current = true
      start ??= time
      const progress = Math.min(1, (time - start) / duration)
      const delta = Math.trunc((target - from) * (1 - (1 - progress) ** 3))
      draw(progress === 1 ? target : from + delta)
      if (progress < 1) frame = requestAnimationFrame(tick)
    }
    frame = requestAnimationFrame(tick)
    return () => cancelAnimationFrame(frame)
  }, [element, inView, reduced, target])

  return <>
    <span className="reading" aria-hidden="true" ref={element}>0</span>
    <span className="sr-only">{fmtInt(target)}</span>
  </>
}
