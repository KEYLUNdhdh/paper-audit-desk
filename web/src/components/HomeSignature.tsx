import { useEffect, useRef, useState, type ReactNode } from 'react'
import { Link } from 'react-router-dom'
import peek from '../assets/naiwa/peek.webp'
import NaiwaVisit from './NaiwaVisit'
import '../styles/signature.css'

// Only a deliberate pause on the home footer can reveal this, once per visit.
export default function HomeSignature({ children }: { children: ReactNode }) {
  const [stage, setStage] = useState<'idle' | 'peek' | 'visit' | 'done'>('idle')
  const [loaded, setLoaded] = useState(false)
  const [focused, setFocused] = useState(false)
  const signature = useRef<HTMLAnchorElement>(null)
  const wait = useRef<number | undefined>(undefined)
  const touch = useRef<{ x: number; y: number } | null>(null)
  const held = useRef(false)

  function cancel() {
    window.clearTimeout(wait.current)
    touch.current = null
  }

  useEffect(() => {
    document.addEventListener('visibilitychange', cancel)
    return () => {
      document.removeEventListener('visibilitychange', cancel)
      cancel()
    }
  }, [])

  useEffect(() => {
    if (stage !== 'peek' || focused || !loaded) return
    const end = window.setTimeout(() => setStage('done'), 5000)
    return () => window.clearTimeout(end)
  }, [stage, focused, loaded])

  function pause(point?: { x: number; y: number }) {
    cancel()
    if (stage !== 'idle') return
    touch.current = point ?? null
    wait.current = window.setTimeout(() => {
      if (document.hidden) return
      held.current = !!point
      setStage('peek')
    }, point ? 720 : 1800)
  }

  return (
    <>
      <Link ref={signature} to="/" className="desk-wordmark home-signature"
        onPointerEnter={e => { if (e.pointerType === 'mouse' && !e.buttons) pause() }}
        onPointerDown={e => {
          cancel()
          held.current = false
          if (e.isPrimary && e.pointerType === 'touch') pause({ x: e.clientX, y: e.clientY })
        }}
        onPointerMove={e => {
          const p = touch.current
          if (p && Math.hypot(e.clientX - p.x, e.clientY - p.y) > 9) cancel()
        }}
        onPointerLeave={cancel} onPointerUp={cancel} onPointerCancel={cancel}
        onFocus={e => { if (e.currentTarget.matches(':focus-visible') && !touch.current) pause() }}
        onBlur={cancel}
        onContextMenu={e => { if (touch.current) e.preventDefault() }}
        onClick={e => {
          cancel()
          if (held.current && e.detail > 0) e.preventDefault()
          held.current = false
        }}>
        {children}
      </Link>
      {stage === 'peek' && (
        <button type="button" className="footer-peek" hidden={!loaded} aria-haspopup="dialog"
          aria-label="叫一下奶蛙" onFocus={() => setFocused(true)} onBlur={() => setFocused(false)}
          onClick={() => setStage('visit')}>
          <img src={peek} width="512" height="512" alt="" draggable="false"
            onLoad={() => setLoaded(true)} onError={() => setStage('done')} />
        </button>
      )}
      {stage === 'visit' && (
        <NaiwaVisit onDismiss={() => {
          setStage('done')
          signature.current?.focus({ preventScroll: true })
        }} />
      )}
    </>
  )
}
