import { useEffect, useRef, useState, type ReactNode } from 'react'
import { Link } from 'react-router-dom'
import side from '../assets/naiwa/side.png'
import front from '../assets/naiwa/front.png'
import '../styles/signature.css'

const originals = { side, front }

// Only a deliberate pause on the home footer can reveal this, once per visit.
export default function HomeSignature({ children, near }: { children: ReactNode; near: boolean }) {
  const [stage, setStage] = useState<'idle' | 'side' | 'front' | 'done'>('idle')
  const [loaded, setLoaded] = useState('')
  const [focused, setFocused] = useState(false)
  const visible = stage === 'side' || stage === 'front'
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

  // Keep the two original PNGs off the initial network path.
  useEffect(() => {
    if (!near) return
    for (const src of Object.values(originals)) {
      const image = new Image()
      image.fetchPriority = 'low'
      image.src = src
    }
  }, [near])

  useEffect(() => {
    if (!visible || focused || stage !== loaded) return
    const end = window.setTimeout(() => setStage('done'), stage === 'front' ? 2200 : 3700)
    return () => window.clearTimeout(end)
  }, [stage, visible, focused, loaded])

  function pause(point?: { x: number; y: number }) {
    cancel()
    if (stage !== 'idle') return
    touch.current = point ?? null
    wait.current = window.setTimeout(() => {
      if (document.hidden) return
      held.current = !!point
      setStage('side')
    }, point ? 720 : 1800)
  }

  return (
    <>
      <Link to="/" className="desk-wordmark home-signature"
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
      {visible && (
        <button type="button" className="footer-peek" hidden={!loaded}
          aria-label={stage === 'side' ? '叫一下奶蛙' : '收起奶蛙'}
          onFocus={e => setFocused(e.currentTarget.matches(':focus-visible'))}
          onBlur={() => setFocused(false)}
          onClick={() => setStage(stage === 'side' ? 'front' : 'done')}>
          <img src={originals[stage]} width="1024" height="1024" alt="" draggable="false"
            onLoad={() => setLoaded(stage)} onError={() => setStage('done')} />
        </button>
      )}
    </>
  )
}
