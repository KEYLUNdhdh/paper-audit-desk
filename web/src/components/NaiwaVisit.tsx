import { useEffect, useLayoutEffect, useRef, useState } from 'react'
import { X } from 'lucide-react'
import sideEye from '../assets/naiwa/side-eye.webp'
import reading from '../assets/naiwa/reading.png'
import notes from '../assets/naiwa/notes.png'

const poses = [
  { src: sideEye, label: '奶蛙侧眼看你' },
  { src: reading, label: '奶蛙在看书' },
  { src: notes, label: '奶蛙在记笔记' },
]

export default function NaiwaVisit({ onDismiss }: { onDismiss: () => void }) {
  const dialog = useRef<HTMLDialogElement>(null)
  const [taps, setTaps] = useState(0)
  const [loaded, setLoaded] = useState<boolean[]>([])
  const leaving = taps === poses.length
  // Keep the last available picture visible on a slow connection.
  const pose = poses.reduce((last, _, i) => loaded[i] && i <= taps ? i : last, 0)

  useLayoutEffect(() => {
    const node = dialog.current!
    node.showModal()
    return () => node.close()
  }, [])

  useEffect(() => {
    if (!leaving) return
    const reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches
    const end = window.setTimeout(() => dialog.current?.close(), reduce ? 0 : 380)
    return () => window.clearTimeout(end)
  }, [leaving])

  return (
    <dialog className="naiwa-visit" ref={dialog} aria-label="奶蛙彩蛋"
      data-ready={loaded[0] || undefined} data-taps={taps}
      onClose={e => { if (!e.currentTarget.open) onDismiss() }}>
      <button type="button" className="naiwa-scene"
        aria-label={leaving ? '奶蛙离开了' : poses[pose].label + '，再点 ' + (poses.length - taps) + ' 下收起'}
        onClick={() => setTaps(n => Math.min(poses.length, n + 1))}>
        <span className="naiwa-camera" aria-hidden="true">
          <span className="naiwa-portrait">
            {poses.map(({ src }, i) => (
              <img key={src} src={src} alt="" draggable="false" data-current={i === pose || undefined}
                onLoad={() => setLoaded(previous => {
                  const ready = [...previous]
                  ready[i] = true
                  return ready
                })}
                onError={() => { if (i === 0) dialog.current?.close() }} />
            ))}
          </span>
          <span className="naiwa-eye" />
        </span>
        <span className="naiwa-steps" aria-hidden="true">
          {poses.map(({ src }, i) => <i key={src} data-pending={i >= taps || undefined} />)}
        </span>
      </button>
      <button type="button" className="naiwa-close" aria-label="收起奶蛙"
        onClick={() => dialog.current?.close()}><X size={21} aria-hidden="true" /></button>
    </dialog>
  )
}
