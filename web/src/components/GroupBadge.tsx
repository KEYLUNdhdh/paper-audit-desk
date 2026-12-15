import { useEffect, useRef, useState } from 'react'
import { Check, Copy } from 'lucide-react'
import { copyText } from './CopyButton'

const QQ_GROUP = '832636034'
const LABEL = '复制 QQ 群号 ' + QQ_GROUP

export default function GroupBadge({ className }: { className?: string }) {
  const [state, setState] = useState<'idle' | 'ok' | 'fail'>('idle')
  const timer = useRef<number | null>(null)

  useEffect(
    () => () => {
      if (timer.current !== null) window.clearTimeout(timer.current)
    },
    [],
  )

  const copy = async () => {
    const ok = await copyText(QQ_GROUP)
    setState(ok ? 'ok' : 'fail')
    if (timer.current !== null) window.clearTimeout(timer.current)
    timer.current = window.setTimeout(() => setState('idle'), 1600)
  }

  return (
    <button type="button" className={className} onClick={copy} aria-label={LABEL} title={LABEL}>
      <span>QQ 群 {QQ_GROUP}</span>
      {state === 'ok' ? <Check /> : state === 'fail' ? '复制失败' : <Copy />}
      <span className="sr-only" role="status" aria-live="polite">
        {state === 'ok' ? '已复制 QQ 群号' : state === 'fail' ? '复制失败，请手动选择群号' : ''}
      </span>
    </button>
  )
}
