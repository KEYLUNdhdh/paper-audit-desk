import { useCallback, useEffect, useLayoutEffect, useRef, useState } from 'react'
import { X } from 'lucide-react'
import '../styles/motion.css'
import { useDrawerPosition } from '../lib/useVisit'
import { useDragDismiss } from '../lib/useDragDismiss'

/** 出场动画的兜底时长，与 motion.css 的 --drawer-exit 对齐。 */
const CLOSE_TIMEOUT_MS = 220

export default function Drawer({
  open,
  title,
  label,
  onClose,
  onClosed,
  toolbar,
  footer,
  resetOn,
  children,
}: {
  open: boolean
  title: React.ReactNode
  label?: string
  onClose: () => void
  onClosed?: () => void
  toolbar?: React.ReactNode
  footer?: React.ReactNode
  /** 列表翻页或检索时回到首行，打开子抽屉时保持原位。 */
  resetOn?: string
  children: React.ReactNode
}) {
  const dialogRef = useRef<HTMLDialogElement | null>(null)
  const panelRef = useRef<HTMLDivElement | null>(null)
  const scrimRef = useRef<HTMLDivElement | null>(null)
  const scrollerRef = useRef<HTMLDivElement | null>(null)
  const trigger = useRef<HTMLElement | null>(null)
  const closeTimer = useRef<number | null>(null)
  const closeListener = useRef<((event: TransitionEvent) => void) | null>(null)
  const onCloseRef = useRef(onClose)
  // 关闭状态不挂载内容：加入页/贡献榜的抽屉里各有 50 行、13 个头像，首屏不该先渲染一遍。
  const [everOpened, setEverOpened] = useState(open)

  useEffect(() => {
    onCloseRef.current = onClose
  }, [onClose])

  useEffect(() => {
    if (open) setEverOpened(true)
  }, [open])

  const name = label || (typeof title === 'string' ? title : '详情')

  // 移动端键盘弹出时可见区域可能小于布局视口。缩放时交给浏览器处理。
  useLayoutEffect(() => {
    const dialog = dialogRef.current
    const viewport = window.visualViewport
    if (!open || !dialog || !viewport) return
    const measure = () => {
      const height = viewport.scale === 1 ? viewport.height : window.innerHeight
      const covered = Math.max(0, window.innerHeight - height - viewport.offsetTop)
      dialog.style.setProperty('--drawer-height', Math.round(height) + 'px')
      dialog.style.setProperty('--drawer-bottom', Math.round(covered) + 'px')
      dialog.toggleAttribute('data-short', height < 530)
    }
    measure()
    viewport.addEventListener('resize', measure)
    viewport.addEventListener('scroll', measure)
    return () => {
      viewport.removeEventListener('resize', measure)
      viewport.removeEventListener('scroll', measure)
    }
  }, [open])

  /** 清掉出场计时器与 transitionend 监听。 */
  const clearClose = useCallback(() => {
    if (closeTimer.current !== null) {
      window.clearTimeout(closeTimer.current)
      closeTimer.current = null
    }
    const panel = panelRef.current
    const listener = closeListener.current
    if (panel && listener) panel.removeEventListener('transitionend', listener)
    closeListener.current = null
  }, [])

  /** 清掉拖拽留下的内联样式，交还给 data-state 的 CSS。 */
  const resetVisual = useCallback(() => {
    const panel = panelRef.current
    if (panel) {
      panel.style.transition = ''
      panel.style.transform = ''
      panel.style.opacity = ''
      delete panel.dataset.dragging
    }
    const scrim = scrimRef.current
    if (scrim) {
      scrim.style.transition = ''
      scrim.style.opacity = ''
    }
  }, [])

  const closeNow = useCallback(() => {
    clearClose()
    resetVisual()
    const el = dialogRef.current
    if (el) {
      if (el.open) el.close()
      el.setAttribute('data-state', 'closed')
    }
  }, [clearClose, resetVisual])

  /** 拖拽出场已经播完：直接关掉，不再播一遍 CSS 出场。 */
  const handleDismissed = useCallback(() => {
    closeNow()
    onCloseRef.current()
  }, [closeNow])

  /** 手指重新抓住面板：取消正在进行的关闭，从当前进度接上。 */
  const cancelClosing = useCallback(() => {
    const el = dialogRef.current
    if (!el) return
    clearClose()
    if (el.dataset.state === 'closing') el.setAttribute('data-state', 'open')
  }, [clearClose])

  const drag = useDragDismiss({
    panelRef,
    scrimRef,
    onDismissed: handleDismissed,
    onGrab: cancelClosing,
    canStart: () => dialogRef.current?.dataset.state !== 'closing',
  })
  const cancelDrag = drag.cancel

  /** 点关闭、按 Esc、点遮罩：先播 160–180ms 出场，再真正 close()。 */
  const beginClose = useCallback(() => {
    const el = dialogRef.current
    const panel = panelRef.current
    if (!el || !el.open) return
    if (el.dataset.state === 'closing') return
    el.setAttribute('data-state', 'closing')
    if (window.matchMedia('(prefers-reduced-motion: reduce)').matches) {
      closeNow()
      return
    }
    const finish = () => {
      if (el.dataset.state !== 'closing') return
      closeNow()
    }
    if (panel) {
      const listener = (event: TransitionEvent) => {
        if (event.target === panel && event.propertyName === 'transform') finish()
      }
      closeListener.current = listener
      panel.addEventListener('transitionend', listener)
    }
    closeTimer.current = window.setTimeout(finish, CLOSE_TIMEOUT_MS)
  }, [closeNow])

  useEffect(() => {
    const el = dialogRef.current
    if (!el) return
    if (open) {
      clearClose()
      cancelDrag()
      if (!el.open) {
        trigger.current = document.activeElement as HTMLElement | null
        el.setAttribute('data-state', 'entering')
        el.showModal()
        // 先提交初始位置，再切换到打开状态。
        void panelRef.current?.offsetHeight
        const frame = requestAnimationFrame(() => {
          if (el.open && el.dataset.state === 'entering') el.setAttribute('data-state', 'open')
        })
        return () => cancelAnimationFrame(frame)
      }
      if (el.dataset.state === 'entering') {
        const frame = requestAnimationFrame(() => {
          if (el.open && el.dataset.state === 'entering') el.setAttribute('data-state', 'open')
        })
        return () => cancelAnimationFrame(frame)
      }
      // 出场途中被重新打开：取消关闭，从当前进度接上。
      el.setAttribute('data-state', 'open')
      return
    }
    if (el.open) {
      cancelDrag()
      beginClose()
    }
  }, [open, beginClose, cancelDrag, clearClose])

  useDrawerPosition(scrollerRef, open, toolbar ? name : undefined, resetOn)

  useEffect(() => {
    const el = dialogRef.current
    if (!el) return
    const onCancel = (event: Event) => {
      event.preventDefault()
      onCloseRef.current()
    }
    const onClosed = () => {
      const target = trigger.current
      if (target?.isConnected && !el.open) target.focus({ preventScroll: true })
    }
    el.addEventListener('cancel', onCancel)
    el.addEventListener('close', onClosed)
    return () => {
      el.removeEventListener('cancel', onCancel)
      el.removeEventListener('close', onClosed)
    }
  }, [])

  return (
    <dialog
      ref={dialogRef}
      className="dialog-panel drawer"
      data-list={toolbar ? true : undefined}
      onClose={onClosed}
      aria-label={name}
      onClick={(event) => {
        if (event.target === dialogRef.current) onCloseRef.current()
      }}
    >
      <div
        ref={scrimRef}
        className="drawer-scrim"
        aria-hidden="true"
        onClick={() => onCloseRef.current()}
      />
      <div ref={panelRef} className="drawer-panel">
        <div
          className="drawer-bar relative flex touch-none select-none items-start justify-between gap-4 border-b border-line px-5 pb-4 pt-5"
          onPointerDown={drag.onPointerDown}
          onPointerMove={drag.onPointerMove}
          onPointerUp={drag.onPointerUp}
          onPointerCancel={drag.onPointerCancel}
          onLostPointerCapture={drag.onLostPointerCapture}
        >
          <span className="drawer-grip" aria-hidden="true" />
          <div className="min-w-0">
            <h2 className="display mt-0.5 text-xl">{title}</h2>
          </div>
          <button type="button" onClick={() => onCloseRef.current()} className="p-1 text-dim hover:text-ink" aria-label="关闭">
            <X size={18} />
          </button>
        </div>
        {toolbar && <div className="drawer-tools">{(open || everOpened) && toolbar}</div>}
        <div
          ref={scrollerRef}
          data-drawer-scroll
          className="drawer-scroll scroll-thin max-h-[calc(100dvh-180px)] overflow-auto px-5 py-5"
        >
          {open || everOpened ? children : null}
        </div>
        {footer && (open || everOpened) && <div className="drawer-footer">{footer}</div>}
      </div>
    </dialog>
  )
}
