import { useRef, useState } from 'react'
import { Check, Contrast, X } from 'lucide-react'
import { themes, type Theme } from '../lib/useTheme'

export default function ThemePanel({ theme, select }: { theme: Theme; select: (value: Theme) => void }) {
  const dialog = useRef<HTMLDialogElement>(null)
  const [open, setOpen] = useState(false)

  return (
    <>
      <button
        type="button" className="tool-chip panel-trigger" aria-controls="theme-panel" aria-haspopup="dialog"
        aria-expanded={open} aria-label="主题面板" title="主题面板"
        onClick={() => {
          dialog.current?.showModal()
          setOpen(true)
        }}
      >
        <Contrast size={15} />
        <span>主题面板</span>
      </button>
      <dialog
        ref={dialog} id="theme-panel" className="theme-panel" aria-labelledby="theme-heading"
        onClose={() => setOpen(false)}
        onClick={(event) => {
          if (event.target === event.currentTarget) dialog.current?.close()
        }}
      >
        <div className="theme-content">
          <div className="theme-bar">
            <span>Paper Audit Desk</span>
            <button type="button" className="tool-btn" aria-label="关闭主题面板" onClick={() => dialog.current?.close()}>
              <X size={18} />
            </button>
          </div>
          <fieldset className="theme-list">
            <legend id="theme-heading">选择主题</legend>
            {themes.map(([id, label, english]) => (
              <label key={id}>
                <input
                  type="radio" name="edition" className="sr-only" value={id}
                  checked={theme === id} onChange={() => select(id)}
                />
                <span data-swatch={id} aria-hidden="true">
                  <i /><i /><i />
                </span>
                <span>{label}<small>{english}</small></span>
                {id === theme && <Check className="ml-auto" aria-hidden size={18} />}
              </label>
            ))}
          </fieldset>
        </div>
      </dialog>
    </>
  )
}
