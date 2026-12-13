import { Search, X } from 'lucide-react'
import { useId, useRef } from 'react'

export default function SearchInput({
  value,
  onChange,
  label,
  placeholder,
  className = '',
}: {
  value: string
  onChange: (v: string) => void
  label: string
  placeholder?: string
  className?: string
}) {
  const id = useId()
  const input = useRef<HTMLInputElement>(null)
  return (
    <div className={'relative search-field ' + className}>
      <label htmlFor={id} className="sr-only">{label}</label>
      <Search size={15} className="pointer-events-none absolute left-3 top-1/2 -translate-y-1/2 text-dim" />
      <input
        ref={input}
        id={id}
        type="search"
        enterKeyHint="search"
        autoCapitalize="none"
        autoCorrect="off"
        spellCheck={false}
        value={value}
        onChange={(e) => onChange(e.target.value)}
        placeholder={placeholder || label}
        className="h-10 w-full border border-line bg-surface pl-9 pr-9 text-sm text-ink placeholder:text-dim focus:border-dim focus:outline-none"
      />
      {value && (
        <button
          type="button"
          onClick={() => { onChange(''); input.current?.focus() }}
          aria-label="清空搜索"
          className="absolute right-2 top-1/2 -translate-y-1/2 p-1 text-dim hover:text-ink"
        >
          <X size={14} />
        </button>
      )}
    </div>
  )
}
