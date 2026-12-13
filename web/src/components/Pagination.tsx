import { ChevronLeft, ChevronRight } from 'lucide-react'

export default function Pagination({
  page,
  pages,
  onChange,
  total,
  unit = '条',
}: {
  page: number
  pages: number
  onChange: (p: number) => void
  total: number
  unit?: string
}) {
  if (total === 0) return null
  if (pages <= 1) {
    return (
      <p className="py-4 text-xs text-dim">
        共 <span className="num text-ink">{total}</span> {unit}
      </p>
    )
  }
  return (
    <div className="page-steps flex flex-wrap items-center justify-between gap-3 py-4" role="navigation" aria-label="分页">
      <p className="text-xs text-dim" aria-live="polite">
        第 <span className="num text-ink">{page}</span> / <span className="num">{pages}</span> 页 · 共{' '}
        <span className="num text-ink">{total}</span> {unit}
      </p>
      <div className="flex gap-2">
        <button
          type="button"
          className="inline-flex items-center gap-1 border border-line px-3 py-2 text-xs disabled:opacity-40"
          onClick={() => onChange(page - 1)}
          disabled={page <= 1}
        >
          <ChevronLeft size={16} aria-hidden="true" /><span>上一页</span>
        </button>
        <button
          type="button"
          className="inline-flex items-center gap-1 border border-line px-3 py-2 text-xs disabled:opacity-40"
          onClick={() => onChange(page + 1)}
          disabled={page >= pages}
        >
          <span>下一页</span><ChevronRight size={16} aria-hidden="true" />
        </button>
      </div>
    </div>
  )
}
