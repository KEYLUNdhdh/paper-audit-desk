import type { Tag as TagType } from '../lib/desk'
import { cx } from '../lib/cx'

const TONE: Record<string, string> = {
  vermilion: 'border-vermilion/70 text-vermilion',
  amber: 'border-amber/70 text-amber',
  mineral: 'border-mineral/60 text-mineral',
  neutral: 'border-line text-dim',
  /** 实心朱红：知名作者或里程碑论文的醒目标签。 */
  spot: 'border-vermilion bg-vermilion font-semibold text-[color:var(--on-vermilion)]',
}

function padSymbol(label: string): 'open' | 'turnstile' | 'qed' | 'refute' | 'plain' {
  if (label.includes('已冻结')) return 'open'
  if (label.includes('可领取') || label.includes('核实中') || label.includes('排队') || label.includes('在做')) return 'turnstile'
  if (label.includes('证明成立') || label === '已证明' || label === '已审完') return 'qed'
  if (label.includes('Lean 确认') || label.includes('Lean 证伪') || label.includes('发现反例')) return 'refute'
  return 'plain'
}

export default function Tag({ tag, className = '' }: { tag: TagType; className?: string }) {
  return (
    <span
      data-pad-sym={padSymbol(tag.label)}
      className={cx('status-tag inline-flex items-center border px-2.5 py-1 rounded-full text-sm leading-tight', TONE[tag.tone], className)}
    >
      {tag.label}
    </span>
  )
}
