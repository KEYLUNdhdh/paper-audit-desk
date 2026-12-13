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

export default function Tag({ tag, className = '' }: { tag: TagType; className?: string }) {
  return (
    <span className={cx('status-tag inline-flex items-center border px-2.5 py-1 rounded-full text-sm leading-tight', TONE[tag.tone], className)}>
      {tag.label}
    </span>
  )
}
