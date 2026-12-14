import { cx } from '../lib/cx'

export const PREPRINT_HINT = 'OpenAlex、Semantic Scholar、arXiv 都没查到这篇的期刊或会议版本。可能只是预印本，也可能是这几个库没收录或没对上，不代表论文没发表。'

/** 「未查到发表版本」小标记（可能是纯预印本）。只认后端算好的 preprint === true；没查过（字段缺失）不标。不用 status-tag，免得和状态标签混在一起。 */
export default function PreprintMark({ preprint, className = '' }: { preprint?: unknown; className?: string }) {
  if (preprint !== true) return null
  return (
    <span
      title={PREPRINT_HINT}
      className={cx('preprint-mark ml-2 inline-block whitespace-nowrap border border-dashed border-line px-1.5 align-middle font-sans text-[11px] font-normal leading-4 text-dim', className)}
    >
      未查到发表版本
    </span>
  )
}
