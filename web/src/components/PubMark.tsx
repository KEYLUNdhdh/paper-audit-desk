import type { MouseEvent } from 'react'
import MathText from './MathText'
import { cx } from '../lib/cx'

export const PREPRINT_HINT = 'OpenAlex、Semantic Scholar、arXiv 都没查到这篇的期刊或会议版本。可能只是预印本，也可能是这几个库没收录或没对上，不代表论文没发表。'

export interface PubInfo {
  preprint?: unknown
  venue?: unknown
  doi?: unknown
  accepted?: unknown
  venue_short?: unknown
  venue_year?: unknown
}

/**
 * 发表处的显示文字。列表里用简称 + 年份（「CVPR 2021」「J. Amer. Math. Soc. 2012」），没有简称用全称；
 * full（论文详情）用全称，再补简称和年份。名称里已经写了任何年份就不再补。
 */
export function venueText(info: PubInfo, full = false): string {
  const venue = typeof info.venue === 'string' ? info.venue.trim() : ''
  const short = typeof info.venue_short === 'string' ? info.venue_short.trim() : ''
  const year = typeof info.venue_year === 'number' || typeof info.venue_year === 'string' ? String(info.venue_year).trim() : ''
  const base = full ? venue + (short && !venue.includes(short) ? '（' + short + '）' : '') : short || venue
  // 名称里已经写了年份（journal_ref 的「(2016)」、会议名的「2021 …」）就不再补，免得出现两个年份
  if (!year || /\b(19|20)\d\d\b/.test(base)) return base
  return base + (full ? '，' : ' ') + year
}

/** DOI 里可能有 # < > ; 等字符（老的 Wiley SICI DOI），逐段编码，保留 / 分隔。 */
export const doiUrl = (doi: string) => 'https://doi.org/' + doi.split('/').map(encodeURIComponent).join('/')

const BOX = 'ml-2 inline-block border px-1.5 align-middle font-sans text-[11px] font-normal leading-4'

/**
 * 发表情况小标记，只读后端 tools/venue.py 算好的字段：
 * preprint === true →「未查到发表版本」；
 * preprint === false 且有 venue →「已发表 · 发表处」（accepted 时「已录用 · …」），有 DOI 就链到正式版本；
 * preprint === false 只有 DOI →「查到 DOI」，不说已发表。没查过（字段缺失）不标。
 * full：论文详情里不截断发表处。不用 status-tag，免得和状态标签混在一起。
 */
export default function PubMark({ info, full = false, className = '' }: { info?: PubInfo | null; full?: boolean; className?: string }) {
  if (!info) return null
  const fit = full ? 'whitespace-normal' : 'max-w-[22rem] truncate whitespace-nowrap'
  if (info.preprint === true) {
    return <span title={PREPRINT_HINT} className={cx('preprint-mark whitespace-nowrap border-dashed border-line text-dim', BOX, className)}>未查到发表版本</span>
  }
  if (info.preprint !== false) return null
  const venue = typeof info.venue === 'string' ? info.venue.trim() : ''
  const doi = typeof info.doi === 'string' ? info.doi.trim() : ''
  if (!venue && !doi) return null
  const word = info.accepted === true ? '已录用' : '已发表'
  const hint = venue
    ? (info.accepted === true ? '作者在 arXiv 上注明已录用：' : '发表于 ') + venueText(info, true) + (doi ? '（DOI ' + doi + '，点击打开）' : '')
    : '查到一个非预印本库的 DOI（' + doi + '），可能是正式发表版本，点击打开核对'
  const cls = cx('published-mark border-mineral/50 text-mineral', BOX, fit, className)
  const body = venue ? <>{word} · <MathText text={venueText(info, full)} inline /></> : <>查到 DOI</>
  if (!doi) return <span title={hint} className={cls}>{body}</span>
  // 放在 <summary> 里时，点链接不要顺带展开/收起
  const stop = (event: MouseEvent) => event.stopPropagation()
  return (
    <a href={doiUrl(doi)} target="_blank" rel="noreferrer" onClick={stop} title={hint} className={cx(cls, 'hover:underline')}>
      {body} ↗
    </a>
  )
}
