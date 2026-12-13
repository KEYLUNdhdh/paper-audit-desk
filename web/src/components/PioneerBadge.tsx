import { snapshot } from '../lib/content'
import { useState } from 'react'
import type { Num } from '../lib/types'
import { num } from '../lib/format'

/** 徽章在 public 之外，由发布分支的 badges/ 目录提供。 */
const BADGE_SRC = snapshot?.['badges/pioneer.svg'] ?? import.meta.env.BASE_URL + 'badges/pioneer.svg'

/** No.001 —— 编号三位补零，与 data/badges.json 的 no 对齐。 */
export const pioneerNo = (no?: Num): string => 'No.' + String(Math.max(0, Math.trunc(num(no)))).padStart(3, '0')

/**
 * 审计先驱者徽章。
 * variant="large"：先驱者区块的大徽章，固定 150×169（SVG 原始比例 320×360），失败时退化为同尺寸文字块。
 * variant="small"：贡献榜 @user 后的 15px 小徽章，title / aria-label 带编号。
 */
export default function PioneerBadge({
  no,
  variant = 'small',
}: {
  no?: Num
  variant?: 'small' | 'large'
}) {
  const [failed, setFailed] = useState(false)
  const label = '审计先驱者 ' + pioneerNo(no)

  if (variant === 'large') {
    if (failed) {
      return (
        <span
          role="img"
          aria-label="审计先驱者勋章"
          className="flex h-[169px] w-[150px] shrink-0 flex-col items-center justify-center border border-line bg-surface-2 px-3 text-center text-xs leading-6 text-dim"
        >
          审计先驱者勋章
        </span>
      )
    }
    return (
      <img
        src={BADGE_SRC}
        alt="审计先驱者勋章"
        width={150}
        height={169}
        loading="lazy"
        decoding="async"
        onError={() => setFailed(true)}
        className="h-[169px] w-[150px] shrink-0 object-contain"
      />
    )
  }

  if (failed) {
    return (
      <span
        role="img"
        aria-label={label}
        title={label}
        className="inline-flex h-[15px] w-[15px] shrink-0 items-center justify-center rounded-full border border-line text-[11px] leading-none text-dim"
      >
        先
      </span>
    )
  }
  return (
    <img
      src={BADGE_SRC}
      alt={label}
      title={label}
      aria-label={label}
      width={15}
      height={15}
      loading="lazy"
      decoding="async"
      onError={() => setFailed(true)}
      className="h-[15px] w-[15px] shrink-0 object-contain"
    />
  )
}
