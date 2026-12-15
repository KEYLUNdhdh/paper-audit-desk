import { cx } from '../lib/cx'

export type SealVariant = 'vermilion' | 'mineral' | 'open'

/**
 * 数学三态印鉴徽标：
 * - vermilion：朱砂双框印 + ⊥（Lean 证伪 / 导出矛盾）
 * - mineral：矿物绿双框印 + ■（Lean 证明成立 / Q.E.D.）
 * - open：端正灰色单虚线留白框 + □（已冻结待证明）
 */
export default function SealBadge({
  label,
  variant = 'vermilion',
  corner = false,
  press = false,
  inline = false,
  className = '',
}: {
  label: string
  variant?: SealVariant
  corner?: boolean
  press?: boolean
  inline?: boolean
  className?: string
}) {
  return (
    <span
      aria-hidden="true"
      className={cx(
        'pad-seal-badge',
        variant === 'mineral' && 'pad-seal-badge--mineral',
        variant === 'open' && 'pad-seal-badge--open',
        corner && 'pad-seal-stamp-corner',
        press && 'pad-seal-stamp-press',
        inline && 'pad-seal-inline',
        className,
      )}
    >
      {variant === 'mineral' ? (
        <span className="pad-seal-badge-dot" />
      ) : variant === 'open' ? (
        <span className="pad-seal-badge-hollow" />
      ) : (
        <span className="pad-seal-badge-sym">⊥</span>
      )}
      <span>{label}</span>
    </span>
  )
}
