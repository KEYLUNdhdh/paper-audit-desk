import { useState } from 'react'

/** 1:1 东方朱印矢量标识（PAD × ⊢ × ■）。 */
export default function BrandMark({ className = '' }: { className?: string }) {
  return (
    <svg viewBox="0 0 180 180" className={className} fill="none" aria-hidden="true">
      <rect width="180" height="180" rx="11" fill="var(--seal-bg, #BF3A26)" />
      <rect x="13.9" y="14.1" width="152.2" height="151.8" rx="3" stroke="var(--seal-ink, #FAF3EB)" strokeWidth="7.5" />
      <rect x="28.7" y="27" width="8.5" height="126.4" fill="var(--seal-ink, #FAF3EB)" />
      <rect x="28.7" y="86" width="72.2" height="8.5" fill="var(--seal-ink, #FAF3EB)" />
      <path d="M32.9 31.25 H56.2 A20.1 20.1 0 0 1 56.2 71.45 H46.2" stroke="var(--seal-ink, #FAF3EB)" strokeWidth="8.5" strokeLinecap="butt" />
      <rect className="s-qed" x="109.8" y="77" width="26.1" height="26.1" fill="var(--seal-ink, #FAF3EB)" />
      <path fillRule="evenodd" d="M62.4 104.5 H87 L103.9 153.4 H94.5 L89.2 138.9 H59.8 L54.5 153.4 H45.3 Z M62.6 130.9 H86.6 L80.5 113 H68.7 Z" fill="var(--seal-ink, #FAF3EB)" />
      <path d="M94.2 75.8 V31.25 H124.2 A25 25 0 0 1 149.2 56.25 V124.25 A25 25 0 0 1 124.2 149.25 H116.5" stroke="var(--seal-ink, #FAF3EB)" strokeWidth="8.5" strokeLinecap="butt" strokeLinejoin="miter" />
      <path d="M100.3 112.8 H108.9 L122.9 153.4 H113.8 Z" fill="var(--seal-ink, #FAF3EB)" />
    </svg>
  )
}

/** 首页封面交互式朱印：篆刻推演 + Q.E.D. ■ 跳动波纹 + 朱砂细环，点击可重播。 */
export function HeroSeal() {
  const [playCount, setPlayCount] = useState(0)

  const replay = () => setPlayCount((n) => n + 1)

  return (
    <div
      className="pad-seal-stage is-playing"
      data-replayed={playCount > 0 ? '1' : undefined}
      role="button"
      tabIndex={0}
      title="点击重播开场落印动效"
      aria-label="Paper Audit Desk 证明之印，点击重播动效"
      onClick={replay}
      onKeyDown={(event) => {
        if (event.key === 'Enter' || event.key === ' ') {
          event.preventDefault()
          replay()
        }
      }}
    >
      <span key={'halo-' + playCount} className="seal-halo-ring" aria-hidden="true" />
      <svg key={'seal-' + playCount} className="cover-seal" viewBox="0 0 180 180" fill="none" aria-hidden="true">
        <rect width="180" height="180" rx="11" fill="var(--seal-bg, #BF3A26)" />
        <rect className="s-frame" pathLength={1} x="13.9" y="14.1" width="152.2" height="151.8" rx="3" stroke="var(--seal-ink, #FAF3EB)" strokeWidth="7.5" />
        <rect className="s-stem" x="28.7" y="27" width="8.5" height="126.4" fill="var(--seal-ink, #FAF3EB)" />
        <rect className="s-bar" x="28.7" y="86" width="72.2" height="8.5" fill="var(--seal-ink, #FAF3EB)" />
        <path className="s-p" pathLength={1} d="M32.9 31.25 H56.2 A20.1 20.1 0 0 1 56.2 71.45 H46.2" stroke="var(--seal-ink, #FAF3EB)" strokeWidth="8.5" strokeLinecap="butt" />
        <rect className="s-qed" x="109.8" y="77" width="26.1" height="26.1" fill="var(--seal-ink, #FAF3EB)" />
        <rect className="s-qed-ripple" x="109.8" y="77" width="26.1" height="26.1" rx="2" stroke="var(--seal-ink, #FAF3EB)" strokeWidth="5" fill="none" />
        <rect className="s-qed-ripple-2" x="109.8" y="77" width="26.1" height="26.1" rx="2" stroke="var(--seal-ink, #FAF3EB)" strokeWidth="3.5" fill="none" />
        <path className="s-a" fillRule="evenodd" d="M62.4 104.5 H87 L103.9 153.4 H94.5 L89.2 138.9 H59.8 L54.5 153.4 H45.3 Z M62.6 130.9 H86.6 L80.5 113 H68.7 Z" fill="var(--seal-ink, #FAF3EB)" />
        <path className="s-d-arc" pathLength={1} d="M94.2 75.8 V31.25 H124.2 A25 25 0 0 1 149.2 56.25 V124.25 A25 25 0 0 1 124.2 149.25 H116.5" stroke="var(--seal-ink, #FAF3EB)" strokeWidth="8.5" strokeLinecap="butt" strokeLinejoin="miter" />
        <path className="s-d-leg" d="M100.3 112.8 H108.9 L122.9 153.4 H113.8 Z" fill="var(--seal-ink, #FAF3EB)" />
      </svg>
    </div>
  )
}
