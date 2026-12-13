export default function BrandMark({ className = '' }: { className?: string }) {
  return (
    <svg viewBox="0 0 32 32" className={className} fill="none" aria-hidden="true">
      <path d="m2 21 14 7 14-7M2 15l14 7 14-7" stroke="currentColor" strokeWidth="2.5" strokeLinejoin="round" />
      <path d="M1 9 16 1.5 31 9l-15 7.5z" fill="currentColor" />
      <path d="m11.5 8.5 3 2 6-4" stroke="var(--bg)" strokeWidth="2" />
    </svg>
  )
}
