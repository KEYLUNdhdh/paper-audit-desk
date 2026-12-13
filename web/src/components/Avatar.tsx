import { useEffect, useRef, useState } from 'react'
import { snapshot } from '../lib/content'
import { avatarKey, avatarUrl, githubLogin } from '../lib/githubAvatar'

// A name can occur in the ranking, a drawer, and the profile at once.
// Share its in-flight request, including a short cooldown when GitHub is unreachable.
const lookups = new Map<string, { request: Promise<string>; until: number }>()

function lookup(login: string): Promise<string> {
  const cached = lookups.get(login)
  if (cached && cached.until > Date.now()) return cached.request
  const request = new Promise<string>(resolve => {
    const url = avatarUrl(login)
    const image = new Image()
    image.referrerPolicy = 'no-referrer'
    function finish(src: string) {
      clearTimeout(timer)
      image.onload = image.onerror = null
      if (!src) image.removeAttribute('src')
      resolve(src)
    }
    const timer = setTimeout(() => finish(''), 8000)
    image.onload = () => finish(url)
    image.onerror = () => finish('')
    image.src = url
  })
  lookups.set(login, { request, until: Date.now() + 60_000 })
  return request
}

interface Props { user: string; size?: number }

export default function Avatar({ user, size = 26 }: Props) {
  const login = githubLogin(user)
  // A profile switch must never show the previous participant, even for a frame.
  return <Picture key={login} login={login} user={user} size={size} />
}

function Picture({ login, user, size }: { login: string; user: string; size: number }) {
  const holder = useRef<HTMLSpanElement>(null)
  const saved = snapshot?.[avatarKey(login)] ?? ''
  const [src, setSrc] = useState(saved)

  useEffect(() => {
    // Standalone files and the block gallery work without contacting any host.
    if (!login || !/^https?:$/.test(location.protocol)) return
    let active = true
    let observer: IntersectionObserver | undefined

    async function start() {
      observer?.disconnect()
      const url = await lookup(login)
      if (!active) return
      if (url) setSrc(url)
      // Hosted exports keep their saved avatar. Only the regular build
      // falls back to the existing image proxy when GitHub is inaccessible.
      else if (!snapshot) setSrc(`https://wsrv.nl/?url=github.com/${login}.png&w=128&h=128&fit=cover`)
    }

    if (holder.current && typeof IntersectionObserver !== 'undefined') {
      observer = new IntersectionObserver(entries => {
        if (entries.some(e => e.isIntersecting)) start()
      }, { rootMargin: '400px 0px' })
      observer.observe(holder.current)
    } else {
      start()
    }
    return () => {
      active = false
      observer?.disconnect()
    }
  }, [login])

  const title = login ? '@' + user.trim().replace(/^@/, '') : undefined
  return (
    <span ref={holder} aria-hidden="true" title={title}
      className="inline-flex shrink-0 items-center justify-center overflow-hidden rounded-full border border-line bg-surface-2 uppercase leading-none text-dim"
      style={{ width: size, height: size, fontSize: Math.max(12, Math.round(size * .39)) }}
    >
      {src ? (
        <img src={src} alt="" title={title} width={size} height={size}
          loading="lazy" decoding="async" referrerPolicy="no-referrer"
          onError={() => setSrc(src === saved ? '' : saved)}
          className="h-full w-full object-cover" />
      ) : (login.charAt(0) || '?')}
    </span>
  )
}
