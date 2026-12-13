// Only the single-file build embeds the public data and reports. The normal
// Pages build keeps reading the latest files from its deployment directory.
export const snapshot: Record<string, string> | null = import.meta.env.MODE === 'snapshot'
  ? JSON.parse(document.getElementById('desk-snapshot')?.textContent || '{}')
  : null

// The hosted export can refer to immutable local assets instead of embedding
// the proof corpus and every archived report. Live releases still supply text.
const parts = new Map<string, string>()
const requests = new Map<string, Promise<string>>()

export function partId(value?: string): string | undefined {
  return value?.length === 71 && /^sha256:[a-f0-9]{64}$/.test(value) ? value.slice(7) : undefined
}

export function bundledText(value?: string) {
  const id = partId(value)
  return id ? parts.get(id) : value
}

async function fetchPart(id: string) {
  const response = await fetch('./files/' + id + '.txt', { signal: AbortSignal.timeout(90000) })
  if (!response.ok) throw Error('Unable to fetch bundled data')
  const bytes = await response.arrayBuffer()
  const hash = new Uint8Array(await crypto.subtle.digest('SHA-256', bytes))
  if (Array.from(hash, b => b.toString(16).padStart(2, '0')).join('') !== id) throw Error('Invalid bundled data')
  const value = new TextDecoder('utf-8', { fatal: true }).decode(bytes)
  parts.set(id, value)
  return value
}

export async function loadPart(source: string): Promise<string> {
  const id = partId(source)
  if (!id) return source
  const cached = parts.get(id)
  if (cached !== undefined) return cached
  let pending = requests.get(id)
  if (!pending) {
    pending = fetchPart(id).finally(() => requests.delete(id))
    requests.set(id, pending)
  }
  return pending
}

export async function readContent(url: string, options: RequestInit): Promise<Response> {
  if (!snapshot) return fetch(url, options)
  options.signal?.throwIfAborted()
  const path = decodeURIComponent(url.slice(import.meta.env.BASE_URL.length))
  if (!Object.hasOwn(snapshot, path)) return new Response(null, { status: 404 })
  const text = await loadPart(snapshot[path])
  options.signal?.throwIfAborted()
  return new Response(text)
}
