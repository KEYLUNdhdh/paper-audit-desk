import { expect, it } from 'vitest'
import { loadInGroups } from '../src/lib/useData'
import type { DataName } from '../src/lib/types'

function deferred() {
  let resolve!: (v: unknown) => void
  const promise = new Promise<unknown>(r => { resolve = r })
  return { promise, resolve }
}
const tick = () => new Promise(r => setTimeout(r, 0))

it('delivers the early group together, before a late file arrives', async () => {
  const files = { tasks: deferred(), claims: deferred(), lean: deferred() } as Record<string, ReturnType<typeof deferred>>
  const parts: Record<string, unknown>[] = []
  const done = loadInGroups(['lean', 'tasks', 'claims'] as DataName[], ['lean'] as DataName[], n => files[n].promise, p => parts.push(p))

  files.tasks.resolve('T')
  await tick()
  expect(parts).toEqual([])   // 主组不半份先交：claims 还没到

  files.claims.resolve('C')
  await tick()
  expect(parts).toEqual([{ tasks: 'T', claims: 'C' }])   // 不等 lean

  files.lean.resolve('L')
  expect(await done).toEqual({ tasks: 'T', claims: 'C', lean: 'L' })
  expect(parts).toEqual([{ tasks: 'T', claims: 'C' }, { lean: 'L' }])
})

it('without late files delivers everything once, after all arrive', async () => {
  const parts: Record<string, unknown>[] = []
  const done = await loadInGroups(['overview', 'findings'] as DataName[], [], async n => n.toUpperCase(), p => parts.push(p))
  expect(parts).toEqual([{ overview: 'OVERVIEW', findings: 'FINDINGS' }])
  expect(done).toEqual({ overview: 'OVERVIEW', findings: 'FINDINGS' })
})
