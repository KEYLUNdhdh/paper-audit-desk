import type { Paper, Proposal, Task } from './types'
import { NEW_ISSUE, SITE } from './site'

/** arXiv 编号的各种写法 → 不带版本号的编号；看不出就返回 null。和 tools/desk.py 的 arxiv_id 一致。 */
export function arxivId(ref: string): string | null {
  let x = ref.trim().replace(/^(?:https?:\/\/)?(?:www\.)?arxiv\.org\/(?:abs|pdf)\//i, '')
  x = x.split(/[?#]/, 1)[0]
  x = x.replace(/^arxiv:\s*/i, '').replace(/\.pdf$/i, '').replace(/^\/+|\/+$/g, '')
  // 和 tools/ci.py norm_id 同一口径：小写、去版本号、去旧编号里的子类（math.NT/0207208 → math/0207208）。
  x = x.toLowerCase().replace(/v\d+$/, '').replace(/^([a-z-]+)\.[a-z]{2}\//, '$1/')
  return /^\d{4}\.\d{4,5}$/.test(x) || /^[a-z-]+\/\d{7}$/.test(x) ? x : null
}

export type Check =
  | { kind: 'empty' }
  | { kind: 'bad' }
  | { kind: 'task' }
  | { kind: 'audited' }
  | { kind: 'pending' }
  | { kind: 'rejected'; why: string }
  | { kind: 'ok'; id: string }

/** 提交前在浏览器里能查的：编号、已在待领池、已审、正在等 AI 判断、以前被判不收（可以补充说明后重推）。 */
export function checkPaper(ref: string, tasks: Task[], papers: Paper[], proposals: Proposal[]): Check {
  if (!ref.trim()) return { kind: 'empty' }
  const id = arxivId(ref)
  if (!id) return { kind: 'bad' }
  if (tasks.some((t) => t.id === id)) return { kind: 'task' }
  if (papers.some((p) => p.id === id)) return { kind: 'audited' }
  const mine = proposals.filter((p) => p.id === id)
  const last = mine[mine.length - 1]
  if (last?.status === 'pending') return { kind: 'pending' }
  if (last?.status === 'rejected') return { kind: 'rejected', why: last.why || '' }
  return { kind: 'ok', id }
}

export const recommendIssueUrl = (id: string, note: string): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent('add ' + id) + '&body=' + encodeURIComponent(note.trim())

/** 给 AI 的推荐 prompt：它自己找论文、判断、用 desk.py add 提交并等结论。 */
export const RECOMMEND_PROMPT = [
  '下载 ' + SITE + '/tools/desk.py（第一次先运行 python3 desk.py login），阅读 ' + SITE + '/prompt/add-zh.md 并照做。',
  '帮我给论文审计台推荐还没人审过、能用 Lean 审计的数学或理论计算机论文：',
  '每篇用 python3 desk.py add <arXiv 编号> "一句话：哪条结论值得查" --wait --json 提交，按返回的 status 和 why 决定下一篇。',
  '每人每天最多 100 篇。',
].join('\n')

export const STATUS_LABEL: Record<string, { label: string; tone: 'mineral' | 'amber' | 'neutral' | 'vermilion' }> = {
  pending: { label: '等 AI 判断', tone: 'amber' },
  accepted: { label: '已进待领池', tone: 'mineral' },
  rejected: { label: '暂不收', tone: 'neutral' },
  error: { label: '没判出来', tone: 'vermilion' },
}
