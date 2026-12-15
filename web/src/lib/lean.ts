import type { LeanClaim, LeanData, LeanForm, LeanText } from './types'
import { bool, num, paperQuery, str, term } from './format'
import { hasOpenReport, isConfirmedClaim, isLeanDone, LEAN_STATUS, onlyGateReview, type Tag } from './desk'
import { REPO } from './site'

export interface LeanKpis {
  /** 参与者交的形式化份数（排除 all_skipped 和审计台 AI 的第二版）。 */
  forms: number
  /** 已冻结、任何人可证明或证伪的命题数。 */
  frozen: number
  /** Lean 证明成立的命题数。 */
  proved: number
  /** 双人等价、已重算核对，被记为 Lean 确认有问题的命题数。 */
  done: number
}

/**
 * 网页读的 lean_list.json 不带白话说明和跳过理由（拆在 lean_text.json，后台晚到）。
 * 文字到了就合回去，得到和 lean.json 一样形状的数据；没到、或读的本来就是完整 lean.json 时原样返回。
 */
export function withLeanText(lean?: LeanData | null, text?: LeanText | null): LeanData | null | undefined {
  if (!lean || !text) return lean
  const claims: Record<string, LeanClaim> = {}
  for (const [id, c] of Object.entries(lean.claims || {})) {
    const plain = text.claims?.[id]
    claims[id] = plain && !c.plain ? { ...c, plain } : c
  }
  const forms: Record<string, LeanForm> = {}
  for (const [id, f] of Object.entries(lean.forms || {})) {
    const skipped = text.forms?.[id]
    forms[id] = skipped && !f.skipped ? { ...f, skipped } : f
  }
  return { ...lean, forms, claims }
}

export const participantForm = (form: LeanForm) => !bool(form.all_skipped) && term(form.user) !== 'desk-ai'

export const leanKpis = (lean?: LeanData | null): LeanKpis => {
  const forms = Object.values(lean?.forms || {})
  const claims = Object.values(lean?.claims || {})
  return {
    forms: forms.filter(participantForm).length,
    frozen: claims.filter((c) => str(c.status) === 'frozen').length,
    proved: claims.filter((c) => str(c.status) === 'proved').length,
    done: claims.filter((c) => isLeanDone(c, lean)).length,
  }
}

/**
 * 状态标签优先级：Lean 确认（过了自动关卡即公示）> 异议/改正/自动关卡 > 原始状态。
 * 证伪 + 第二版等价只是「Lean 确认」的前一步，自动关卡没过还不算确认。
 */
export function leanStatusTag(claim: LeanClaim, lean?: LeanData | null): Tag {
  if (isLeanDone(claim, lean)) return { label: 'Lean 确认有问题', tone: 'vermilion' }
  if (isConfirmedClaim(claim, lean)) {
    const judge = claim.judge
    if (onlyGateReview(claim)) return { label: 'Lean 确认 · 公示前 AI 复核写法', tone: 'amber' }
    if (hasOpenReport(claim)) return { label: 'Lean 确认 · 有异议，已撤下公示', tone: 'amber' }
    if (judge?.version?.corrected_in) return { label: '已在 ' + str(judge.version.corrected_in) + ' 改正', tone: 'neutral' }
    if (judge) return { label: 'Lean 确认 · 自动关卡没通过', tone: 'neutral' }
    return { label: 'Lean 确认 · 等自动关卡', tone: 'amber' }
  }
  return LEAN_STATUS[str(claim.status)] || { label: str(claim.status), tone: 'neutral' }
}

/** 表单右侧的汇总标签：跳过整篇，或「N 条 · @user」。 */
export function leanFormTag(allSkipped: boolean, claimCount: number, user: string): Tag {
  return {
    label: allSkipped ? '暂时没法形式化 · @' + user : claimCount + ' 条 · @' + user,
    tone: 'neutral',
  }
}

const claimOrder = new Intl.Collator('en', { numeric: true })

/** 按 form.id 分组，组内按 claim 编号自然升序；一次遍历供列表复用。 */
export function groupClaimsByForm(claims?: Record<string, LeanClaim> | null): Map<string, LeanClaim[]> {
  const out = new Map<string, LeanClaim[]>()
  for (const claim of Object.values(claims || {})) {
    const list = out.get(claim.form)
    if (list) list.push(claim)
    else out.set(claim.form, [claim])
  }
  for (const list of out.values()) {
    list.sort((a, b) => claimOrder.compare(a.id, b.id))
  }
  return out
}

export interface LeanFormEntry {
  form: LeanForm
  id: string
  paper: string
  title: string
  version: string
  user: string
  issue: number
  allSkipped: boolean
  claims: LeanClaim[]
  tag: Tag
}

/** 表单列表：按 issue 降序；claims 提前分好组，避免渲染时反复 filter。 */
export function leanFormEntries(lean?: LeanData | null, titles: Record<string, string> = {}): LeanFormEntry[] {
  const grouped = groupClaimsByForm(lean?.claims)
  return Object.values(lean?.forms || {})
    .map((form) => {
      const claims = grouped.get(form.id) || []
      const allSkipped = bool(form.all_skipped)
      return {
        form,
        id: form.id,
        paper: form.paper,
        title: str(titles[form.paper]),
        version: str(form.version),
        user: str(form.user),
        issue: num(form.issue),
        allSkipped,
        claims,
        tag: leanFormTag(allSkipped, claims.length, str(form.user)),
      }
    })
    .sort((a, b) => b.issue - a.issue)
}

export type LeanFilter = 'all' | keyof LeanKpis

/** 按命题筛选时，只列出匹配的命题，保留原表单用于跳转。 */
export function filterLeanEntries(entries: LeanFormEntry[], filter: LeanFilter, lean?: LeanData | null) {
  if (filter === 'all') return entries
  if (filter === 'forms') return entries.filter(e => participantForm(e.form))
  return entries.flatMap(entry => {
    const claims = entry.claims.filter(c => filter === 'done' ? isLeanDone(c, lean) : c.status === filter)
    return claims.length ? [{ ...entry, claims, tag: leanFormTag(false, claims.length, entry.user) }] : []
  })
}

/** 搜索提交、论文号、标题、提交者或命题。 */
export function searchLeanEntries(entries: LeanFormEntry[], query: string): LeanFormEntry[] {
  const q = paperQuery(query)
  if (!q) return entries
  return entries.filter((entry) =>
    [entry.id, entry.paper, entry.title, entry.user].some(s => s.toLowerCase().includes(q)) ||
    entry.claims.some(c => [c.id, str(c.label), str(c.plain)].some(s => s.toLowerCase().includes(q))),
  )
}

export interface LeanNotice {
  key: string
  label: string
  title: string
  body: string
}

export const leanBody = (goal: string): string =>
  '正文放一个 Lean 文件（lean 代码块）：\n\ntheorem solution : ' + goal + ' := by\n  sorry\n\n规则见 docs/LEAN_PROCESS.md\n'

const MISFORMAL_BODY =
  '形式化哪里和原文不一致（写明定理编号和具体位置，最好附一个很短的 Lean 证明说明它变空洞或变义了）。' +
  '审计台 AI 会独立复核，判不一致就作废这条命题（不计分）：\n\n'

/** 单条命题的 issue 快捷入口：冻结才给 prove/refute，未作废可报 misformal。 */
export function leanClaimNotices(claim: LeanClaim): LeanNotice[] {
  const out: LeanNotice[] = []
  if (claim.status === 'frozen') {
    out.push({ key: 'prove', label: 'prove', title: 'prove ' + claim.id, body: leanBody('Audit.' + claim.id) })
    out.push({ key: 'refute', label: 'refute', title: 'refute ' + claim.id, body: leanBody('¬ Audit.' + claim.id) })
  }
  if (claim.status !== 'retired') {
    out.push({ key: 'misformal', label: '报告写错', title: 'misformal ' + claim.id, body: MISFORMAL_BODY })
  }
  return out
}

/** 表单级 issue 入口：review 审清单，formalise 独立再形式化（全跳过时措辞不同）。 */
export function leanFormNotices(form: LeanForm, allSkipped: boolean): LeanNotice[] {
  if (allSkipped) {
    return [{
      key: 'formalise',
      label: 'formalise',
      title: 'formalise ' + form.paper,
      body: '觉得上面的理由不成立：照 prompt/lean-zh.md 独立形式化这篇论文。格式见 docs/LEAN_PROCESS.md。\n',
    }]
  }
  return [
    {
      key: 'review',
      label: 'review',
      title: 'review ' + form.id,
      body: '按清单逐条审核，见 docs/LEAN_PROCESS.md「第二段」。',
    },
    {
      key: 'formalise',
      label: 'formalise',
      title: 'formalise ' + form.paper,
      body: '独立再形式化一遍（不要看别人的 Lean 文件），之后可以用 equiv 证明两版等价。格式见 docs/LEAN_PROCESS.md。\n正文放不下时把 .json 和 Lean 文件拖进来作附件：GitHub 不收 .lean，先改名成 claims.lean.txt。\n',
    },
  ]
}

/** 仓库里的 Lean 文件地址。 */
export const leanFileUrl = (id: string): string =>
  'https://github.com/' + REPO + '/blob/main/lean/Audit/' + encodeURIComponent(id) + '.lean'
