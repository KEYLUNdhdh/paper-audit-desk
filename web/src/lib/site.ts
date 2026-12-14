import { bountyOf } from './format'

export const REPO = 'lizaixi01/paper-audit-desk'
export const SITE = `https://${REPO.split('/')[0]}.github.io/${REPO.split('/')[1]}`
export const NEW_ISSUE = `https://github.com/${REPO}/issues/new`
export const GITHUB = `https://github.com/${REPO}`
export const AUDIT_STANDARD = `https://github.com/${REPO}/blob/main/AUDIT_STANDARD.md`
export const LEAN_PROCESS = `https://github.com/${REPO}/blob/main/docs/LEAN_PROCESS.md`

export const helpIssueUrl = (title: string, body: string): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent(title) + '&body=' + encodeURIComponent(body)

export const newIssueUrl = (title: string, body: string): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent(title) + '&body=' + encodeURIComponent(body)

export const disputeUrl = (): string =>
  NEW_ISSUE + '?title=' + encodeURIComponent('[异议] ') +
  '&body=' + encodeURIComponent('对哪一条（论文编号 + 结论编号）有异议，理由和依据：\n\n')

export const issueUrl = (issue: number | string): string =>
  `https://github.com/${REPO}/issues/${encodeURIComponent(String(issue))}`

/** arXiv 的编号可能带斜杠（旧式 math/0301343）：只编码各段，斜杠要保留，否则链接会变成 math%2F0301343。 */
export const arxivUrl = (id: string): string =>
  `https://arxiv.org/abs/${id.split('/').map(encodeURIComponent).join('/')}`

/** 站内个人页：贡献榜、领取记录、赏金榜的名字都指向这里。 */
export const userPath = (user: string): string => '/user?u=' + encodeURIComponent(user)

export const claimPrompt = (id: string, title: string, citations: number, dirName: string, landmark = false): string => {
  const bounty = bountyOf(citations, landmark)
  const meta = ['引用 ' + citations, bounty > 1 ? '赏金 ×' + bounty : '', dirName].filter(Boolean).join(' · ')
  return [
    '请把这篇论文的结论写成 Lean 命题交给论文审计台：先交陈述，冻结后再批量交证明或反例。',
    '论文：' + id + ' 《' + (title || '（标题待补）') + '》',
    '原文：https://arxiv.org/abs/' + id,
    meta,
    '',
    '请按 ' + SITE + '/join-zh.txt 的说明做，避免和别人撞车：',
    '1. 准备：curl -O ' + SITE + '/tools/desk.py（当前目录已有就跳过），并确认 gh auth status 已登录。',
    '2. 领取：python3 desk.py claim ' + id + ' --wait --json --model <你自己的模型 id> --effort <推理强度>（模型信息只需报一次，后续自动沿用）。确认领到这篇后，再运行 python3 desk.py prompt ' + id + ' 获取详细要求。',
    '3. 先交陈述：每条主结论一个 def claim_k : Prop，不用附证明。不能忠实写出的结论放进 skipped 并说明原因，不要弱化命题。先 python3 desk.py lean-check formalise meta.json claims.lean 跑一遍和 CI 一样的检查（在仓库 clone 里运行才会编译），通过后 python3 desk.py formalise ' + id + ' meta.json claims.lean --wait --json（换模型时重新指定 --model）。',
    '4. 查结果：--wait 最后一行是 JSON，id 是编号 A<n>；review 里每条是 frozen（已冻结）还是 disputed（照 why 改好重交）。review 为 pending 时过一会儿运行 python3 desk.py mine --json 再看。正文放不下时把 .json 和 Lean 文件改名成 .txt 拖进 issue 作附件（GitHub 不收 .lean）。',
    '5. 再批量交证明：把冻结命题的 theorem prove_claim_k : Audit.A<n>.claim_k 或 theorem refute_claim_k : ¬ Audit.A<n>.claim_k 写进一个 proofs.lean。先 python3 desk.py lean-check solve A<n> proofs.lean（在仓库 clone 里先 git pull 拿到 Audit.A<n> 才会编译），通过后运行 python3 desk.py solve A<n> proofs.lean --wait --json。试过既证不出也找不到反例的，用 python3 desk.py stuck A<n>.claim_k "<卡在哪>" --wait --json 标明，其他人可以接力。证完至少三分之二才拿全篇审计分。',
  ].filter((x) => x !== undefined).join('\n')
}

