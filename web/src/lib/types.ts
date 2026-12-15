export type Num = number | string | null | undefined
export type Bool = boolean | string | null | undefined

/** 首页读数，由 tools/lean_desk.py overview() 每次同步时算好（口径见 lib/stats.ts）。 */
export interface Overview {
  updated?: string
  /** 已审论文：至少一条人写的 Lean 命题审核通过。 */
  audited?: string[]
  /** 已有正式归属，但还没有命题通过审核。旧版概览无此字段。 */
  owned_unreviewed?: Record<string, string>
  /** 审核通过的人写命题条数。 */
  statements?: Num
  /** Lean 确认有问题、能进展示厅的论文。 */
  confirmed?: string[]
  confirmed_claims?: Num
  /** 找到问题的论文（不含笔误）和它走到哪一步：published 已公示、pending 等自动关卡（旧数据可能有 publishing，按已公示算）。 */
  found?: Array<{ paper: string; stage: 'published' | 'pending' | string }>
  /** 只有笔误或轻微问题（不影响主定理）的论文篇数。 */
  misprints?: Num
  open_tasks?: Num
}

export interface Direction {
  id: string
  name?: string
  desc?: string
  color?: string
  audited?: Num
  open?: Num
  issues?: Num
  pending?: Num
}

export interface Task {
  id: string
  title?: string
  year?: Num
  field?: string
  topic?: string
  citations?: Num
  citations_checked?: Bool
  /** 后端 tools/venue.py 查的：true = OpenAlex、Semantic Scholar、arXiv 都没查到正式发表版本（前端标「未查到发表版本」，不说「没发表」）。没查过时没有这个字段。 */
  preprint?: Bool
  /** 查到的发表处（期刊/会议名或 journal_ref）；没查到时没有。 */
  venue?: string
  /** 正式发表版本的 DOI（不带 https://doi.org/）；没查到时没有。 */
  doi?: string
  /** true = arXiv 上作者写的是 To appear / Accepted 等，前端标「已录用」。 */
  accepted?: Bool
  /** 发表处简称（CVPR、J. Amer. Math. Soc.）；取不到时没有。 */
  venue_short?: string
  /** 正式发表年份（Crossref 或名称里写明的），不用 arXiv 首发年份；取不到时没有。 */
  venue_year?: Num
  cls?: string
  why?: string
  source?: string
  added_by?: string
  skip_reports?: Bool | Array<{ user?: string; issue?: Num; form?: string }>
  /** 醒目标签：知名作者或里程碑论文，只用于提示，不影响排序。 */
  spotlight?: string
}

export interface ClaimLead {
  label?: string
  severity?: string
}

export interface Claim {
  status?: string
  auditors?: string[]
  user?: string
  at?: string
  leads?: ClaimLead[]
  check_for?: string
}

export interface Paper {
  id: string
  title?: string
  statements?: Num
  proved?: Num
  disproved?: Num
  ours?: Num
  pending?: Num
  misprint?: Num
  substantive?: Bool
  topic?: string
  citations_checked?: Bool
  citations?: Num
  /** 后端 tools/venue.py 查的：true = OpenAlex、Semantic Scholar、arXiv 都没查到正式发表版本（前端标「未查到发表版本」，不说「没发表」）。没查过时没有这个字段。 */
  preprint?: Bool
  /** 查到的发表处（期刊/会议名或 journal_ref）；没查到时没有。 */
  venue?: string
  /** 正式发表版本的 DOI（不带 https://doi.org/）；没查到时没有。 */
  doi?: string
  /** true = arXiv 上作者写的是 To appear / Accepted 等，前端标「已录用」。 */
  accepted?: Bool
  /** 发表处简称（CVPR、J. Amer. Math. Soc.）；取不到时没有。 */
  venue_short?: string
  /** 正式发表年份（Crossref 或名称里写明的），不用 arXiv 首发年份；取不到时没有。 */
  venue_year?: Num
}

export interface SubmissionClaim {
  label?: string
  status?: string
  severity?: string
  rerun?: string
  agrees?: Bool
}

export interface ConfirmedLead {
  label?: string
  severity?: string
}

export interface Submission {
  paper: string
  user?: string
  issue?: Num
  at?: string
  status?: string
  summary?: string
  n?: Num
  fails?: Num
  rerun_ok?: Bool
  claims?: SubmissionClaim[]
  confirmed?: ConfirmedLead[]
  points?: Num
  unconfirmed?: ConfirmedLead[]
  accepted_at?: string
  submitted_at?: string
}

export interface FindingChecks {
  lean?: Bool
  python?: Bool
  version?: Bool
  human?: Bool
  author?: Bool
}

export interface Finding {
  paper: string
  sev?: string
  title?: string
  text?: string
  script?: string
  paper_title?: string
  checks?: FindingChecks
  source?: string
  ref?: string
  issue?: Num
  version?: string
}

export interface LeanQueueItem {
  id: string
  paper: string
  label?: string
  severity?: string
  users?: string[]
  issues?: string[]
  aliases?: string[]
  lean?: {
    status?: string
    detail?: string
    checks?: FindingChecks
    version?: string
    confirmed_by?: string[]
  }
}

export interface LeanReview {
  user?: string
  issue?: Num
  verdict?: string
  note?: string
  at?: string
}

export interface LeanEquiv {
  other: string
  user?: string
  issue?: Num
}

export interface LeanResult {
  kind?: string
  user?: string
  issue?: Num
  at?: string
  module?: string
}

export interface LeanFormSkipped {
  label?: string
  why?: string
  original?: string
}

export interface LeanForm {
  id: string
  paper: string
  user?: string
  issue?: Num
  at?: string
  version?: string
  skipped?: LeanFormSkipped[]
  all_skipped?: Bool
  /** 按审计包规则交的：每条附证明或反例，证明成立也要第二版等价才计分。 */
  package?: Bool
}

/** 有人对确认提出异议：status=open 时公示暂停。 */
export interface LeanReport {
  user?: string
  issue?: Num
  at?: string
  status?: string
  /** 公示前审计台 AI 自动开的写法复核（靠复核冻结的证伪），不是有人提异议。 */
  auto?: boolean
}

/** 审计台 AI 的自动关卡：版本核对、Python 重算、定性，通过后当场公示（publish_at 是公示时间）。 */
export interface LeanJudge {
  severity?: string
  agree?: Bool
  version?: { latest?: string; ok?: Bool; corrected_in?: string }
  recompute?: { ok?: Bool }
  passed?: Bool
  publish_at?: string
  at?: string
}

export interface LeanClaim {
  id: string
  form: string
  paper: string
  user?: string
  label?: string
  original?: string
  plain?: string
  status?: string
  reviews?: LeanReview[]
  equiv?: LeanEquiv[]
  reports?: LeanReport[]
  judge?: LeanJudge
  result?: LeanResult | null
  severity?: string
  checked?: { user?: string; at?: string }
}

export interface LeanData {
  forms?: Record<string, LeanForm>
  claims?: Record<string, LeanClaim>
}

/** data/lean_text.json：从网页版 lean 里拆出去的展示文字（tools/web_data.py），键和 lean 一致。 */
export interface LeanText {
  /** 形式化编号 → 跳过的结论及理由（LeanForm.skipped） */
  forms?: Record<string, LeanFormSkipped[]>
  /** 命题编号 → 白话说明（LeanClaim.plain） */
  claims?: Record<string, string>
}

export interface LeaderboardEntry {
  user: string
  points?: Num
  clue_points?: Num
  lean_points?: Num
  /** Lean 流程上线前用内部流水线记的分：只作荣誉记录，不计入 points。 */
  early_points?: Num
  reviewed?: Num
  pending?: Num
  recommended?: Num
  rank?: Num
  lean?: Record<string, Num>
  sev?: Record<string, Num>
}

/** data/lean_credits.json：按 user × paper × kind 记录的 Lean 计分明细。 */
export interface LeanCredit {
  user: string
  paper?: string
  source?: string
  kind?: string
  count?: Num
  mult?: Num
  points?: Num
}

export interface Badge {
  user: string
  badge?: string
  no?: Num
  since?: string
  note?: string
}

/** data/agents.json 的一行：一个模型、一个 Harness，或矩阵里的一格（tools/agents.py 生成）。 */
export interface AgentRow {
  name?: string
  model?: string
  harness?: string
  provider?: string
  points?: Num
  /** 审完的论文篇数 */
  audit?: Num
  /** 证出主定理的篇数 */
  main?: Num
  formalise?: Num
  prove?: Num
  problem?: Num
  users?: Num
  /** 按推理强度分的分数；全是 unknown 时省略。 */
  efforts?: Record<string, Num>
}

/** data/agents.json：模型榜。模型、Harness、推理强度都是提交者自报的。 */
export interface AgentsData {
  models?: AgentRow[]
  harnesses?: AgentRow[]
  matrix?: AgentRow[]
  /** 模型、Harness 都没报的分。 */
  unreported?: { points?: Num; users?: Num }
  /** 没报模型的分（含两样都没报的）：不进模型榜和组合。 */
  no_model?: { points?: Num; users?: Num }
  /** 没报 Harness 的分（含两样都没报的）：不进 Harness 榜和组合。 */
  no_harness?: { points?: Num; users?: Num }
}

/** data/activity.json：每个用户按北京时间日期记录当天得的 Lean 分。 */
export interface ActivityData {
  updated?: string
  users?: Record<string, Record<string, Num>>
}

/** data/ai_usage.json 的一行：审计台 AI 的一轮巡检（tools/lean_desk.py ai_record 写，最近 1000 轮）。 */
export interface AiUsageRow {
  at: string
  /** 巡检车道：fast（审核、关卡等等回复的活）或 slow（要编译 Lean 的活）；没有就是两条一起跑的旧记录。 */
  lane?: 'fast' | 'slow' | 'all'
  seconds?: number
  limits?: Record<string, number>
  /** 这一轮每类活做成了几件（出错的不算）。 */
  done?: Record<string, number>
  errors?: number
  /** 各模型调用次数：step / strong / backup / free 等。 */
  calls?: Record<string, number>
  /** 本轮出现的渠道不可用报错：401/403 密钥失效、402/花费上限额度用完（按渠道名记）。 */
  auth_errors?: Record<string, string>
  /** 因缺少第二家独立模型（如免费池限流/冷却）推迟到下一轮的数量（按活的类型记）。 */
  deferred?: Record<string, number>
  /** 本轮记录后的核心积压快照，方便估算清空时间。 */
  backlog?: { review?: number; judge?: number; second?: number; equiv?: number }
  /** 是否触发了本轮总时长上限提前收尾。 */
  budget_reached?: boolean
  /** 本轮并行的分片数（快/慢车道多片并发时记录）。 */
  shards?: number
  /** 服务商账单：本期已用、总额度（元）。 */
  used?: number
  total?: number
  currency?: string
  /** 这一轮花的钱。 */
  cost?: number
}

/** data/proposals.json：别人推荐的论文。机器人查重、查分类后进这里，审计台 AI 判断能不能用 Lean 审计。note 是推荐理由。 */
export interface Proposal {
  id: string
  title?: string
  year?: Num
  field?: string
  topic?: string
  user?: string
  issue?: Num
  at?: string
  status?: 'pending' | 'accepted' | 'rejected' | 'error' | string
  note?: string
  claim?: string
  why?: string
  decided_at?: string
}

/** data/progress.json：每个参与者的论文和命题走到哪一步（tools/lean_desk.py user_progress 写，判定和 desk.py mine 同一份）。前端只显示，不自己推导。 */
export type ProgressTone = 'todo' | 'wait' | 'good' | 'problem' | 'minor' | 'neutral'
export interface ProgressKind { stage: number; tone: ProgressTone; say: string }
export interface ProgressRow { id: string; k: string; label?: string; why?: string; since?: string }
/** 派给这个人的复核（k=duty，还没交第二版）和交了第二版、等他证等价的（k=peer_equiv）。和 desk.py mine 的同一份。 */
export interface ProgressDuty {
  id: string; k: 'duty' | 'peer_equiv' | string; paper: string; title: string; next: string; say: string
  label?: string; since?: string; until?: string; of?: string
}
export interface ProgressPaper {
  paper: string
  title: string
  rows: ProgressRow[]
  missing?: string[]
  /** 领了还没交：领取时间 */
  claimed?: string
  /** 这篇要不要你的 AI 动手（有待办、缺主结论没写、或领了还没交） */
  act: boolean
  stages: number[]
  todo: number
  wait: number
  done: number
}
export interface ProgressUser {
  user: string; points: number; todo: number; wait: number; done: number
  /** 要你的 AI 动手的论文篇数 */
  act_papers: number
  /** 领了还没交的篇数 */
  claimed: number
  papers: ProgressPaper[]
  /** 交一份审一份：手里的复核。旧数据没有。 */
  duties?: ProgressDuty[]
}
export interface ProgressData {
  schema: number
  stages: string[]
  kinds: Record<string, ProgressKind>
  users: Record<string, ProgressUser>
}

/** data/owners.json（tools/lean_desk.py claim_owners）：每条没走完的命题现在等谁。前端只翻译，不自己推导。 */
export interface OwnersData {
  schema: number
  /** [用户名（'' 是还没人接，desk-ai 是审计台 AI）, says 的代码] */
  owners: Record<string, [string, string]>
  says: Record<string, string>
}

/** data/duties.json（tools/lean_desk.py DUTIES）：派出去、还没交的复核，按命题编号。租期 DUTY_HOURS 小时，过期的机器人每小时收回。 */
export type DutiesData = Record<string, { user: string; at: string; issue?: number; paper?: string }>

export interface DataMap {
  activity: ActivityData
  overview: Overview
  directions: Direction[]
  tasks: Task[]
  proposals: Proposal[]
  claims: Record<string, Claim>
  papers: Paper[]
  submissions: Submission[]
  findings: Finding[]
  lean_queue: LeanQueueItem[]
  lean: LeanData
  lean_text: LeanText
  leaderboard: LeaderboardEntry[]
  badges: Badge[]
  lean_credits: LeanCredit[]
  agents: AgentsData
  ai_usage: AiUsageRow[]
  progress: ProgressData
  owners: OwnersData
  duties: DutiesData
}

export type DataName = keyof DataMap
