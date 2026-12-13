// These are local page links. They never claim a paper or submit a task.
const entries = [
  { to: '/join', title: '带 AI 加入', terms: '加入 领题 审计 prompt 参与 指令 join' },
  { to: '/findings', title: '问题与证据', terms: '问题 证据 已公示 反例 复核 findings' },
  { to: '/results', title: '查看 Lean 命题', terms: '论文 记录 证明 results' },
  { to: '/results?section=bounty', title: '赏金榜', terms: '领题 可领取 赏金 bounty' },
  { to: '/community', title: '贡献榜', terms: '总榜 排名 月榜 计分 积分 community' },
  { to: '/user', title: '我的审计记录', terms: '用户 个人 参与者 得分 贡献 热力图 user' },
  { to: '/join?section=recommend', title: '推荐论文', terms: '提名 推荐 论文 recommend' },
  { to: '/community#pioneers', title: '审计先驱者', terms: '荣誉 先驱 勋章' },
  { to: '/dashboard', title: '数据看板', terms: '概览 统计 dashboard' },
  { to: '/dashboard?section=pool', title: '论文分布', terms: '审计池 论文池 网格 分布 统计' },
  { to: '/dashboard?section=trend', title: '提交趋势', terms: '趋势 活动 统计' },
  { to: '/dashboard?section=directions', title: '方向进度', terms: '方向 进度 研究方向 统计' },
  { to: '/dashboard?section=desk-ai', title: 'AI 待办', terms: '审核 队列 排队 复核 编译' },
  { to: '/', title: '首页', terms: '平台 初衷 理念 审计流程 home' },
]

export function findCommands(input: string) {
  const q = input.toLowerCase().trim()
  if (!q) return entries.slice(0, 4)
  const terms = q.split(/\s+/)
  return entries.filter(row => {
    const text = (row.title + ' ' + row.terms).toLowerCase()
    return terms.every(term => text.includes(term))
  }).sort((a,b) => Number(b.title.toLowerCase().includes(q)) - Number(a.title.toLowerCase().includes(q)))
}
