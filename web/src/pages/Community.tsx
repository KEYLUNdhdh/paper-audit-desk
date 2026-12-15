import { useReturning, useVisitState } from '../lib/useVisit'
import { useRowMotion } from '../lib/useRowMotion'
import PreviewList from '../components/PreviewList'
import { useSelectionRail } from '../lib/useSelectionRail'
import { NoMatch } from '../components/Panel'
import { useEffect, useMemo, useState } from 'react'
import { Link, useLocation } from 'react-router-dom'
import { FileCode, HandHeart, Megaphone, Scale, Server, Share2, Wrench } from 'lucide-react'
import { useData } from '../lib/useData'
import { fmtDate, fmtInt, num, str, term } from '../lib/format'
import { AI4MATH_NOTE, compositionFor, FAME_EXAMPLES, SCORE_RULES, type Composition } from '../lib/score'
import { cnToday, ymd } from '../lib/activity'
import Section from '../components/Section'
import PageHero from '../components/PageHero'
import Avatar from '../components/Avatar'
import Drawer from '../components/Drawer'
import SearchInput from '../components/SearchInput'
import Skeleton from '../components/Skeleton'
import ErrorBar from '../components/ErrorBar'
import ScoreBreakdown from '../components/ScoreBreakdown'
import RankRow from '../components/RankRow'
import PioneerBadge, { pioneerNo } from '../components/PioneerBadge'
import RecentClaims from '../components/RecentClaims'
import AgentBoard from '../components/AgentBoard'
import { GITHUB, helpIssueUrl, SITE, userPath } from '../lib/site'
import type { Badge, LeaderboardEntry } from '../lib/types'
import '../styles/people-chapters.css'

const HELPS: Array<{
  icon: typeof HandHeart
  title: string
  text: string
  label: string
  to?: string
  href?: string
}> = [
  {
    icon: HandHeart,
    title: '形式化论文',
    text: '选一个方向领一篇，把 Lean 提示词交给任何 AI，让它把论文的结论忠实地写成 Lean 命题并提交。知名论文的分乘知名度倍数，最高 ×50。',
    to: '/join',
    label: '去加入',
  },
  {
    icon: FileCode,
    title: 'Lean 形式化',
    text: '把论文的结论写成 Lean 命题，冻结后再交证明或反例。交一份审一份：另一位参与者照原文独立重写命题、Lean 验证两版等价，审计台 AI 只处理对不上的。',
    href: SITE + '/prompt/lean-zh.md',
    label: '看 Lean 提示词',
  },
  {
    icon: Megaphone,
    title: '推荐论文',
    text: '把还没人审过的数学、理论计算机论文推荐给审计台：机器人查重、查分类，审计台 AI 读摘要判断能不能用 Lean 审计，能才进待领池。',
    to: '/join?section=recommend',
    label: '推荐一篇',
  },
  {
    icon: Scale,
    title: '完善评分规则',
    text: '觉得计分不公平、能被刷分，或者想加新的奖励（比如交叉复核、找出误报）？提建议，讨论后写进规则。',
    href: helpIssueUrl('[规则建议] ', '现在的规则哪里不合理，建议怎么改：\n\n'),
    label: '提建议',
  },
  {
    icon: Wrench,
    title: '开发与维护',
    text: '网站、机器人、审计提示词和 Lean 检查流程都在本仓库，开源。修 bug、加功能、改文档都欢迎。',
    href: GITHUB + '/issues',
    label: '看 issue',
  },
  {
    icon: Server,
    title: '服务器与稳定性',
    text: '缺能长时间跑 Lean 的机器（32 GB 内存以上），也缺人帮忙盯 GitHub Actions、Pages 和机器人故障。',
    href: helpIssueUrl('[帮忙] 服务器与稳定性', '我能提供 / 我能帮忙：\n\n'),
    label: '我能帮忙',
  },
  {
    icon: Share2,
    title: '宣传推广',
    text: '把审计台分享给数学、计算机方向的同学和老师；写介绍、做视频、在群里拉人都算。',
    href: helpIssueUrl('[帮忙] 宣传推广', '我打算在哪里、怎么宣传：\n\n'),
    label: '报名',
  },
]

const githubUrl = (user: string): string => 'https://github.com/' + encodeURIComponent(user)

export default function Community() {
  const { data, loading, error, stale, retry } = useData(
    ['leaderboard', 'badges', 'lean_credits', 'agents', 'activity'],
    ['leaderboard', 'badges'],
  )
  const { hash, state } = useLocation()
  // A profile links to the same cumulative position, even outside the top five.
  const rankUser = typeof state?.rankUser === 'string' ? state.rankUser : ''
  const returning = useReturning()
  useEffect(() => {
    if (loading || returning || (hash !== '#pioneers' && hash !== '#models')) return
    const frame = requestAnimationFrame(() => {
      const heading = document.getElementById(hash.slice(1) + '-title')
      if (!heading) return
      if (hash === '#pioneers') {
        heading.tabIndex = -1
        heading.focus({ preventScroll: true })
      }
      heading.scrollIntoView({ block: 'start', behavior: 'instant' })
    })
    return () => cancelAnimationFrame(frame)
  }, [hash, loading, returning])
  const [rankQ, setRankQ] = useVisitState('rankQ', rankUser)
  const [allQ, setAllQ] = useVisitState('allQ', '')
  const [allRank, setAllRank] = useVisitState('allRank', false)
  const [rulesOpen, setRulesOpen] = useState(false)
  // 默认看本月榜：每月从零比，后来的人也追得上；总榜一键切换
  const [period, setPeriod] = useVisitState<'month' | 'all'>('period', rankUser ? 'all' : 'month')
  const rail = useSelectionRail(period)
  const [leaders, captureOrder] = useRowMotion(':scope > .leader-row', period)

  const view = useMemo(() => {
    const month = ymd(cnToday()).slice(0, 7)
    const days = data.activity?.users || {}
    const monthOf = (user: string): number => {
      const row = days[user] || days[Object.keys(days).find((u) => term(u) === term(user)) || ''] || {}
      return Math.round(Object.entries(row).reduce((s, [d, v]) => (d.startsWith(month) ? s + num(v) : s), 0))
    }
    const all = (data.leaderboard || []).filter((b) => num(b.points) > 0)
    const sorted = period === 'month'
      ? all.map((b) => ({ ...b, month: monthOf(b.user) })).sort((a, b) => b.month - a.month || num(b.points) - num(a.points))
      : all.map((b) => ({ ...b, month: undefined as number | undefined }))
    const board = sorted.map((b, i) => ({ ...b, rank: i + 1 }))
    const pioneers = (data.badges || [])
      .filter((b) => b.badge === 'pioneer')
      .sort((a, b) => num(a.no) - num(b.no))
    const pioneerByUser = new Map(pioneers.map((b) => [term(b.user), b]))
    const credits = data.lean_credits ?? null
    // 每行只算一次，搜索 / 抽屉复用同一份组成。
    const compositionByUser = new Map(
      board.map((b) => [term(b.user), compositionFor(credits, b.user, b.lean)]),
    )
    return { board, pioneers, pioneerByUser, compositionByUser }
  }, [data, period])

  const { board, pioneers, pioneerByUser, compositionByUser } = view
  const peak = Math.max(0, ...board.map(b => b.month ?? num(b.points)))
  const q = term(rankQ)
  const rankHits = board.filter((b) => !q || term(b.user).includes(q))
  // 抽屉里单独搜索：在抽屉里输入不该把背后的榜单也过滤掉。
  const allQuery = term(allQ)
  const allHits = board.filter((b) => !allQuery || term(b.user).includes(allQuery))

  const openAll = () => {
    setAllQ('')
    setAllRank(true)
  }

  return (
    <div className="community-page">
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} savedAt={stale} /></div>}

      <PageHero
        title="贡献榜"
        lede="月榜每月重置。点用户名看记录，点分数看明细。"
      />

      <div className="wrap">
        <Section
          id="rank"
          title={period === 'month' ? '本月排名' : '总排名'}
          hint={<span role="status">{q ? rankHits.length + ' 条匹配' : board.length + ' 人上榜'}</span>}
          actions={
            <>
              <button
                type="button"
                className="link-quiet text-base"
                aria-haspopup="dialog"
                onClick={() => setRulesOpen(true)}
              >
                计分规则
              </button>
              {board.length > 5 && (
                <button type="button" className="link-quiet text-base" onClick={openAll}>
                  查看全部 {board.length} 人
                </button>
              )}
            </>
          }
        >
          <div className="rank-controls">
            <div className="period-switch" ref={rail} role="group" aria-label="榜单周期">
              <button type="button" aria-pressed={period === 'month'} onClick={() => { if (period !== 'month') { captureOrder(); setPeriod('month') } }}>本月</button>
              <button type="button" aria-pressed={period === 'all'} onClick={() => { if (period !== 'all') { captureOrder(); setPeriod('all') } }}>总榜</button>
            </div>
            <SearchInput value={rankQ} onChange={setRankQ} label="搜索贡献榜" placeholder="搜索 GitHub 用户名" />
          </div>
          {loading && !data.leaderboard ? <Skeleton rows={5} /> : (
            <div ref={leaders} className="leader-list">
              {rankHits.slice(0, q ? undefined : 5).map((b) => (
                <LeaderRow
                  key={b.user}
                  entry={b}
                  peak={peak}
                  pioneer={pioneerByUser.get(term(b.user))}
                  composition={compositionByUser.get(term(b.user))}
                />
              ))}
              {rankHits.length === 0 && (
                q ? <NoMatch message="没有匹配的用户。" reset={() => setRankQ('')} />
                  : <p className="py-4 text-base text-dim">还没有人上榜。提交 Lean 形式化、证明或反例后可以获得积分。</p>
              )}
            </div>
          )}
        </Section>

        <AgentBoard data={data.agents} loading={loading} />

        <Section
          id="pioneers"
          title="审计先驱者"
          hint={<span>{pioneers.length} 位</span>}
        >
          {pioneers.length ? (
            <div className="pioneers-view">
              <p className="min-w-0 max-w-2xl text-pretty text-base leading-8 text-dim">
                在 2026 年 12 月 10 日切换到 Lean 前提交过 Python 审计，或切换时正在审计的参与者，永久保留这枚勋章。早期贡献不计入当前得分。
              </p>
              <div className="pioneers-badge">
                <PioneerBadge variant="large" />
                <p className="num text-[11px] tracking-wide text-dim">2026-12-10 授予</p>
              </div>
              <PreviewList className="pioneers-list" label="先驱者名单" unit="位先驱者">
                {pioneers.map((b: Badge) => (
                  <li key={b.user} className="min-w-0 bg-bg">
                    <a
                      className="flex h-full min-w-0 items-start gap-3 p-4 transition-colors hover:bg-surface-2 motion-reduce:transition-none"
                      href={githubUrl(b.user)}
                      target="_blank"
                      rel="noreferrer"
                    >
                      <Avatar user={b.user} size={40} />
                      <span className="flex min-w-0 flex-1 flex-col">
                        <span className="flex min-w-0 items-baseline gap-2">
                          <span className="num shrink-0 text-[11px] text-dim">{pioneerNo(b.no)}</span>
                          <span className="min-w-0 flex-1 truncate text-base" title={'@' + b.user}>@{b.user}</span>
                        </span>
                        {str(b.note) && (
                          <span className="mt-1 block text-xs leading-5 text-dim [overflow-wrap:anywhere]">{b.note}</span>
                        )}
                        <span className="num mt-auto block pt-1 text-[11px] text-dim">{fmtDate(b.since)} 授予</span>
                      </span>
                    </a>
                  </li>
                ))}
              </PreviewList>
            </div>
          ) : (
            <p className="text-base text-dim">暂无记录。</p>
          )}
        </Section>

        <RecentClaims ready={!loading} />

        <Section id="help" title="一起来做" hint={<span>不只审计，下面每一项都缺人</span>}>
          <div className="grid gap-px bg-line md:grid-cols-2 xl:grid-cols-4">
            {HELPS.map((h) => {
              const Icon = h.icon
              return (
                <article
                  key={h.title}
                  className="help-item"
                >
                  <details>
                    <summary>
                      <Icon size={19} aria-hidden="true" />
                      <h3>{h.title}</h3>
                    </summary>
                    <p className="text-base leading-7 text-dim">{h.text}</p>
                  {h.to ? (
                    <Link className="mt-4 inline-flex items-center gap-1 text-base text-mineral hover:underline" to={h.to}>
                      {h.label}
                    </Link>
                  ) : (
                    <a
                      className="mt-4 inline-flex items-center gap-1 text-base text-mineral hover:underline"
                      href={h.href}
                      target="_blank"
                      rel="noreferrer"
                    >
                      {h.label}
                    </a>
                  )}
                  </details>
                </article>
              )
            })}
          </div>
        </Section>
      </div>

      <Drawer open={allRank} title={`贡献榜 · ${board.length} 人`} onClose={() => setAllRank(false)}
        resetOn={allQ}
        toolbar={<SearchInput value={allQ} onChange={setAllQ} label="搜索贡献榜" placeholder="搜索 GitHub 用户名" />}
      >
        {allHits.map((b) => (
          <LeaderRow
            key={b.user}
            entry={b}
            peak={peak}
            pioneer={pioneerByUser.get(term(b.user))}
            composition={compositionByUser.get(term(b.user))}
          />
        ))}
        {allHits.length === 0 && <p className="text-base text-dim">没有匹配的用户。</p>}
      </Drawer>

      <Drawer open={rulesOpen} title="计分规则" onClose={() => setRulesOpen(false)}>
        <ScoreRules />
      </Drawer>
    </div>
  )
}

function LeaderRow({
  entry,
  peak,
  pioneer,
  composition,
}: {
  entry: LeaderboardEntry & { rank: number; month?: number }
  peak: number
  pioneer?: Badge
  composition?: Composition
}) {
  const showCumulative = entry.month !== undefined && entry.month !== num(entry.points)
  const points = entry.month ?? num(entry.points)
  const period = entry.month === undefined ? '累计' : '本月'
  return (
    <div className="leader-row">
      <RankRow linked rank={entry.rank} label={'@' + entry.user} period={period} points={points}
        identity={<>
          <Link title={'@' + entry.user} to={userPath(entry.user)}>
            <span className="leader-avatar" aria-hidden="true"><Avatar user={entry.user} size={38} /></span>
            <span>@{entry.user}</span>
          </Link>
          {pioneer && <PioneerBadge no={pioneer.no} />}
        </>}
        summary={<>
          {points < peak && <span>{period}得分为榜首的 {Number((100 * points / peak).toFixed(1))}%</span>}
          {showCumulative && <span>累计 {fmtInt(entry.points)} 分</span>}
        </>}
      >
        <ScoreBreakdown entry={entry} composition={composition} showCumulative={showCumulative} />
      </RankRow>
    </div>
  )
}

/** 计分规则面板：由贡献榜 Section actions 的「计分规则」按钮打开，内容在 Drawer 里。 */
function ScoreRules() {
  const fame = FAME_EXAMPLES.map((t) => `${fmtInt(t.cites)} 次 ×${t.mult}`).join('、')
  return (
    <div className="max-w-2xl">
      <p className="text-base leading-7 text-dim">
        按篇计分：每人每篇论文每项只算一次，报告形式化错误不再加分。「找到问题」在别人独立写的那一版和你的命题对上时先记 5 分基础分，自动关卡定性为实质性后补到 30 分；定性只升不降，不会先给高分再扣回；只有 Lean 确认本身被撤销（例如等价证明被查出是空洞的）时这条相关的分（找到问题、主定理、审完一篇的份额、复核分）才撤回，重新证实后补回。复核别人的论文（独立写一版并证出等价）记复核分。全部历史已按这套规则重算（2026-12-12）。
      </p>
      <table className="mt-5 w-full table-fixed border-collapse text-xs">
        <colgroup>
          <col />
          <col className="w-24" />
          <col className="w-12" />
        </colgroup>
        <thead>
          <tr className="text-dim">
            <th className="border-b border-line py-2 pr-4 text-left font-normal">动作</th>
            <th className="border-b border-line py-2 pr-4 text-right font-normal">分值</th>
            <th className="border-b border-line py-2 text-right font-normal">单位</th>
          </tr>
        </thead>
        <tbody>
          {SCORE_RULES.map((r) => (
            <tr key={r.label}>
              <td className="border-b border-line py-2 pr-4">{r.label}</td>
              <td className="num border-b border-line py-2 pr-4 text-right whitespace-nowrap">{r.points}</td>
              <td className="border-b border-line py-2 text-right text-dim">{r.unit}</td>
            </tr>
          ))}
        </tbody>
      </table>
      <p className="mt-4 text-xs leading-6 text-dim">
        倍数 = √引用数 ÷ 3，最低 1、最高 50（引用 {fame}）。里程碑论文保底 ×20，引用量高时按更高倍数计。一篇论文的所有分都乘这个倍数。主定理由审计台 AI 从论文摘要和引言判断。
      </p>
      <p className="mt-1 text-xs leading-6 text-dim">
        分数按 data/lean_credits.json 明细累加，逐项之和等于榜单总分。{AI4MATH_NOTE}
      </p>
    </div>
  )
}
