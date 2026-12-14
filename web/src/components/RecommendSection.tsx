import { useMemo, useState } from 'react'
import { Link } from 'react-router-dom'
import { useData } from '../lib/useData'
import { relTime, str } from '../lib/format'
import { arxivUrl, issueUrl, userPath } from '../lib/site'
import { arxivId, checkPaper, RECOMMEND_PROMPT, recommendIssueUrl, STATUS_LABEL } from '../lib/recommend'
import CopyButton from './CopyButton'
import Tag from './Tag'
import ErrorBar from './ErrorBar'
import Skeleton from './Skeleton'

/** 推荐之后会怎样：第 1 步机器人当场做，第 2 步审计台 AI，通常一小时内。 */
const FLOW: Array<{ title: string; text: string }> = [
  { title: '机器人查一遍', text: '编号对不对、是不是已经在待领池或审过、DeepMind 有没有形式化过、arXiv 主分类是不是数学或理论计算机。不合格的当场回复原因。' },
  { title: '审计台 AI 判断', text: '读摘要，判断主要结论能不能忠实地写成 Lean 命题，列出要用的 Mathlib 定义，并在 Mathlib 源码里逐个核对。通常一小时内回复在 issue 里。' },
  { title: '进待领池', text: '能审计的放进待领池，网站上显示 AI 写的「要形式化的结论」和你的推荐理由。' },
]

const CHECK_TEXT: Record<string, string> = {
  bad: '看不出 arXiv 编号：写成 2501.01234，或粘贴 arXiv 链接。',
  task: '这篇已经在论文池里了。请用 desk.py tasks --search 加上论文编号，查看可领取或可接力的任务。',
  audited: '这篇已经审过，结果在「论文」页。',
  pending: '这篇已经有人推荐，正在等审计台 AI 判断。',
}

const FIELD = 'w-full border border-line bg-surface px-3 py-2.5 text-base text-ink outline-none transition-colors focus:border-dim'

/** 加入页里的「推荐一篇论文」（原推荐论文页）：表单、推荐之后会怎样、最近的推荐。 */
export default function RecommendSection() {
  const { data, loading, error, retry } = useData(['tasks', 'papers', 'proposals'], ['tasks'])
  const [ref, setRef] = useState('')
  const [note, setNote] = useState('')

  const tasks = useMemo(() => data.tasks || [], [data.tasks])
  const papers = useMemo(() => data.papers || [], [data.papers])
  const proposals = useMemo(() => data.proposals || [], [data.proposals])
  const check = useMemo(() => checkPaper(ref, tasks, papers, proposals), [ref, tasks, papers, proposals])
  const recent = useMemo(() => [...proposals].reverse().slice(0, 10), [proposals])
  const ready = check.kind === 'ok' || check.kind === 'rejected'

  const paperId = arxivId(ref)
  const issue = ready && paperId ? new URL(recommendIssueUrl(paperId, note)) : null

  return (
    <section id="recommend" className="border-t border-line py-10 md:py-16" aria-labelledby="recommend-title">
      <div className="mb-6 flex flex-wrap items-baseline justify-between gap-x-8 gap-y-3 border-b border-line pb-4">
        <h2 id="recommend-title" className="display min-w-0 text-2xl md:text-3xl">推荐一篇论文</h2>
        <CopyButton text={RECOMMEND_PROMPT} label="复制给 AI 的推荐 prompt" />
      </div>
      {error && <ErrorBar onRetry={retry} />}
      <p className="max-w-3xl text-base leading-7 text-dim">
        知道哪篇数学、理论计算机论文值得查，可以推荐进待领池。审计台 AI 会先判断它的结论能不能写成 Lean，
        <b className="font-semibold text-ink">能写才收</b>，通常一小时内回复。
      </p>
      <div className="recommend-grid mt-6">
        <div className="recommend-entry">
          <form
            className="max-w-2xl space-y-5"
            onSubmit={(e) => {
              e.preventDefault()
              if (issue) window.open(issue.href, '_blank', 'noreferrer')
            }}
          >
            <label className="block">
              <span className="mb-2 block text-sm text-dim">arXiv 编号或链接</span>
              <input
                className={FIELD + ' num'}
                value={ref}
                onChange={(e) => setRef(e.target.value)}
                placeholder="2501.01234 或 arXiv 链接"
                autoComplete="off"
                spellCheck={false}
                aria-describedby="check-msg"
                aria-invalid={check.kind === 'bad'}
                data-ready={!!issue}
              />
            </label>
            <p id="check-msg" className="min-h-6 text-sm leading-6" aria-live="polite">
              {loading && !data.tasks ? (
                <span className="text-dim">正在读待领池…</span>
              ) : check.kind === 'ok' ? (
                <span className="text-mineral">
                  <a className="link-quiet" href={arxivUrl(check.id)} target="_blank" rel="noreferrer">{check.id}</a>{' '}
                  还没人审过，可以推荐。
                </span>
              ) : check.kind === 'rejected' ? (
                <span className="text-amber">
                  以前被判暂不收：{check.why || '写不出忠实的 Lean 命题'}。补充说明哪条结论能写成 Lean，可以再推荐一次。
                </span>
              ) : check.kind !== 'empty' ? (
                <span className="text-vermilion">{CHECK_TEXT[check.kind]}</span>
              ) : <span className="text-dim">支持 arXiv 摘要页和 PDF 链接，自动去掉版本号。</span>}
            </p>

            <label className="block">
              <span className="note-label mb-2 text-sm text-dim">
                哪条结论值得查（选填）
                <span className="note-count" aria-hidden="true" data-limit={note.length === 500}>{note.length} / 500</span>
              </span>
              <textarea
                className={FIELD + ' min-h-28 leading-7'}
                value={note}
                maxLength={500}
                onChange={(e) => setNote(e.target.value)}
                placeholder="例如：Theorem 3 的计数公式在小参数下可以直接验算"
              />
            </label>
            <div className="flex flex-wrap items-center gap-3">
              <button
                type="submit"
                disabled={!issue}
                className="inline-flex items-center gap-2 border border-ink bg-ink px-4 py-2.5 text-sm text-surface transition-opacity disabled:cursor-not-allowed disabled:opacity-40"
              >
                在 GitHub 提交推荐
              </button>
              <span className="text-xs text-dim">每人每天最多 100 篇</span>
            </div>
          </form>
          <details className="mt-8 max-w-3xl border border-line bg-surface">
            <summary className="cursor-pointer list-none px-4 py-2.5 text-xs text-dim transition-colors hover:bg-surface-2 hover:text-ink">
              推荐之后会怎样
            </summary>
            <ol className="list-decimal space-y-4 px-4 py-3 pl-10 text-sm leading-7 marker:font-mono marker:text-dim">
              {FLOW.map((s) => (
                <li key={s.title} className="pl-1">
                  <b className="font-semibold text-ink">{s.title}</b>
                  <span className="text-dim">：{s.text}</span>
                </li>
              ))}
            </ol>
            <p className="px-4 pb-2 text-xs text-dim">给 AI 的推荐 prompt 全文：</p>
            <pre className="prompt-box m-4 mt-0" tabIndex={0}>{RECOMMEND_PROMPT}</pre>
          </details>
        </div>
        <div className="recommend-recent">
          <section className="issue-preview" aria-labelledby="issue-preview-title">
            <div className="issue-heading">
              <h3 id="issue-preview-title">推荐预览</h3>
              <span key={check.kind} data-ready={!!issue}>{!ref.trim() ? '待填写' : issue ? '可提交' : check.kind === 'bad' ? '检查编号' : '已有记录'}</span>
            </div>
            <div className="issue-draft">
              <div>
                <span>Issue 标题</span>
                {issue ? <code>{issue.searchParams.get('title')}</code> :
                  <p>{paperId ? 'arXiv ' + paperId + ' 已有记录，暂不生成推荐。' : '填写有效编号后自动生成'}</p>}
              </div>
              <div>
                <span>正文</span>
                {note.trim() ? <p className="issue-text">{note.trim()}</p> :
                  <p>可以写下定理编号、适用条件，或一组便于验证的参数。</p>}
              </div>
            </div>
            <p>点击提交按钮会打开 GitHub 草稿，在那里确认后才会发布。</p>
          </section>
          <h3 className="mb-4 text-base font-semibold">最近的推荐</h3>
          {loading && !data.proposals ? (
            <Skeleton rows={4} />
          ) : recent.length ? (
            <ul className="divide-y divide-line border-y border-line">
              {recent.map((p, i) => {
                const st = STATUS_LABEL[str(p.status)] || { label: str(p.status), tone: 'neutral' as const }
                return (
                  <li key={p.id + i} className="grid gap-2 py-4 md:grid-cols-[9rem_1fr_auto] md:items-baseline md:gap-6">
                    <Tag tag={st} className="justify-self-start" />
                    <div className="min-w-0">
                      <a className="link-quiet text-base text-ink" href={arxivUrl(p.id)} target="_blank" rel="noreferrer">
                        <span className="num text-dim">{p.id}</span> {str(p.title)}
                      </a>
                      {(p.claim || p.why) && (
                        <p className="mt-1 text-sm leading-6 text-dim">{p.status === 'accepted' ? p.claim : p.why}</p>
                      )}
                    </div>
                    <div className="text-xs text-dim md:text-right">
                      {p.user && <Link className="link-quiet" to={userPath(str(p.user))}>{p.user}</Link>}
                      {' · '}
                      {p.issue ? (
                        <a className="link-quiet" href={issueUrl(p.issue)} target="_blank" rel="noreferrer">
                          {relTime(p.decided_at || p.at)}
                        </a>
                      ) : relTime(p.decided_at || p.at)}
                    </div>
                  </li>
                )
              })}
            </ul>
          ) : (
            <p className="text-sm text-dim">还没有新的推荐。</p>
          )}
        </div>
      </div>
    </section>
  )
}
