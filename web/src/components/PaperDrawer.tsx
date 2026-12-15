import { readContent } from '../lib/content'
import { useFileVersion } from '../lib/live'
import { useEffect, useMemo, useState } from 'react'
import { ExternalLink, FileText } from 'lucide-react'
import { Link } from 'react-router-dom'
import Drawer from './Drawer'
import Tag from './Tag'
import MathText from './MathText'
import PaperLink from './PaperLink'
import PubMark from './PubMark'
import { renderMarkdown } from '../lib/markdown'
import { num, str } from '../lib/format'
import { paperTag } from '../lib/desk'
import { overviewSets } from '../lib/stats'
import { arxivUrl, issueUrl as issuePage } from '../lib/site'
import type { Claim, Overview, Paper, Submission, Task } from '../lib/types'

export interface PaperDrawerData {
  papers: Paper[]
  tasks: Task[]
  claims: Record<string, Claim>
  submissions: Submission[]
  /** overview.json：判断已审、已有归属，和赏金榜同一口径（stats.poolState）。 */
  overview?: Overview | null
}

const SUB_STATUS: Record<string, string> = {
  accepted: '已通过',
  needs_check: '等交叉复核',
  rejected: '已退回',
}

export default function PaperDrawer({
  id,
  data,
  onClose,
}: {
  id: string | null
  data: PaperDrawerData
  onClose: () => void
}) {
  const paper = useMemo(() => (id ? data.papers.find((p) => p.id === id) : undefined), [id, data.papers])
  const task = useMemo(() => (id ? data.tasks.find((t) => t.id === id) : undefined), [id, data.tasks])
  const subs = useMemo(
    () => (id ? data.submissions.filter((s) => s.paper === id).sort((a, b) => Date.parse(str(b.at)) - Date.parse(str(a.at))) : []),
    [id, data.submissions],
  )
  const known = !!paper || !!task || subs.length > 0
  const reportVersion = useFileVersion(id ? ['reports/' + id + '.md'] : [])
  const [report, setReport] = useState<{ loading: boolean; error: boolean; html: string }>({ loading: false, error: false, html: '' })

  useEffect(() => {
    if (!id || !known) return
    const ctrl = new AbortController()
    setReport({ loading: true, error: false, html: '' })
    readContent(`${import.meta.env.BASE_URL}reports/${encodeURIComponent(id)}.md`, { cache: 'no-cache', signal: ctrl.signal })
      .then(async (res) => {
        if (!res.ok) return ''
        return await res.text()
      })
      .then((md) => setReport({ loading: false, error: false, html: md ? renderMarkdown(md) : '' }))
      .catch((e) => {
        if ((e as Error).name === 'AbortError') return
        setReport({ loading: false, error: true, html: '' })
      })
    return () => ctrl.abort()
  }, [id, known, reportVersion])

  const title = paper?.title || task?.title || ''
  const sets = useMemo(() => overviewSets(data.overview), [data.overview])
  const tag = id ? paperTag(task, data.claims, sets.audited, sets.ownedUnreviewed, id) : null

  return (
    <Drawer
      open={!!id}
      label={known ? str(title) || str(id) : '论文详情'}
      title="论文详情"
      onClose={onClose}
    >
      {!id ? null : !known ? (
        <div className="py-8 text-center">
          <p className="text-sm text-dim">没有找到 {id} 的记录。</p>
          <Link className="mt-4 inline-block border border-line px-4 py-2 text-sm" to="/results">返回论文页</Link>
        </div>
      ) : (
        <div className="space-y-5">
          <div>
            <div className="flex flex-wrap items-center gap-3 text-xs text-dim">
              <span className="num">{id}</span>
              {task?.year && <span className="num">{str(task.year)}</span>}
              {task?.field && <span>{str(task.field)}</span>}
              {paper?.citations != null || task?.citations != null ? <span>引用 {str(paper?.citations ?? task?.citations)}</span> : null}
              {tag && <Tag tag={tag} />}
            </div>
            <h3 className="display mt-2 text-2xl">
              <PaperLink id={id} title={title} marker />
              <PubMark info={paper?.preprint != null ? paper : task} full />
            </h3>
            {task?.why && <p className="mt-2 text-sm leading-7 text-dim"><MathText text={task.why} /></p>}
            {paper && (
              <p className="mt-2 text-xs text-dim">
                命题 {num(paper.statements)} 条 · Lean 证明 {num(paper.proved)} · 证伪 {num(paper.disproved)}
                {num(paper.ours) > 0 && <> · 我们写错 {num(paper.ours)}（已剔除）</>}
              </p>
            )}
          </div>

          <div className="flex flex-wrap gap-2">
            <a className="inline-flex items-center gap-1 border border-line px-3 py-2 text-sm" href={arxivUrl(id)} target="_blank" rel="noreferrer">
              arXiv 原文 <ExternalLink size={13} />
            </a>
            {paper && (
              <Link className="inline-flex items-center gap-1 border border-line px-3 py-2 text-sm" to="/join">去加入页形式化</Link>
            )}
            {subs.map((s) => (
              <a key={s.issue} className="inline-flex items-center gap-1 border border-line px-3 py-2 text-xs text-dim" href={issuePage(s.issue || '')} target="_blank" rel="noreferrer">
                issue #{str(s.issue)} <ExternalLink size={12} />
              </a>
            ))}
          </div>

          {paper && (
            <section>
              <h4 className="mb-2 flex items-center gap-2 border-b border-line pb-2 font-serif text-base font-black">
                <FileText size={15} /> 审计报告
              </h4>
              {report.loading ? (
                <p className="text-sm text-dim">正在加载审计报告…</p>
              ) : report.error ? (
                <p className="text-sm text-vermilion">报告加载失败。</p>
              ) : report.html ? (
                <div className="prose-desk [&>h1:first-child]:hidden" dangerouslySetInnerHTML={{ __html: report.html }} />
              ) : (
                <p className="text-sm text-dim">暂无报告。</p>
              )}
            </section>
          )}

          {subs.length > 0 && (
            <section>
              <h4 className="mb-2 border-b border-line pb-2 font-serif text-base font-black">参与者审计记录 · {subs.length} 份</h4>
              <div className="space-y-2">
                {subs.map((s) => (
                  <details key={s.issue + '-' + s.user} className="border border-line">
                    <summary className="flex cursor-pointer list-none flex-wrap items-center gap-x-3 gap-y-1 px-3 py-2 text-xs text-dim">
                      <span>@{str(s.user)}</span>
                      <span>{SUB_STATUS[str(s.status)] || str(s.status)}</span>
                      <span>{str(s.n ?? (s.claims || []).length)} 条结论 · fail {str(s.fails ?? 0)}</span>
                      {(s.confirmed || []).length > 0 && <span className="text-amber">· 与他人一致判 fail {(s.confirmed || []).length} 条（待核实）</span>}
                      <span className="ml-auto num">#{str(s.issue)}</span>
                    </summary>
                    <div className="border-t border-line px-3 py-2">
                      <p className="text-xs leading-6 text-dim">{str(s.summary)}</p>
                      {(s.claims || []).length > 0 && (
                        <table className="mt-2 w-full border-collapse text-xs">
                          <thead><tr className="text-left text-dim"><th className="border-b border-line py-1 pr-3">结论</th><th className="border-b border-line py-1 pr-3">判断</th><th className="border-b border-line py-1 pr-3">严重程度</th><th className="border-b border-line py-1">复跑</th></tr></thead>
                          <tbody>
                            {(s.claims || []).map((c, i) => (
                              <tr key={i}>
                                <td className="border-b border-line py-1 pr-3">{str(c.label)}</td>
                                <td className="border-b border-line py-1 pr-3">{str(c.status)}</td>
                                <td className="border-b border-line py-1 pr-3">{str(c.severity)}</td>
                                <td className="border-b border-line py-1">{c.agrees === false || c.agrees === 'False' ? '不一致' : c.agrees ? '一致' : ''}</td>
                              </tr>
                            ))}
                          </tbody>
                        </table>
                      )}
                    </div>
                  </details>
                ))}
              </div>
            </section>
          )}
        </div>
      )}
    </Drawer>
  )
}
