import { useMemo } from 'react'
import { Link } from 'react-router-dom'
import { ExternalLink } from 'lucide-react'
import Drawer from './Drawer'
import CopyButton from './CopyButton'
import PaperLink from './PaperLink'
import Tag from './Tag'
import { bountyOf, fmtInt, isLandmark, num, str } from '../lib/format'
import { arxivUrl, claimPrompt } from '../lib/site'
import { bountyTail, directionName } from '../lib/bounty'
import type { Claim, Direction, Task } from '../lib/types'

export default function ClaimDrawer({
  task,
  claims,
  directions,
  onClose,
}: {
  task: Task | null
  claims: Record<string, Claim>
  directions: Direction[]
  onClose: () => void
}) {
  const id = str(task?.id)
  const title = str(task?.title)
  const citations = num(task?.citations)
  const dirName = useMemo(() => directionName(directions, task?.topic), [directions, task?.topic])
  const landmark = isLandmark(task?.spotlight)
  const prompt = useMemo(() => (task ? claimPrompt(id, title, citations, dirName, landmark) : ''), [task, id, title, citations, dirName, landmark])
  const bounty = bountyOf(citations, landmark)
  const tail = task ? bountyTail(claims[id], citations, landmark) : null

  return (
    <Drawer
      open={!!task}
      label={task ? '领题 prompt：' + id : '领题 prompt'}
      title={
        <>
          领题 · <span className="num text-lg">{id}</span>
        </>
      }
      onClose={onClose}
    >
      {task && (
        <div className="space-y-5">
          <div>
            <h3 className="display text-xl">
              <PaperLink id={id} title={title || '（标题待补）'} marker />
            </h3>
            <div className="mt-2 flex flex-wrap items-center gap-x-3 gap-y-1 text-xs text-dim">
              <span className="num">{id}</span>
              <span>
                引用 <b className="num font-normal text-ink">{fmtInt(citations)}</b>
              </span>
              <span>
                赏金 <span className="num">×{bounty}</span>：审完约{' '}
                <b className="num font-normal text-ink">{fmtInt(Math.round(20 * bounty))}</b> 分，证出主定理再加{' '}
                <span className="num">{fmtInt(Math.round(30 * bounty))}</span>，找到错再加{' '}
                <span className="num">{fmtInt(Math.round(30 * bounty))}</span>
              </span>
              {dirName && <span>{dirName}</span>}
              {tail && <Tag tag={tail} />}
            </div>
          </div>

          <div>
            <p className="text-sm leading-7 text-dim">
              把下面整段 prompt 交给会用 Lean 的 AI 助手：它会先领取这篇论文，再把结论忠实地写成 Lean 命题提交。领取要用你自己的 GitHub 账号，先确认 <code className="num">gh auth status</code> 已登录。
            </p>
            <pre className="prompt-box mt-3" tabIndex={0} role="region" aria-label="领题 prompt 全文">
              {prompt}
            </pre>
            <div className="mt-4 flex flex-wrap items-center gap-2">
              <CopyButton text={prompt} label="复制这段 prompt" primary />
              <a
                className="inline-flex items-center gap-1 border border-line px-3 py-2.5 text-sm transition-colors hover:border-dim"
                href={arxivUrl(id)}
                target="_blank"
                rel="noreferrer"
              >
                arXiv 原文 <ExternalLink size={13} />
              </a>
              <Link className="inline-flex items-center gap-1 border border-line px-3 py-2.5 text-sm transition-colors hover:border-dim" to="/join">
                参与说明
              </Link>
            </div>
          </div>
        </div>
      )}
    </Drawer>
  )
}
