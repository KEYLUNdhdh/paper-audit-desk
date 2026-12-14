import { useEffect, useMemo, useState } from 'react'
import { Link } from 'react-router-dom'
import { ExternalLink } from 'lucide-react'
import Drawer from './Drawer'
import CopyButton from './CopyButton'
import PaperLink from './PaperLink'
import PreprintMark from './PreprintMark'
import Tag from './Tag'
import { bountyOf, fmtInt, isLandmark, num, str } from '../lib/format'
import { arxivUrl, claimPrompt } from '../lib/site'
import { bountyTail, directionName } from '../lib/bounty'
import type { Claim, Direction, Task } from '../lib/types'

export default function ClaimDrawer({
  task: selected,
  claims,
  directions,
  onClose,
}: {
  task: Task | null
  claims: Record<string, Claim>
  directions: Direction[]
  onClose: () => void
}) {
  // 保持正文至退出动画结束，避免先收成一条空标题栏。
  const [last, setLast] = useState(selected)
  useEffect(() => { if (selected) setLast(selected) }, [selected])
  const task = selected ?? last
  const id = str(task?.id)
  const title = str(task?.title)
  const citations = num(task?.citations)
  const dirName = useMemo(() => directionName(directions, task?.topic), [directions, task?.topic])
  const landmark = isLandmark(task?.spotlight)
  const bounty = bountyOf(citations, landmark)
  const prompt = useMemo(() => (task ? claimPrompt(id, title, citations, dirName, landmark) : ''), [task, id, title, citations, dirName, landmark])
  const tail = task ? bountyTail(claims[id], citations, landmark) : null

  return (
    <Drawer
      open={!!selected}
      onClosed={() => setLast(null)}
      footer={task && <CopyButton text={prompt} label="复制这段 prompt" primary />}
      label={task ? '领题 prompt：' + id : '领题 prompt'}
      title={
        <>
          领题 · <span className="num text-lg">{id}</span>
        </>
      }
      onClose={onClose}
    >
      {task && (
        <div className="claim-sheet space-y-5">
          <div>
            <h3 className="display text-xl">
              <PaperLink id={id} title={title || '（标题待补）'} marker />
              <PreprintMark preprint={task.preprint} />
            </h3>
            <div className="mt-2 flex flex-wrap items-center gap-x-3 gap-y-1 text-xs text-dim">
              <span>
                引用 <b className="num font-normal text-ink">{fmtInt(citations)}</b>
              </span>
              {dirName && <span>{dirName}</span>}
              {tail && <Tag tag={tail} />}
            </div>
          </div>

          <p className="text-sm leading-6 text-dim">
            审完共约 {fmtInt(Math.round(20 * bounty))} 分，按覆盖的结论数分配。
            证出主定理或找到问题，每项另加约 {fmtInt(Math.round(30 * bounty))} 分。
          </p>
          <div>
            <p className="text-sm leading-6 text-dim">
              将指令交给会用 Lean 的 AI。它会用你的 GitHub 账号领题，并提交命题和证明或反例。
            </p>
            <div className="claim-actions">
              <a href={arxivUrl(id)} target="_blank" rel="noreferrer">
                arXiv 原文 <ExternalLink size={13} />
              </a>
              <Link to="/join">参与说明</Link>
            </div>
            <pre className="prompt-box" tabIndex={0} role="region" aria-label="领题 prompt 全文">
              {prompt}
            </pre>
          </div>
        </div>
      )}
    </Drawer>
  )
}
