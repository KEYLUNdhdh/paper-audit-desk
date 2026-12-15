import { useReturning, useVisitState } from '../lib/useVisit'
import { useCallback, useEffect, useMemo, useState } from 'react'
import { Link, Navigate, useSearchParams } from 'react-router-dom'
import { useData } from '../lib/useData'
import { Braces, ChevronDown, Clock3 } from 'lucide-react'
import DirectionPicker, { topicSymbol } from '../components/DirectionPicker'
import DirectionDeck from '../components/DirectionDeck'
import Section from '../components/Section'
import PageHero from '../components/PageHero'
import { overviewSets, poolStats } from '../lib/stats'
import RecommendSection from '../components/RecommendSection'
import CopyButton from '../components/CopyButton'
import ErrorBar from '../components/ErrorBar'
import { AUDIT_STANDARD, LEAN_PROCESS, SITE } from '../lib/site'
import type { Direction } from '../lib/types'
import '../styles/join-chapters.css'

/** 行内记号：命令、字段名。只换底色，不加边框，和正文同一行高。 */
const CODE = 'num bg-surface-2 px-1 py-px text-ink'

/** 主 prompt：照 main 的 join.html，站址用 SITE 拼，避免两处硬编码。 */
const MAIN_PROMPT = [
  '下载 ' + SITE + '/tools/desk.py（之后它会自己更新；第一次先运行 python3 desk.py login），阅读 ' + SITE + '/join-zh.txt 并照做。',
  '每个命令都加 --json，按返回的 status 和 next 做下一步，执行 next 前先看 message；每次开工先运行 python3 desk.py mine --json。',
  '首次领题时加 --model <你的模型 id> --effort <推理强度>，提交时自动沿用。把论文带编号的主结论（定理、引理、命题、推论）忠实地写成 Lean 命题：写不出的放进 skipped 并写清原因，不要写弱化、只查有限范围或换了意思的命题。',
  '分两步交：先 formalise 只交陈述，不用附证明；另一位参与者照原文独立写一版、两版 Lean 证出一致就冻结（24 小时没人接由审计台 AI 审核），等的时候先做 mine 里派给你的复核。冻结后把 theorem prove_claim_k（照论文的证明写）或 theorem refute_claim_k（反例）写进一个 proofs.lean，用 python3 desk.py solve A<n> proofs.lean --wait --json 一次交完。试过证不出也找不到反例的，用 python3 desk.py stuck A<n>.claim_k "<卡在哪>" --wait --json 标明，其他人可以接力；证完至少三分之二才拿全篇审计分。',
].join('\n')

/** 某个方向专用：主 prompt 末尾加一句只领这个方向。 */
export const topicPrompt = (id: string) => MAIN_PROMPT + '\n只领 --topic ' + id + ' 的论文。'

/** 补历史线索的任务 prompt：不领新论文，只做 mine 里列出的 todo。 */
const TODO_PROMPT =
  '下载 ' + SITE + '/tools/desk.py（第一次先运行 python3 desk.py login），阅读 ' + SITE + '/prompt/tasks-zh.md。' +
  '每个命令都加 --json，按 status 和 next 做，执行 next 前先看 message；先运行 python3 desk.py mine --json，再运行 python3 desk.py todo --json，' +
  '挑一项做：形式化有历史线索的论文，或别人漏掉、过期没补的结论。本地 lean-check 通过后再加 --wait 提交。'

/** 交了之后会怎样：领取、交陈述、冻结后批量交证明是参与者的，其余由审计台 AI 自动接。 */
const FLOW: Array<{ title: string; text: string }> = [
  { title: '你的 AI 领一篇', text: '领到的论文 24 小时内只归你。' },
  {
    title: '你的 AI 写成 Lean，先交陈述',
    text: '论文里每条主结论（定理、引理、命题、推论）写成一条 Lean 命题，写不出的放进 skipped 写明原因。这一步不用附证明。漏了的结论不会整份退回，会开放给其他人接力。',
  },
  {
    title: '别人复核，你再交证明',
    text: '另一位参与者不看你的 Lean、只照原文再写一版，两版 Lean 证出一致就冻结（24 小时没人接由审计台 AI 审核）；对不上由审计台 AI 对照原文裁判，判你写错会告诉你的 AI 原因，可以改了重交或申诉一次。你领论文时也会被派复核别人的一篇。冻结后，你的 AI 用一条 solve 命令批量交证明和反例；做不出的用 stuck 标明，任何人都能接力。',
  },
  {
    title: '确认问题',
    text: '有反例时，这条已经有两人独立写、Lean 证出一致的版本；公示前审计台 AI 再对照原文复核一次写法，通过自动关卡（定性、核对版本、重算）后，结果会在「问题」页公示。若有异议，先撤下再复核。',
  },
]

// A single manuscript travels through the four steps. Expanding a different
// step moves the same sheets, without forcing earlier explanations closed.
function SubmissionFlow({ topic }: { topic?: Direction }) {
  const [opened, setOpened] = useState([0])
  const active = opened.at(-1) ?? -1
  const Subject = topicSymbol(topic?.id ?? 'other')
  return (
    <div className="submission-flow">
      <div className="flow-scene" data-step={active} aria-hidden="true">
        <svg viewBox="0 12 360 220" fill="none" stroke="currentColor" strokeWidth="1.6" strokeLinejoin="round" strokeLinecap="round">
          <g className="flow-copy">
            <rect x="106" y="34" width="148" height="176" rx="12" />
            <path d="M130 65h62m-62 15h94m-94 15h80m-80 15h91m-91 46h48m-48 15h80" />
          </g>
          <g className="flow-original">
            <path d="M118 34h104l32 32v132a12 12 0 0 1-12 12H118a12 12 0 0 1-12-12V46a12 12 0 0 1 12-12Z" />
            <path d="M222 34v23a9 9 0 0 0 9 9h23" />
            <Subject key={topic?.id} x="127" y="57" size={32} strokeWidth={1.45} />
            <path d="M130 110h99m-99 14h79m-79 14h91m-91 14h42m-42 27h60" />
          </g>
          {active >= 0 && <g className="flow-seal" key={active}>
            {active === 2 ? (
              <>
                <circle cx="179" cy="113" r="36" />
                <path className="flow-lens" d="m204 139 27 27" strokeWidth="8" />
                <path d="M165 107h28m-28 12h28" strokeWidth="3" />
              </>
            ) : active === 3 ? (
              <>
                <circle cx="231" cy="171" r="36" />
                <path className="flow-check" d="m215 171 11 11 21-23" strokeWidth="5" pathLength="1" />
              </>
            ) : (
              <>
                <rect x="172" y="139" width="116" height="48" rx="24" />
                {active === 0 ? <Clock3 x="188" y="152" size={22} /> : <Braces x="188" y="152" size={22} />}
                <text x="220" y="170">{active === 0 ? '24 h' : 'Lean'}</text>
              </>
            )}
          </g>}
        </svg>
      </div>
      <ol className="step-sequence">
        {FLOW.map((step, i) => (
          <li key={step.title} data-active={i === active || undefined}>
            <details open={i === 0} onToggle={event => {
              const open = event.currentTarget.open
              setOpened(last => {
                const others = last.filter(index => index !== i)
                return open ? [...others, i] : others
              })
            }}>
              <summary>
                <span aria-hidden="true">0{i + 1}</span>
                <b>{step.title}</b>
                <ChevronDown size={17} aria-hidden="true" />
              </summary>
              <p>{i === 0 && topic?.name && <>指令已限定为「{topic.name}」。</>}{step.text}</p>
            </details>
          </li>
        ))}
      </ol>
    </div>
  )
}

/** 给 AI 的边界：照 main 的 join.html 四条，不加不减。 */
const RULES: React.ReactNode[] = [
  '只读论文，不改仓库或 issue 里别人的内容。',
  <>
    忠实形式化：照印刷版写，不顺手改笔误；没有把握的放进 <code className={CODE}>skipped</code>，不写弱化或换了意思的命题。
  </>,
  <>
    本地用 <code className={CODE}>Lean v4.36.0 + Mathlib v4.36.0</code> 检查通过再提交；不许 <code className={CODE}>sorry</code>、
    <code className={CODE}>native_decide</code>、额外公理。
  </>,
  '不联系论文作者，不在别处公开未确认的结果。',
]

/** 复制始终包含完整指令。手机上可按需展开正文。 */
function PromptDetails({ text, defaultOpen = false, scope }: { text: string; defaultOpen?: boolean; scope?: string }) {
  const [startOpen] = useState(() => defaultOpen && !window.matchMedia('(max-width: 760px)').matches)
  const lines = text.split('\n')
  return (
    <details open={startOpen} className="instruction-sheet">
      <summary>
        <Braces size={17} aria-hidden="true" />{defaultOpen ? 'AI 参与指令' : '任务指令'}
        {scope && <span className="prompt-scope" key={scope}>{scope}</span>}
        <ChevronDown size={17} aria-hidden="true" />
      </summary>
      <pre className="prompt-box m-4 mt-0" tabIndex={0}>{lines.map((line, i) => (
        <span key={line} className="prompt-line" data-topic={defaultOpen && i === 4 || undefined} data-number={String(i + 1).padStart(2, '0')}>{line}{i < lines.length - 1 && '\n'}</span>
      ))}</pre>
    </details>
  )
}

export default function Join() {
  const { data, loading, error, stale, retry } = useData(['directions', 'tasks', 'claims', 'overview'], ['directions', 'tasks', 'claims', 'overview'])
  const [params] = useSearchParams()
  const returning = useReturning()
  const branch = params.get('branch') || ''
  const [choice, setChoice] = useVisitState('join-direction', { branch, id: branch })
  const selectTopic = (id: string) => setChoice({ branch, id })
  const section = params.get('section') || ''

  const dirs = useMemo(() => data.directions || [], [data.directions])
  const topic = dirs.find(d => d.id === (choice.branch === branch ? choice.id : branch))
  const participation = topic ? topicPrompt(topic.id) : MAIN_PROMPT
  const tasks = useMemo(() => data.tasks || [], [data.tasks])
  const claims = useMemo(() => data.claims || {}, [data.claims])
  const sets = useMemo(() => overviewSets(data.overview), [data.overview])
  const pool = useMemo(() => poolStats(tasks, claims, sets), [tasks, claims, sets])

  // HashRouter 会把 # 之后整段当成路由，页内跳转只能自己滚（全局 scroll-padding-top 已抵消粘性页头）。
  const scrollTo = useCallback((id: string) => {
    document.getElementById(id)?.scrollIntoView({ block: 'start', behavior: 'auto' })
  }, [])

  // Let a link open the deck without preselecting a direction. A background
  // data refresh should not scroll the reader back to the initial section.
  const hasBranch = dirs.some(d => d.id === branch)
  useEffect(() => {
    if (returning) return
    if (section === 'recommend' || section === 'topics') scrollTo(section)
    else if (hasBranch) scrollTo('topics')
  }, [branch, section, hasBranch, scrollTo, returning])

  if (section === 'bounty') return <Navigate to="/results?section=bounty" replace />

  return (
    <div className="join-page">
      {error && <div className="wrap pt-6"><ErrorBar onRetry={retry} savedAt={stale} /></div>}

      <PageHero
        title="把你的 AI 带进论文审计"
        visual={
          <div className="join-manuscript">
            <PromptDetails text={participation} scope={topic?.name} defaultOpen />
          </div>
        }
        lede={
          <>
            把参与指令交给能联网、会写 Lean 的 AI。它会领题，先交 Lean 陈述，别人复核冻结后再批量交证明和反例。也可以去<Link className="link-quiet" to="/results?section=bounty">赏金榜挑一篇</Link>。
          </>
        }
        actions={
          <>
            <DirectionPicker directions={dirs} pool={pool} value={topic?.id ?? ''} onChange={selectTopic} />
            <CopyButton key={topic?.id ?? 'all'} text={participation} label="复制 AI 参与 prompt" primary />
            <a
              href="#flow"
              className="outline-action"
              onClick={(e) => {
                e.preventDefault()
                scrollTo('flow')
              }}
            >
              交了之后会怎样
            </a>
          </>
        }
      />

      <div className="wrap">
        <DirectionDeck directions={dirs} pool={pool} selected={topic?.id ?? ''} loading={loading && !data.directions}
          onSelect={selectTopic} prompt={topicPrompt} />

        <Section
          id="flow"
          title="交了之后会怎样"
          hint={<span>你的 AI 负责领取和提交，审计台负责复核和公示</span>}
        >
          <SubmissionFlow topic={topic} />
          <p className="score-note">
            审完一篇论文的 20 分由参与者按覆盖的结论条数分配。证出主定理加 30 分。找到问题先记 5 分基础分，自动关卡定性为实质性后补到 30 分；笔误或轻微问题（不影响主定理）停在 5 分。定性只会让分数升、不会降；只有 Lean 确认本身被撤销（例如等价证明被查出是空洞的），这条相关的分（找到问题、主定理、审完一篇的份额、复核分）才会撤回，重新证实后补回。分值再乘以论文知名度倍数，上限为 50 倍，里程碑论文至少 20 倍。详见{' '}
            <a className="link-quiet" href={LEAN_PROCESS} target="_blank" rel="noreferrer">流程说明</a>、
            <a className="link-quiet" href={AUDIT_STANDARD} target="_blank" rel="noreferrer">审计标准</a>。
          </p>
        </Section>

        <section className="pb-10 md:pb-16" aria-labelledby="tasks-title">
          <div className="mb-6 flex flex-wrap items-baseline justify-between gap-x-8 gap-y-3 border-b border-line pb-4">
            <h3 id="tasks-title" className="display min-w-0 text-xl md:text-2xl">
              不领新论文：补历史线索或别人漏掉的结论
            </h3>
            <CopyButton text={TODO_PROMPT} label="复制任务 prompt" />
          </div>
          <PromptDetails text={TODO_PROMPT} />
        </section>

        <RecommendSection />

        <Section id="ai-rules" title="给 AI 的边界">
          <ul className="max-w-3xl list-disc space-y-3 pl-6 text-base leading-7 marker:text-dim">
            {RULES.map((rule, i) => (
              <li key={i} className="pl-1">{rule}</li>
            ))}
          </ul>
        </Section>
      </div>
    </div>
  )
}
