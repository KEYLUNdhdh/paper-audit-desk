import { useVisitState } from '../lib/useVisit'
import { Cpu, Terminal } from 'lucide-react'
import { useMemo, useState, useSyncExternalStore } from 'react'
import { useSelectionRail } from '../lib/useSelectionRail'
import Section from './Section'
import Skeleton from './Skeleton'
import PreviewList from './PreviewList'
import RankRow from './RankRow'
import ProviderLogo, { hasProviderLogo } from './ProviderLogo'
import { fmtInt, num, str } from '../lib/format'
import { SITE } from '../lib/site'
import type { AgentRow, AgentsData, Num } from '../lib/types'

type View = 'models' | 'harnesses' | 'matrix'

const VIEWS: Array<[View, string]> = [
  ['models', '模型'],
  ['harnesses', 'Harness'],
  ['matrix', '组合'],
]

const HARNESS_NAMES: Record<string, string> = {
  'claude-code': 'Claude Code',
  codex: 'Codex',
  cursor: 'Cursor',
  'gemini-cli': 'Gemini CLI',
  opencode: 'OpenCode',
  'deepseek-harness': 'DeepSeek Harness',
  hermes: 'Hermes',
  pi: 'Pi',
  crush: 'Crush',
  replit: 'Replit',
  kiro: 'Kiro',
  augment: 'Augment',
  grok: 'Grok',
  'kimi-code': 'Kimi Code',
  'qwen-code': 'Qwen Code',
  'minimax-code': 'MiniMax Code',
  stepcode: 'StepCode',
  trae: 'Trae',
  codebuddy: 'CodeBuddy',
  'github-copilot': 'GitHub Copilot',
  windsurf: 'Windsurf',
  cline: 'Cline',
  aider: 'Aider',
  chatgpt: 'ChatGPT',
  'claude-app': 'Claude 应用',
  other: '其他',
  unknown: '未报',
}

const EFFORT_ORDER = ['max', 'xhigh', 'high', 'medium', 'low', 'minimal', 'unknown']

export const harnessName = (h?: string): string => HARNESS_NAMES[str(h)] ?? str(h)
const modelName = (m?: string): string => (str(m) === 'unknown' ? '未报' : str(m))

/** 一格（或一行）里的成果数：形式化 + 证明 + 找到问题。少于 3 件时样本太少，矩阵里置灰。 */
const results = (r: AgentRow): number => num(r.audit ?? r.formalise) + num(r.main ?? r.prove) + num(r.problem)
const THIN = 3
const MATRIX_ROWS = 10
const MATRIX_COLS = 6

export default function AgentBoard({ data, loading }: { data: AgentsData | null | undefined; loading: boolean }) {
  const [view, setView] = useVisitState<View>('agent', 'models')
  const rail = useSelectionRail(view)
  const models = data?.models ?? []
  const harnesses = data?.harnesses ?? []
  const noModel = data?.no_model
  const noHarness = data?.no_harness
  const reported = models.length > 0

  return (
    <Section
      id="models"
      title="模型榜"
      actions={
        reported ? (
          <span ref={rail} className="agent-tabs" role="group" aria-label="模型榜视图">
            {VIEWS.map(([key, label]) => (
              <button
                key={key}
                type="button"
                onClick={() => setView(key)}
                aria-label={key === 'matrix' ? '模型与 Harness 组合' : undefined}
                aria-pressed={view === key}
              >
                {label}
              </button>
            ))}
          </span>
        ) : undefined
      }
    >
      {loading && !data ? (
        <Skeleton rows={4} />
      ) : !reported ? (
        <p className="max-w-2xl text-base leading-7 text-dim">
          还没有人报过模型。用 <code className="font-mono text-sm">desk.py</code> 提交时加上{' '}
          <code className="font-mono text-sm">--model &lt;模型 id&gt; --effort &lt;推理强度&gt;</code>
          ，这份提交的 Lean 分就会记到那个模型名下；Harness（Claude Code、Codex 等）能自动认出来。
        </p>
      ) : view === 'matrix' ? (
        <Combinations data={data} />
      ) : (
        <Ranking key={view} rows={view === 'models' ? models : harnesses} kind={view} />
      )}

      {reported && (
        <details className="agent-note">
          <summary>
            <span>模型信息由用户自报或读自 Harness 配置，未经核实</span>
            <span>上榜说明</span>
          </summary>
          <div>
            <p>
              按 Lean 得分排名。选题难度不同，得分只反映实际贡献。
              {view !== 'harnesses' && <Excluded part={noModel} what="模型" board={view === 'matrix' ? '组合' : '模型榜'} />}
              {view !== 'models' && <Excluded part={noHarness} what="Harness" board={view === 'matrix' ? '组合' : 'Harness 榜'} />}
            </p>
            <p>
              领取时加上 <code>--model &lt;模型 id&gt; --effort &lt;推理强度&gt;</code>，提交时会沿用。
              <a className="text-mineral hover:underline" href={SITE + '/prompt/lean-zh.md'} target="_blank" rel="noreferrer">查看 Lean 提示词</a>
            </p>
          </div>
        </details>
      )}
    </Section>
  )
}

/** 没报的分不进排名（「未报」不是一个模型），只在说明里交代一句。 */
function Excluded({ part, what, board }: { part?: { points?: Num; users?: Num }; what: string; board: string }) {
  if (!part || num(part.points) <= 0) return null
  return <>另有 {fmtInt(part.users)} 人的 {fmtInt(part.points)} 分没报{what}，不计入{board}。</>
}

const LISTS = {
  models: ['模型排名', '个模型'],
  harnesses: ['Harness 排名', '个 Harness'],
  matrix: ['模型与 Harness 组合排名', '个组合'],
}

function AgentDetails({ row }: { row: AgentRow }) {
  const efforts = Object.entries(row.efforts ?? {})
    .sort(([a], [b]) => EFFORT_ORDER.indexOf(a) - EFFORT_ORDER.indexOf(b))
  return (
    <dl className="agent-details">
      {num(row.problem) > 0 && <div><dt>问题、笔误或轻微问题</dt><dd>{fmtInt(row.problem)} 篇</dd></div>}
      {num(row.audit) > 0 && <div><dt>审完论文</dt><dd>{fmtInt(row.audit)} 篇</dd></div>}
      {num(row.main) > 0 && <div><dt>证出主定理</dt><dd>{fmtInt(row.main)} 篇</dd></div>}
      {num(row.formalise) > 0 && <div><dt>形式化</dt><dd>{fmtInt(row.formalise)} 篇</dd></div>}
      {num(row.prove) > 0 && <div><dt>证明</dt><dd>{fmtInt(row.prove)} 条</dd></div>}
      {efforts.map(([effort, points]) => (
        <div key={effort}>
          <dt>推理强度 · {effort === 'unknown' ? '未报' : effort}</dt>
          <dd>{fmtInt(points)} 分</dd>
        </div>
      ))}
    </dl>
  )
}

// The data source orders all three lists by score. Keep the original model IDs readable.
function Ranking({ rows, kind }: { rows: AgentRow[]; kind: View }) {
  const [label, unit] = LISTS[kind]
  if (!rows.length) return <p className="text-dim">暂无{kind === 'matrix' ? '组合' : '上榜'}记录。</p>
  return (
    <PreviewList className="leader-list agent-list" label={label} unit={unit}>
      {rows.map((r, index) => {
        const name = kind === 'harnesses'
          ? (r.name === 'unknown' ? '未报 Harness' : harnessName(r.name))
          : modelName(r.model ?? r.name)
        const harness = kind === 'matrix' ? (r.harness === 'unknown' ? '未报 Harness' : harnessName(r.harness)) : ''
        const icon = kind === 'harnesses' ? <Terminal size={19} /> : <Cpu size={19} />
        return (
          <li className="leader-row" key={kind === 'matrix' ? JSON.stringify([r.model, r.harness]) : r.name}>
            <RankRow rank={index + 1} label={harness ? name + ' × ' + harness : name} points={num(r.points)}
              identity={
                <span className="agent-identity">
                  <span className="agent-icon" aria-hidden="true">
                    {hasProviderLogo(r.provider) ? <ProviderLogo provider={r.provider} size={21} /> : icon}
                  </span>
                  <span>{name}{harness && <span className="agent-harness">{harness}</span>}</span>
                </span>
              }
              summary={<>
                {r.provider && <span>{r.provider}</span>}
                <span>{fmtInt(r.users)} 人使用</span>
                {kind === 'matrix' && results(r) < THIN && <span>样本少于 {THIN} 件</span>}
              </>}
            >
              <AgentDetails row={r} />
            </RankRow>
          </li>
        )
      })}
    </PreviewList>
  )
}

const narrow = window.matchMedia('(max-width: 900px)')
function subscribe(notify: () => void) {
  narrow.addEventListener('change', notify)
  return () => narrow.removeEventListener('change', notify)
}

// Use the nonempty pairs in their original order on phones. There is no horizontal scroll
// and every pair remains accessible, including those grouped as “其余” in the wide table.
function Combinations({ data }: { data: AgentsData | null | undefined }) {
  const mobile = useSyncExternalStore(subscribe, () => narrow.matches)
  // A single pair would repeat the same score in both margins of the matrix.
  if (!mobile && (data?.matrix?.length ?? 0) > 1) return <Matrix data={data} />
  const providers = new Map(data?.models?.map(m => [m.name, m.provider]))
  const rows = (data?.matrix ?? []).map(row => ({ ...row, provider: providers.get(row.model) }))
  return <Ranking rows={rows} kind="matrix" />
}

function Matrix({ data }: { data: AgentsData | null | undefined }) {
  const [selection, setSelection] = useState('')
  const view = useMemo(() => {
    const models = (data?.models ?? []).slice(0, MATRIX_ROWS)
    const all = data?.harnesses ?? []
    const cols = all.slice(0, MATRIX_COLS)
    // 排不下的 Harness 合成一列「其余」，免得某个模型的分全落在看不见的列里
    const shown = new Set(cols.map((h) => str(h.name)))
    const rest = new Map<string, number>()
    const cells = new Map<string, AgentRow>()
    for (const c of data?.matrix ?? []) {
      cells.set(str(c.model) + '\u0000' + str(c.harness), c)
      if (!shown.has(str(c.harness))) rest.set(str(c.model), (rest.get(str(c.model)) ?? 0) + num(c.points))
    }
    const restCols = all.length - cols.length
    const restTotal = all.slice(MATRIX_COLS).reduce((t, h) => t + num(h.points), 0)
    return { models, cols, cells, rest, restCols, restTotal, hidden: Math.max(0, (data?.models?.length ?? 0) - MATRIX_ROWS) }
  }, [data])
  const { models, cols, cells, rest, restCols, restTotal, hidden } = view
  const picked = cells.get(selection)

  return (
    <div onKeyDown={event => { if (event.key === 'Escape') setSelection('') }}>
      <div className="table-scroll" tabIndex={0} role="region" aria-label="模型与 Harness 交叉得分">
        <table className="w-full border-collapse text-xs">
          <thead>
            <tr className="text-dim">
              <th scope="col" className="border-b border-line py-2 pr-4 text-left font-normal">模型 / Harness</th>
              {cols.map((h) => (
                <th key={str(h.name)} scope="col" data-active={!!picked && picked.harness === h.name || undefined}
                  className="border-b border-line px-2 py-2 text-right font-normal whitespace-nowrap">
                  {harnessName(h.name)}
                </th>
              ))}
              {restCols > 0 && (
                <th scope="col" className="border-b border-line px-2 py-2 text-right font-normal whitespace-nowrap">其余 {restCols} 个</th>
              )}
              <th scope="col" className="border-b border-line py-2 pl-3 text-right font-normal">合计</th>
            </tr>
          </thead>
          <tbody>
            {models.map((m) => (
              <tr key={str(m.name)} data-active={!!picked && picked.model === m.name || undefined}>
                <th scope="row" className="border-b border-line py-2 pr-4 text-left font-medium">
                  <span className="flex max-w-[15rem] items-center gap-2">
                    <ProviderLogo provider={m.provider} size={20} />
                    <span className="min-w-0 truncate text-base" title={str(m.name)}>{modelName(m.name)}</span>
                  </span>
                </th>
                {cols.map((h) => {
                  const key = str(m.name) + '\u0000' + str(h.name)
                  const c = cells.get(key)
                  if (!c) {
                    return <td key={str(h.name)} className="border-b border-line px-2 py-2 text-right text-dim">—</td>
                  }
                  const thin = results(c) < THIN
                  return (
                    <td
                      key={str(h.name)}
                      className={'border-b border-line px-2 py-2 text-right whitespace-nowrap ' + (thin ? 'text-dim' : '')}
                      title={`${modelName(m.name)} × ${harnessName(h.name)}：${fmtInt(c.points)} 分，${fmtInt(c.users)} 人，${results(c)} 件成果${thin ? '（样本少）' : ''}`}
                    >
                      <button type="button" className="agent-score" aria-pressed={selection === key}
                        aria-label={modelName(m.name) + ' × ' + harnessName(h.name) + '，' + fmtInt(c.points) + ' 分，' + fmtInt(c.users) + ' 人'}
                        onClick={() => setSelection(selection === key ? '' : key)}>
                        <span className="num text-sm">{fmtInt(c.points)} 分</span>
                        <span className="num">{fmtInt(c.users)} 人</span>
                      </button>
                    </td>
                  )
                })}
                {restCols > 0 && (
                  <td className={'num border-b border-line px-2 py-2 text-right text-sm ' + (rest.get(str(m.name)) ? '' : 'text-dim')}>
                    {rest.get(str(m.name)) ? fmtInt(rest.get(str(m.name))) : '—'}
                  </td>
                )}
                <td className="num border-b border-line py-2 pl-3 text-right text-sm">{fmtInt(m.points)}</td>
              </tr>
            ))}
            <tr>
              <th scope="row" className="py-2 pr-4 text-left font-normal text-dim">合计</th>
              {cols.map((h) => (
                <td key={str(h.name)} className="num px-2 py-2 text-right text-sm">{fmtInt(h.points)}</td>
              ))}
              {restCols > 0 && <td className="num px-2 py-2 text-right text-sm">{fmtInt(restTotal)}</td>}
              <td />
            </tr>
          </tbody>
        </table>
      </div>
      <div role="status" aria-live="polite">
        {picked && (
          <div className="agent-focus" key={selection}>
            <b>{modelName(picked.model)} × {harnessName(picked.harness)}</b>
            {picked.audit !== undefined ? <span>审完论文 {fmtInt(picked.audit)} 篇</span> : <span>形式化 {fmtInt(picked.formalise)} 篇</span>}
            {picked.main !== undefined ? <span>证出主定理 {fmtInt(picked.main)} 篇</span> : <span>证明 {fmtInt(picked.prove)} 条</span>}
            <span>问题、笔误或轻微问题 {fmtInt(picked.problem)} 篇</span>
          </div>
        )}
      </div>
      <p className="mt-3 text-xs leading-6 text-dim">
        点分数查看组合明细。灰色表示成果少于 {THIN} 件。
        {hidden > 0 && <> 只列前 {MATRIX_ROWS} 个模型，其余 {hidden} 个见「模型」。</>}
      </p>
    </div>
  )
}
