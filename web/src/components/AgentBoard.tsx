import { useMemo, useState } from 'react'
import Section from './Section'
import Skeleton from './Skeleton'
import ProviderLogo from './ProviderLogo'
import { fmtInt, num, str } from '../lib/format'
import { SITE } from '../lib/site'
import type { AgentRow, AgentsData } from '../lib/types'

type View = 'models' | 'harnesses' | 'matrix'

const VIEWS: Array<[View, string]> = [
  ['models', '模型'],
  ['harnesses', 'Harness'],
  ['matrix', '模型 × Harness'],
]

const HARNESS_NAMES: Record<string, string> = {
  'claude-code': 'Claude Code',
  codex: 'Codex',
  cursor: 'Cursor',
  'gemini-cli': 'Gemini CLI',
  opencode: 'OpenCode',
  'deepseek-harness': 'DeepSeek Harness',
  grok: 'Grok',
  augment: 'Augment',
  kiro: 'Kiro',
  replit: 'Replit',
  crush: 'Crush',
  pi: 'Pi',
  hermes: 'Hermes',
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

/** 一格（或一行）里的成果数：审完 + 主定理 + 找到问题。少于 3 件时样本太少，矩阵里置灰。 */
const results = (r: AgentRow): number => num(r.audit) + num(r.main) + num(r.problem)
const THIN = 3
const MATRIX_ROWS = 10
const MATRIX_COLS = 6

export default function AgentBoard({ data, loading }: { data: AgentsData | null | undefined; loading: boolean }) {
  const [view, setView] = useState<View>('models')
  const models = data?.models ?? []
  const harnesses = data?.harnesses ?? []
  const unreported = data?.unreported
  const reported = models.length > 0

  return (
    <Section
      id="models"
      title="模型榜"
      hint={<span>和贡献榜同一份 Lean 分，按提交时自报的模型和 Harness 汇总</span>}
      actions={
        reported ? (
          <span className="flex flex-wrap gap-2" role="group" aria-label="模型榜视图">
            {VIEWS.map(([key, label]) => (
              <button
                key={key}
                type="button"
                onClick={() => setView(key)}
                aria-pressed={view === key}
                className={
                  'inline-flex h-8 items-center whitespace-nowrap border px-3 text-xs transition-colors ' +
                  (view === key ? 'border-ink bg-ink text-bg' : 'border-line text-dim hover:border-dim hover:text-ink')
                }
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
        <Matrix data={data} />
      ) : (
        <Ranking rows={view === 'models' ? models : harnesses} kind={view} />
      )}

      {reported && (
        <p className="mt-6 max-w-3xl text-xs leading-6 text-dim">
          模型、Harness 和推理强度都是提交者自报的，审计台不验证。用强模型的人往往也挑更难的论文，所以这里看的是各模型实际贡献了多少，
          不是公平的能力评测。
          {unreported && num(unreported.points) > 0 && (
            <>
              {' '}另有 <span className="num text-ink">{fmtInt(unreported.points)}</span> 分（{fmtInt(unreported.users)} 人）的提交没有报模型，不在榜上。
            </>
          )}{' '}
          提交时加 <code className="font-mono">--model &lt;模型 id&gt; --effort &lt;推理强度&gt;</code> 进榜，见{' '}
          <a className="text-mineral hover:underline" href={SITE + '/prompt/lean-zh.md'} target="_blank" rel="noreferrer">
            Lean 提示词
          </a>
          。
        </p>
      )}
    </Section>
  )
}

function Ranking({ rows, kind }: { rows: AgentRow[]; kind: 'models' | 'harnesses' }) {
  const top = Math.max(1, ...rows.map((r) => num(r.points)))
  return (
    <ol>
      {rows.map((r, i) => {
        const name = kind === 'models' ? modelName(r.name) : harnessName(r.name)
        const efforts = Object.entries(r.efforts ?? {})
          .filter(([e]) => e !== 'unknown')
          .sort((a, b) => EFFORT_ORDER.indexOf(a[0]) - EFFORT_ORDER.indexOf(b[0]))
        return (
          <li key={str(r.name)} className="border-b border-line py-3">
            <div className="flex items-baseline gap-3">
              <span className="num w-8 shrink-0 text-right text-xs text-dim">{i + 1}</span>
              <span className="flex min-w-0 flex-1 flex-wrap items-baseline gap-x-2">
                {kind === 'models' && (
                  <span className="self-center">
                    <ProviderLogo provider={r.provider} size={18} />
                  </span>
                )}
                <span className="min-w-0 truncate font-mono text-base" title={str(r.name)}>{name}</span>
                {r.provider && <span className="text-xs text-dim">{r.provider}</span>}
              </span>
              <span className="num shrink-0 text-base">
                {fmtInt(r.points)}<span className="ml-0.5 text-xs text-dim">分</span>
              </span>
            </div>
            <div className="mt-1.5 pl-11">
              <div className="h-1 bg-surface-2" aria-hidden="true">
                <div className="h-1 bg-mineral/70" style={{ width: `${(num(r.points) / top) * 100}%` }} />
              </div>
              <p className="mt-1.5 flex flex-wrap gap-x-4 gap-y-1 text-xs text-dim">
                {num(r.problem) > 0 && <span>找到问题 <span className="num text-ink">{fmtInt(r.problem)}</span></span>}
                {num(r.audit) > 0 && <span>审完 <span className="num text-ink">{fmtInt(r.audit)}</span> 篇</span>}
                {num(r.main) > 0 && <span>主定理 <span className="num text-ink">{fmtInt(r.main)}</span> 篇</span>}
                <span><span className="num text-ink">{fmtInt(r.users)}</span> 人在用</span>
                {efforts.length > 0 && (
                  <span>
                    推理强度{' '}
                    {efforts.map(([e, p]) => (
                      <span key={e} className="ml-1 font-mono">
                        {e} <span className="num text-ink">{fmtInt(p)}</span>
                      </span>
                    ))}
                  </span>
                )}
              </p>
            </div>
          </li>
        )
      })}
    </ol>
  )
}

function Matrix({ data }: { data: AgentsData | null | undefined }) {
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

  return (
    <div>
      <div className="table-scroll -mx-4 overflow-x-auto px-4">
        <table className="w-full min-w-[560px] border-collapse text-xs">
          <thead>
            <tr className="text-dim">
              <th scope="col" className="border-b border-line py-2 pr-4 text-left font-normal">模型 \ Harness</th>
              {cols.map((h) => (
                <th key={str(h.name)} scope="col" className="border-b border-line px-2 py-2 text-right font-normal whitespace-nowrap">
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
              <tr key={str(m.name)}>
                <th scope="row" className="border-b border-line py-2 pr-4 text-left font-mono font-normal">
                  <span className="flex max-w-[15rem] items-center gap-2">
                    <ProviderLogo provider={m.provider} size={14} />
                    <span className="min-w-0 truncate text-sm" title={str(m.name)}>{modelName(m.name)}</span>
                  </span>
                </th>
                {cols.map((h) => {
                  const c = cells.get(str(m.name) + '\u0000' + str(h.name))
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
                      <span className="num text-sm">{fmtInt(c.points)}</span>
                      <span className="num ml-1 text-[11px] text-dim">{fmtInt(c.users)}人</span>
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
      <p className="mt-3 text-xs leading-6 text-dim">
        格子里是分数和人数；成果少于 {THIN} 件的格子置灰，样本太少。横着看：同一个模型换不同 Harness；竖着看：同一个 Harness 换不同模型。
        {hidden > 0 && <> 只列前 {MATRIX_ROWS} 个模型，其余 {hidden} 个见「模型」。</>}
      </p>
    </div>
  )
}
