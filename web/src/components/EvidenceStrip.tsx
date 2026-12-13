import { Check, Minus, CircleHelp } from 'lucide-react'
import type { FindingChecks } from '../lib/types'
import { bool } from '../lib/format'

const STEPS: Array<[keyof FindingChecks, string]> = [
  ['lean', 'Lean 证伪'],
  ['version', '核对 arXiv 最新版'],
  ['human', '人工核实'],
  ['author', '联系作者'],
]

export default function EvidenceStrip({ checks, className = '' }: { checks?: FindingChecks; className?: string }) {
  return (
    <ul className={'evidence-steps ' + className} aria-label="核实进度">
      {STEPS.map(([key, label]) => {
        const on = bool(checks?.[key])
        const unknown = checks?.[key] == null
        const status = unknown ? '暂无记录' : on ? '已完成' : '未完成'
        const Icon = unknown ? CircleHelp : on ? Check : Minus
        return (
          <li key={key} data-done={on} aria-label={label + '，' + status}>
            <Icon size={18} aria-hidden="true" />
            <span>{label}</span>
            <span aria-hidden="true" data-status={status} />
          </li>
        )
      })}
    </ul>
  )
}
