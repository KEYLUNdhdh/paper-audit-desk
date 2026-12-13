import { expect, it } from 'vitest'
import { findCommands } from '../src/lib/commands'

it('matches actionable destinations by title, abbreviation and spaced keywords', () => {
  expect(findCommands('  领题   赏金 ')[0].to).toBe('/results?section=bounty')
  expect(findCommands('LEAn')[0].to).toBe('/results')
  expect(findCommands('推荐论文')[0].to).toBe('/join?section=recommend')
  expect(findCommands('数据看板')[0].to).toBe('/dashboard')
  expect(findCommands('论文分布')[0].to).toBe('/dashboard?section=pool')
  expect(findCommands('提交趋势')[0].to).toBe('/dashboard?section=trend')
  expect(findCommands('方向进度')[0].to).toBe('/dashboard?section=directions')
  expect(findCommands('AI 待办')[0].to).toBe('/dashboard?section=desk-ai')
  expect(findCommands('贡献榜')[0].to).toBe('/community')
})

it('reserves paper-only results for identifiers and arXiv links', () => {
  expect(findCommands('2507.06655')).toEqual([])
  expect(findCommands('https://arxiv.org/pdf/2507.06655v2.pdf')).toEqual([])
  expect(findCommands('数论 2025')).toEqual([])
})
