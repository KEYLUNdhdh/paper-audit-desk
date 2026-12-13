import { useLayoutEffect, useState } from 'react'
import { flushSync } from 'react-dom'

// 保留旧版的 light 和 dark 存储值。首屏由 index.html 在加载样式之前选好主题。
export const themes = [
  ['dark', '深色', 'Dark'],
  ['light', '浅色', 'Light'],
  ['newsprint', '新闻纸', 'Newsprint'],
  ['mono', '黑白报', 'Gazette Mono'],
  ['swiss', '瑞士海报', 'Swiss Poster'],
  ['forest', '森林与赭石', 'Forest & Ochre'],
  ['riso', '双色印刷', 'Riso Pastel'],
] as const

export type Theme = typeof themes[number][0]

export function useTheme() {
  const [theme, setTheme] = useState<Theme>(() =>
    themes.find(([id]) => id === document.documentElement.dataset.theme)?.[0] ?? 'dark',
  )
  const [day, setDay] = useState<Theme>(() => {
    try {
      const saved = localStorage.getItem('desk.day')
      return themes.find(([id]) => id !== 'dark' && id === saved)?.[0] ?? 'light'
    } catch {
      return 'light'
    }
  })

  useLayoutEffect(() => {
    const root = document.documentElement
    root.classList.toggle('dark', theme === 'dark')
    root.dataset.theme = theme
    const band = getComputedStyle(root).getPropertyValue('--band').trim()
    document.querySelector('meta[name="theme-color"]')?.setAttribute('content', band)
    try {
      localStorage.setItem('theme', theme)
      localStorage.setItem('desk.edition', '2')
      if (theme !== 'dark') localStorage.setItem('desk.day', theme)
    } catch { /* 禁用存储也可以切换主题 */ }
  }, [theme])

  const select = (next: Theme) => {
    if (theme === next) return
    const apply = () => {
      setTheme(next)
      if (next !== 'dark') setDay(next)
    }
    if (!document.startViewTransition || window.matchMedia('(prefers-reduced-motion: reduce)').matches) {
      apply()
      return
    }
    document.startViewTransition(() => flushSync(apply))
  }

  return { theme, select, toggle: () => select(theme === 'dark' ? day : 'dark') }
}
