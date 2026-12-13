// Injected into the offline copy only. Keep React in charge of its own DOM.
// The original ancestors preserve the typography, theme, and selector context.
export function preview() {
  const find = selector => document.querySelector(selector)
  const frame = () => new Promise(resolve => requestAnimationFrame(resolve))
  async function until(selector) {
    const end = performance.now() + 5500
    while (performance.now() < end) {
      const el = find(selector)
      if (el) return el
      await frame()
    }
    throw Error('没有找到 ' + selector)
  }

  async function init(event) {
    if (event.source !== parent || event.data?.type !== 'show-block') return
    window.removeEventListener('message', init)
    const { spec, mode, id } = event.data
    const reply = error => parent.postMessage({ type: 'block-ready', id, error }, '*')
    try {
      const route = location.hash.split('?')[0]
      const style = document.createElement('style')
      document.head.append(style)
      style.textContent = 'html {scroll-behavior:auto!important}'
      if (spec.target === '#contents-list') {
        style.textContent += '.journal-contents, .journal-contents .folio {display:flex!important}'
      }
      // Let the first route's dismissal/scroll effects finish before opening
      // a dialog, reading the table of contents or revealing a lazy section.
      const stamp = await until('.footer-summary time')
      const deadline = performance.now() + 1800
      while (stamp.textContent === '—' && performance.now() < deadline) await frame()
      await frame()
      await frame()
      if (spec.warm) {
        const anchor = await until(spec.warm)
        anchor.scrollIntoView({ block: 'start', behavior: 'instant' })
        await frame()
        anchor.scrollIntoView({ block: 'start', behavior: 'instant' })
      }
      const steps = [spec.click].flat().filter(Boolean)
      if (steps[0] === '#menu-papers' && find('.menu-trigger')) steps.unshift('.menu-trigger')
      for (const selector of steps) {
        const trigger = await until(selector)
        if (!trigger.matches('button:not([type=submit]), summary')) throw Error('该控件不能自动操作')
        trigger.click()
        await frame()
      }
      if (spec.wait) await until(spec.wait)
      const target = await until(spec.target)
      const modal = target.closest('dialog[open]')
      target.dataset.bookItem = ''
      const align = () => {
        if (modal || spec.context) return
        if (mode === 'solo') window.scrollTo(0, 0)
        else {
          const y = target.getBoundingClientRect().top + window.scrollY
          window.scrollTo(0, Math.max(0, y - 90))
        }
      }
      if (mode === 'solo' && !spec.context) {
        if (modal) {
          style.textContent += 'body *:not(:has(dialog[open])):not(dialog[open],dialog[open] *) {visibility:hidden!important}'
          modal.addEventListener('close', () => style.remove(), { once: true })
        } else {
          for (let host = target.parentElement; host && host !== document.body; host = host.parentElement) {
            host.dataset.bookHost = ''
          }
          style.textContent += `
          [data-book-host]>:not([data-book-host],[data-book-item],dialog,:has(dialog[open])) { display:none!important }
          [data-book-host]{display:block!important;min-width:0!important;min-height:0!important;height:auto!important;
            max-width:none!important;width:100%!important;padding:0!important;margin:0!important;
            border:none!important;overflow:visible!important;position:static!important;animation:none!important}
          html,body{min-height:100%;overflow-x:clip}
          body{box-sizing:border-box;padding:${spec.wide?'0':'clamp(12px, 3vw, 38px)'}!important}
          [data-book-item]{width:100%!important;max-width:${spec.wide?'none':(spec.width || 1280)+'px'}!important;
            margin:0 auto!important;min-width:0!important}
          .desk-section[data-book-item]{padding-block:4px!important}
          `
        }
      } else if (!modal && !spec.context) {
        style.textContent += '[data-book-item]{outline:2px solid var(--mineral, #44b99b)!important;outline-offset:5px}'
      }
      await document.fonts.ready
      await frame()
      align()
      await frame()
      align()
      if (!target.getBoundingClientRect().height) throw Error('当前宽度下没有显示该容器')
      window.addEventListener('hashchange', () => {
        if (location.hash.split('?')[0] !== route || !target.isConnected) style.remove()
      })
      reply()
    } catch (error) {
      reply(error.message)
    }
  }
  window.addEventListener('message', init)
  parent.postMessage({ type: 'block-loaded' }, '*')
}
