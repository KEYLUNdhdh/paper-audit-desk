// 前端冒烟测试：对 vite preview（web/dist）跑真实浏览器校验，不依赖任何 npm 包，只用 Node 24 内置模块。
// 用法：node tools/smoke_frontend.mjs
// 前置：pnpm --dir web install && pnpm --dir web build（CI 里由 workflow 先执行）
// 覆盖：7 条无 # 正式路由（/ /dashboard /join /findings /results /community /user，地址栏不带 #）+ 旧地址迁移（.html、#/…、#p-、#branch-）、
//       两条旧路由跳转（/lean → /results 保留查询、/recommend → /join?section=recommend）、
//       6 项导航 + 页头「我的」头像图标链接 /user、
//       首页 3 个关键数字、看板 6 读数（按 lib/stats 口径从 data 现算）/找到问题分阶段链接行/审计池四段图例/方向「N 篇有问题」与「已审 · 可领」/谁在做/最新确认只列 desk 且链到 /findings?paper=…、双入口（赏金榜、论文）且不请求 lean.json、
//       论文页最上面的赏金榜（领题抽屉/查看全部/?section=bounty 直落，旧 /join?section=bounty 跳过来）+ #lean 的 4 KPI + 20 份/页 + 行首编号/论文号/标题三处行内链接 + 展开 claims/跳过的结论 + 唯一编号搜索 + prove/refute/misformal issue 链接 + Lean 文件 + ?paper 过滤、
//       论文页折叠的旧流程档案（点开才挂载、才请求 submissions.json）：20 行/页 + 搜索 + 筛选 + 标题跳 arXiv + 「报告」抽屉 + ?archive 深链（折叠时也能开）+ 无 Lean 论文的「旧流程档案报告」按钮、
//       加入页各方向列（待领数同看板口径）+ 四步流程 + 三个复制按钮（主 prompt 默认展开）+ 推荐一篇论文（表单/三步说明/最近推荐/复制推荐 prompt）+ 给 AI 的边界 4 条 + ?branch/?section 深链、
//       findings 已公示（含早期结果）/复核中两块 + 历史线索 + 标题跳 arXiv + 搜索/分页/深链、
//       community 分数组成/早期贡献荣誉行/计分规则抽屉 5 行/先驱者勋章/头像/懒加载领取记录 + 抽屉/推荐论文卡片链到加入页、
//       用户页胶囊选人/?u= 深链/热力图/「这是我」持久化/正在领的论文 + 抽屉、
//       页头 QQ 群号复制、主题持久化、reduced-motion 降级、旧 html 地址重定向、无 console error、390px 无横向滚动。
// 环境变量：CHROME_PATH 指定浏览器可执行文件（Windows 默认找 Chrome/Edge，Ubuntu 默认找 google-chrome）。
import { spawn, spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { createServer } from 'node:net';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const WEB_DIR = join(ROOT, 'web');
const DIST_DIR = join(WEB_DIR, 'dist');
const VITE_BIN = join(WEB_DIR, 'node_modules', 'vite', 'bin', 'vite.js');
const HOST = '127.0.0.1';
const BASE = '/paper-audit-desk/';
const APP_HOME = BASE.replace(/\/$/, '');
const NAV_TIMEOUT = 45000;
const SEO = JSON.parse(readFileSync(join(ROOT, 'web', 'seo-routes.json'), 'utf8'));
const DIR_COUNT = (() => {
  try {
    return JSON.parse(readFileSync(join(ROOT, 'data', 'directions.json'), 'utf8')).length;
  } catch (e) {
    return 8;
  }
})();
const seoTitle = path => (SEO.routes.find(route => route.path === path) || SEO.routes[0]).title;
/** 正式路径（首页为空串）：pathname / search 都要对，且地址栏里不能有 #。 */
const at = (path, search = '') =>
  'location.pathname === ' + JSON.stringify(BASE + path) + ' && location.search === ' + JSON.stringify(search) + " && location.hash === ''";
const IS_WIN = process.platform === 'win32';

const assertions = [];
const pageErrors = [];
const networkRequests = [];
let previewServer = null;
let previewSpawnError = null;
let previewLog = '';
let previewPort = 0;
let appUrl = '';
let browser = null;
let browserSpawnError = null;
let browserStderr = '';
let cdp = null;
let userDataDir = '';
let cleaned = false;
let expected = null;

const sleep = ms => new Promise(r => setTimeout(r, ms));
function sleepSync(ms) {
  Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, ms);
}

function brief(value, limit = 600) {
  let text;
  try {
    text = typeof value === 'string' ? value : JSON.stringify(value);
  } catch (e) {
    text = String(value);
  }
  if (text == null) text = String(value);
  return text.length > limit ? text.slice(0, limit) + '…' : text;
}

function check(name, pass, actual) {
  assertions.push({ name, pass: !!pass, actual });
  if (pass) console.log('PASS  ' + name + (actual === undefined ? '' : '  →  ' + brief(actual, 300)));
  else console.log('FAIL  ' + name + '  实际值: ' + brief(actual, 1200));
}

function freePort() {
  return new Promise((resolvePort, reject) => {
    const srv = createServer();
    srv.unref();
    srv.once('error', reject);
    srv.listen(0, HOST, () => {
      const port = srv.address().port;
      srv.close(() => resolvePort(port));
    });
  });
}

/* ── vite preview ───────────────────────────────────────── */

function startPreview(port) {
  const child = spawn(
    process.execPath,
    [VITE_BIN, 'preview', '--host', HOST, '--port', String(port), '--strictPort', '--bypass-lock'],
    {
      cwd: WEB_DIR,
      stdio: ['ignore', 'pipe', 'pipe'],
      windowsHide: true,
      env: { ...process.env, NO_COLOR: '1', VITE_CONFIG_NATIVE_IGNORE_WARNING: 'true' },
    },
  );
  child.on('error', err => { previewSpawnError = err; });
  const collect = chunk => { previewLog = (previewLog + chunk).slice(-12000); };
  if (child.stdout) { child.stdout.setEncoding('utf8'); child.stdout.on('data', collect); }
  if (child.stderr) { child.stderr.setEncoding('utf8'); child.stderr.on('data', collect); }
  return child;
}

async function waitPreview(timeout = 30000) {
  const started = Date.now();
  let last = '无响应';
  while (Date.now() - started < timeout) {
    if (previewSpawnError) throw new Error('无法启动 vite preview：' + previewSpawnError.message);
    if (previewServer && previewServer.exitCode !== null) {
      throw new Error('vite preview 提前退出，exitCode=' + previewServer.exitCode + '\n' + previewLog.trim().slice(-3000));
    }
    try {
      const res = await fetch(appUrl, { signal: AbortSignal.timeout(2000) });
      if (res.ok) {
        const html = await res.text();
        if (html.includes('id="root"')) return;
        last = 'HTTP ' + res.status + '，但不是应用页面';
      } else {
        last = 'HTTP ' + res.status;
      }
    } catch (e) {
      last = e.message;
    }
    await sleep(150);
  }
  throw new Error('vite preview 在 ' + timeout + 'ms 内未就绪（' + appUrl + '）：' + last + '\n' + previewLog.trim().slice(-3000));
}

async function launchPreview() {
  let lastError = null;
  for (let attempt = 1; attempt <= 3; attempt++) {
    previewSpawnError = null;
    previewLog = '';
    previewPort = await freePort();
    appUrl = 'http://' + HOST + ':' + previewPort + BASE;
    previewServer = startPreview(previewPort);
    try {
      await waitPreview(30000);
      return;
    } catch (e) {
      lastError = e;
      killTree(previewServer);
      previewServer = null;
      await sleep(400);
    }
  }
  throw lastError || new Error('vite preview 启动失败');
}

/* ── 浏览器 ─────────────────────────────────────────────── */

function findBrowser() {
  const override = process.env.CHROME_PATH;
  if (override) {
    const path = resolve(override);
    if (!existsSync(path)) throw new Error('CHROME_PATH 指向的浏览器不存在：' + override);
    return path;
  }
  const candidates = [];
  if (IS_WIN) {
    const bases = [
      process.env.PROGRAMFILES,
      process.env['PROGRAMFILES(X86)'],
      process.env.LOCALAPPDATA,
    ];
    for (const base of bases) {
      if (!base) continue;
      candidates.push(join(base, 'Google', 'Chrome', 'Application', 'chrome.exe'));
      candidates.push(join(base, 'Microsoft', 'Edge', 'Application', 'msedge.exe'));
    }
  } else if (process.platform === 'darwin') {
    candidates.push(
      '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
      '/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge',
      '/Applications/Chromium.app/Contents/MacOS/Chromium',
    );
  } else {
    candidates.push(
      '/usr/bin/google-chrome',
      '/usr/bin/google-chrome-stable',
      '/usr/bin/chromium',
      '/usr/bin/chromium-browser',
      '/snap/bin/chromium',
    );
  }
  const hit = candidates.find(path => path && existsSync(path));
  if (!hit) {
    throw new Error(
      '找不到本机 Chrome/Edge。请设置环境变量 CHROME_PATH 指向浏览器可执行文件，例如：\n' +
      '  Windows: set CHROME_PATH=C:\\Program Files\\Google\\Chrome\\Application\\chrome.exe\n' +
      '  macOS/Linux: export CHROME_PATH=/usr/bin/google-chrome',
    );
  }
  return hit;
}

function launchBrowser(browserPath, debugPort, dir) {
  const args = [
    '--headless=new',
    '--remote-debugging-port=' + debugPort,
    '--user-data-dir=' + dir,
    '--no-first-run',
    '--no-default-browser-check',
    '--disable-gpu',
    '--disable-extensions',
    '--disable-background-networking',
    '--disable-background-timer-throttling',
    '--disable-renderer-backgrounding',
    '--disable-sync',
    '--disable-component-update',
    '--metrics-recording-only',
    '--mute-audio',
    '--hide-scrollbars',
    '--window-size=1440,1000',
    '--remote-allow-origins=*',
    'about:blank',
  ];
  const child = spawn(browserPath, args, { stdio: ['ignore', 'ignore', 'pipe'], windowsHide: true });
  child.on('error', err => { browserSpawnError = err; });
  if (child.stderr) {
    child.stderr.setEncoding('utf8');
    child.stderr.on('data', chunk => { browserStderr = (browserStderr + chunk).slice(-20000); });
  }
  return child;
}

async function waitDebugger(port, timeout = 25000) {
  const started = Date.now();
  let last = '无响应';
  while (Date.now() - started < timeout) {
    if (browserSpawnError) throw new Error('无法启动浏览器：' + browserSpawnError.message);
    if (browser && browser.exitCode !== null) {
      throw new Error('浏览器提前退出，exitCode=' + browser.exitCode + '\n' + browserStderr.trim().slice(-2000));
    }
    try {
      const res = await fetch('http://' + HOST + ':' + port + '/json/version', { signal: AbortSignal.timeout(1500) });
      if (res.ok) return await res.json();
      last = 'HTTP ' + res.status;
    } catch (e) {
      last = e.message;
    }
    await sleep(150);
  }
  throw new Error('Chrome DevTools 在 ' + timeout + 'ms 内未就绪：' + last);
}

async function waitPageTarget(port, timeout = 10000) {
  const started = Date.now();
  let last = '无响应';
  while (Date.now() - started < timeout) {
    try {
      const res = await fetch('http://' + HOST + ':' + port + '/json/list', { signal: AbortSignal.timeout(1000) });
      const list = await res.json();
      const page = list.find(t => t.type === 'page' && t.webSocketDebuggerUrl);
      if (page) return page;
      last = 'targets=' + list.map(t => t.type).join(',');
    } catch (e) {
      last = e.message;
    }
    await sleep(100);
  }
  try {
    const res = await fetch('http://' + HOST + ':' + port + '/json/new?about:blank', {
      method: 'PUT',
      signal: AbortSignal.timeout(3000),
    });
    if (res.ok) {
      const target = await res.json();
      if (target.webSocketDebuggerUrl) return target;
    }
  } catch (e) {
    last += '；新建页签失败：' + e.message;
  }
  throw new Error('找不到可用的 Chrome page target：' + last);
}

/* ── CDP ────────────────────────────────────────────────── */

class Cdp {
  constructor(wsUrl) {
    this.wsUrl = wsUrl;
    this.ws = null;
    this.seq = 0;
    this.pending = new Map();
  }

  async connect() {
    const ws = new WebSocket(this.wsUrl);
    this.ws = ws;
    await new Promise((resolveOpen, reject) => {
      const timer = setTimeout(() => reject(new Error('连接 CDP WebSocket 超时')), 10000);
      ws.addEventListener('open', () => { clearTimeout(timer); resolveOpen(); }, { once: true });
      ws.addEventListener('error', () => { clearTimeout(timer); reject(new Error('CDP WebSocket 连接失败')); }, { once: true });
    });
    ws.addEventListener('message', event => this._onMessage(event));
    ws.addEventListener('close', () => {
      for (const entry of this.pending.values()) {
        clearTimeout(entry.timer);
        entry.reject(new Error('CDP 连接已关闭'));
      }
      this.pending.clear();
    });
  }

  _onMessage(event) {
    let msg;
    try {
      const raw = typeof event.data === 'string' ? event.data : Buffer.from(event.data).toString('utf8');
      msg = JSON.parse(raw);
    } catch (e) {
      return;
    }
    if (msg.id && this.pending.has(msg.id)) {
      const entry = this.pending.get(msg.id);
      this.pending.delete(msg.id);
      clearTimeout(entry.timer);
      if (msg.error) entry.reject(new Error(msg.error.message + (msg.error.data ? ' (' + msg.error.data + ')' : '')));
      else entry.resolve(msg.result);
      return;
    }
    if (msg.method === 'Runtime.exceptionThrown') {
      const d = msg.params && msg.params.exceptionDetails;
      pageErrors.push((d && d.exception && d.exception.description) || (d && d.text) || '页面脚本异常');
    } else if (msg.method === 'Runtime.consoleAPICalled' && msg.params && msg.params.type === 'error') {
      const args = (msg.params.args || []).map(a => (a.value != null ? a.value : a.description || '')).join(' ');
      pageErrors.push('console.error: ' + args);
    } else if (msg.method === 'Network.requestWillBeSent' && msg.params && msg.params.request) {
      networkRequests.push(msg.params.request.url);
    }
  }

  send(method, params = {}) {
    const id = ++this.seq;
    return new Promise((resolveSend, reject) => {
      const timer = setTimeout(() => {
        this.pending.delete(id);
        reject(new Error('CDP ' + method + ' 超时'));
      }, 30000);
      this.pending.set(id, { resolve: resolveSend, reject, timer });
      try {
        this.ws.send(JSON.stringify({ id, method, params }));
      } catch (e) {
        clearTimeout(timer);
        this.pending.delete(id);
        reject(e);
      }
    });
  }

  close() {
    try { this.ws && this.ws.close(); } catch (e) { /* ignore */ }
  }
}

async function evaluate(expression) {
  const result = await cdp.send('Runtime.evaluate', {
    expression,
    returnByValue: true,
    awaitPromise: true,
    userGesture: true,
  });
  if (result.exceptionDetails) {
    const d = result.exceptionDetails;
    throw new Error('页面脚本异常：' + ((d.exception && d.exception.description) || d.text || 'unknown'));
  }
  return result.result ? result.result.value : undefined;
}

async function waitFor(label, fn, timeout = NAV_TIMEOUT) {
  const started = Date.now();
  let last = null;
  while (Date.now() - started < timeout) {
    try {
      const value = await fn();
      if (value) return value;
    } catch (e) {
      last = e;
    }
    await sleep(100);
  }
  throw new Error(label + ' 超时（' + timeout + 'ms）' + (last ? '；最后一次错误：' + last.message : ''));
}

/* ── 导航 ───────────────────────────────────────────────── */

async function goUrl(url) {
  await cdp.send('Page.navigate', { url });
}

async function goPath(path, readyExpression, label) {
  const url = appUrl + path;
  await goUrl(url);
  await waitFor(label, async () => (await evaluate(
    'location.href === ' + JSON.stringify(url) + ' && (' + readyExpression + ')',
  )) === true, NAV_TIMEOUT);
}

/* ── 页面断言表达式 ─────────────────────────────────────── */

const HISTORY_DETAILS_JS = "Array.from(document.querySelectorAll('main details')).find(d => !d.id.startsWith('paper-') && (d.querySelector(':scope > summary')?.textContent || '').includes('历史线索'))";
const READY_HOME = at('') + " && document.querySelectorAll('.summary-figures .reading').length === 3 && !!document.querySelector('.audit-cover')";
const READY_DASHBOARD = at('dashboard') + " && document.querySelectorAll('aside[aria-label=\"审计池读数\"] .readout').length === 6 && document.querySelectorAll('#directions [role=\"progressbar\"]').length === " + DIR_COUNT + " && document.querySelectorAll('#confirmed article').length > 0 && !document.getElementById('lean') && !document.getElementById('bounty')";
// 论文页（原 Lean 命题页 + 折叠的旧流程档案）：#lean 4 KPI + 20 份 + 分页，#archive 默认折叠且未挂载列表。
const READY_PAPERS_BASE = "document.querySelectorAll('#lean [aria-label=\"Lean 命题读数\"] > div').length === 4 && document.querySelectorAll('#lean details').length === 20 && !!document.querySelector('#lean [role=\"navigation\"]') && !!document.querySelector('details#archive')";
const READY_LEAN_PAGE = at('results') + " && " + READY_PAPERS_BASE;
const READY_BOUNTY = at('results', '?section=bounty') + " && document.querySelectorAll('#bounty .ledger:not(.ledger-spot)').length === 5 && !!document.getElementById('lean')";
const READY_JOIN = at('join') + " && document.querySelectorAll('#branches > li[id^=\"branch-\"]').length === " + DIR_COUNT + " && Array.from(document.querySelectorAll('main button')).filter(b => b.textContent.trim().startsWith('复制') && !b.closest('#branches')).length === 3 && document.querySelectorAll('#flow ol > li').length === 4 && !document.getElementById('bounty') && document.querySelectorAll('#ai-rules ul > li').length === 4 && document.querySelectorAll('main details.instruction-sheet pre').length === 2 && document.querySelectorAll('main details.instruction-sheet[open] pre').length === (matchMedia('(max-width: 760px)').matches ? 0 : 1) && !document.getElementById('hunt') && !document.getElementById('steps') && !document.querySelector('#branches article')";
const READY_JOIN_BRANCH = at('join', '?branch=seq') + " && document.querySelectorAll('#branches > li[id^=\"branch-\"]').length === " + DIR_COUNT + " && !!document.getElementById('branch-seq')";
// 推荐论文并进加入页 section#recommend：表单 + 折叠的「推荐之后会怎样」三步 + 最近的推荐。
const READY_RECOMMEND = at('join', '?section=recommend') + " && !!document.querySelector('#recommend form input') && !!document.querySelector('#recommend form textarea') && document.querySelectorAll('#recommend details ol > li').length === 3 && Array.from(document.querySelectorAll('#recommend h3')).some(h => h.textContent.trim() === '最近的推荐')";
const READY_RESULTS = READY_LEAN_PAGE;
/** 旧流程档案展开后的列表就绪（20 行 + 分页；查询参数可能是 ?paper / ?archive）。 */
const READY_ARCHIVE = "location.pathname === " + JSON.stringify(BASE + 'results') + " && location.hash === '' && !!document.querySelector('details#archive[open]') && document.querySelectorAll('#archive .ledger').length === 20 && !!document.querySelector('#archive [role=\"navigation\"]')";
const READY_FINDINGS = at('findings') + " && document.querySelectorAll('details[id^=\"paper-\"]').length > 0 && (() => { const h = " + HISTORY_DETAILS_JS + "; return !!h && h.querySelectorAll('details').length > 0; })()";
const READY_COMMUNITY = at('community') + " && document.querySelectorAll('#rank a[href^=\"" + BASE + "user?u=\"]').length > 0 && document.querySelectorAll('#pioneers a[href^=\"https://github.com/\"]').length > 0 && document.querySelectorAll('#help article').length === 7 && !!document.getElementById('claims') && document.querySelectorAll('#rank [data-score-breakdown]').length >= 5";
const READY_USER = at('user') + " && !!document.querySelector('[data-user-page]') && document.querySelectorAll('#people button[data-user]').length > 0";
const readyDeep = id => at('results', '?paper=' + id) + " && Array.from(document.querySelectorAll('main button')).some(b => b.textContent.includes('看它在旧流程档案里的报告'))";
const READY_FINDINGS_DEEP = at('findings', '?paper=2210.12249') + " && (() => { const el = document.getElementById('paper-2210.12249'); return !!el && el.open === true; })()";

const ROUTES = [
  // docTitle 来自 web/seo-routes.json：构建期静态页与运行时 applySeo 都按它设置。
  { path: '', ready: READY_HOME, name: '首页', label: '首页', title: '为人类最顶尖的数学与科学真理，建立零信任、内核级的自动化审计基础设施。', docTitle: seoTitle('') },
  { path: 'dashboard', ready: READY_DASHBOARD, name: '数据看板', label: '看板', title: '数据看板', docTitle: seoTitle('dashboard') },
  { path: 'join', ready: READY_JOIN, name: '加入', label: '加入', title: '把你的 AI 带进论文审计', docTitle: seoTitle('join') },
  { path: 'findings', ready: READY_FINDINGS, name: '问题与证据', label: '问题', title: '问题与证据', docTitle: seoTitle('findings') },
  { path: 'results', ready: READY_RESULTS, name: '论文', label: '论文', title: '论文', docTitle: seoTitle('results') },
  { path: 'community', ready: READY_COMMUNITY, name: '贡献榜', label: '贡献榜', title: '贡献榜', docTitle: seoTitle('community') },
  // 「我的」不在主导航里，是页头右上角的头像图标链接（aria-label=我的）：主导航没有高亮项，图标链接 aria-current=page。
  { path: 'user', ready: READY_USER, name: '用户', label: '', me: true, title: '用户', docTitle: seoTitle('user') },
];

/** 旧路由：/lean 跳 /results（保留查询），/recommend 跳 /join?section=recommend。 */
const NAV_NAMES = '首页|看板|加入|问题|论文|贡献榜';

const ROUTE_STATE = `(() => ({
  path: location.pathname,
  search: location.search,
  hash: location.hash,
  h1: (document.querySelector('main h1')?.textContent || '').replace(/\\s+/g, ' ').trim(),
  active: (document.querySelector('nav[aria-label="主导航"] a[aria-current="page"]')?.textContent || '').trim(),
  meCurrent: document.querySelector('header a[aria-label="我的"]')?.getAttribute('aria-current') || '',
  title: document.title,
}))()`;

/** 页面内链接断言用的正式路径（basename + path）。 */
const RESULTS_PATH = BASE + 'results';
const FINDINGS_PATH = BASE + 'findings';
const JOIN_PATH = BASE + 'join';
const JOIN_BOUNTY_PATH = JOIN_PATH + '?section=bounty';
const RESULTS_BOUNTY_PATH = RESULTS_PATH + '?section=bounty';
const USER_PATH = BASE + 'user';

const DASHBOARD_STATE = `(() => {
  const aside = document.querySelector('aside[aria-label="审计池读数"]');
  const readouts = Array.from(aside ? aside.querySelectorAll('.readout') : []).map(n => ({
    value: n.children[0] ? n.children[0].textContent.trim() : '',
    label: n.children[1] ? n.children[1].textContent.trim() : '',
  }));
  const bar = document.querySelector('[role="group"][aria-label="审计池进度"]');
  const legendBox = bar?.querySelector('.matrix-legend');
  const legend = legendBox ? Array.from(legendBox.querySelectorAll('b')).map(b => b.textContent.trim()) : [];
  const legendText = legendBox ? legendBox.textContent.replace(/\\s+/g, ' ').trim() : '';
  const totalMatch = /共\\s*([0-9,]+)\\s*篇/.exec(legendText);
  const dirRows = Array.from(document.querySelectorAll('#directions [role="progressbar"]'));
  const confirmed = Array.from(document.querySelectorAll('#confirmed article'));
  const sectionOrder = Array.from(document.querySelectorAll('#confirmed, #directions')).map(s => s.id);
  const bodyText = (document.getElementById('main')?.textContent || '').replace(/\\s+/g, ' ');
  return {
    readouts,
    legend,
    legendTotal: totalMatch ? Number(totalMatch[1].replace(/,/g, '')) : null,
    legendText,
    dirRows: dirRows.length,
    dirJoinLinks: document.querySelectorAll('#directions a[href*="/join?branch="]').length,
    dirCopyButtons: document.querySelectorAll('#directions .direction-row button').length,
    dirIssues: Array.from(document.querySelectorAll('#directions .text-vermilion')).map(el => (el.textContent || '').trim()),
    // 每条方向行：名称、说明、「N 篇有问题」（没有就空）、「已审 X · 可领 Y」。
    dirDetail: dirRows.map(bar => {
      const row = bar.parentElement && bar.parentElement.parentElement;
      return {
        name: (row?.querySelector('h3')?.textContent || '').trim(),
        desc: (row?.querySelector('p')?.textContent || '').trim(),
        issues: (row?.querySelector('.text-vermilion')?.textContent || '').trim(),
        stats: (bar.nextElementSibling?.textContent || '').replace(/\s+/g, ' ').trim(),
      };
    }),
    dirDoing: Array.from(document.querySelectorAll('#directions span[aria-label]')).map(el => el.getAttribute('aria-label') || ''),
    dirAvatars: document.querySelectorAll('#directions img[title^="@"]').length,
    leanSection: !!document.getElementById('lean'),
    leanLink: !!Array.from(document.querySelectorAll('aside[aria-label="审计池读数"] a')).find(a => (a.getAttribute('href') || '').indexOf('/lean') >= 0),
    resultsLink: (() => { const a = Array.from(document.querySelectorAll('aside[aria-label="审计池读数"] .overview-links a')).find(x => x.getAttribute('href') === '${RESULTS_PATH}'); return a ? a.textContent.replace(/\s+/g, ' ').trim() : ''; })(),
    stageLink: (() => { const a = document.querySelector('aside[aria-label="审计池读数"] .stage-link'); return a?.querySelector('a[href="${FINDINGS_PATH}"]') ? { text: a.textContent.replace(/\s+/g, ' ').trim(), nums: Array.from(a.querySelectorAll('b')).map(b => b.textContent.trim()) } : null; })(),
    previewFindings: confirmed.length,
    previewIds: confirmed.map(a => (a.querySelector('.num')?.textContent || '').trim()),
    previewLinks: confirmed.filter(a => { const l = a.querySelector('a[href^="${FINDINGS_PATH}?paper="]'); return !!l && l.getAttribute('href') === '${FINDINGS_PATH}?paper=' + encodeURIComponent((a.querySelector('.num')?.textContent || '').trim()) && l.textContent.includes('证据与详情'); }).length,
    confirmedTitleLinks: document.querySelectorAll('#confirmed h3 a[href^="https://arxiv.org/abs/"]').length,
    confirmedTitleOk: Array.from(document.querySelectorAll('#confirmed h3 a[href^="https://arxiv.org/abs/"]')).every(a => a.getAttribute('target') === '_blank' && a.getAttribute('rel') === 'noreferrer' && (a.textContent || '').includes('↗')),
    bounty: !!document.getElementById('bounty'),
    joinBountyLink: !!document.querySelector('a[href="${RESULTS_BOUNTY_PATH}"]'),
    sectionOrder,
    oldSections: ['mechanism'].filter(id => !!document.getElementById(id)),
    details: document.querySelectorAll('main details').length,
    bodyText,
    docTitle: document.title,
  };
})()`;

const LEAN_STATE = `(() => {
  const scope = document.getElementById('lean');
  if (!scope) return null;
  const rows = Array.from(scope.querySelectorAll('details'));
  const nav = scope.querySelector('[role="navigation"]');
  const info = nav ? nav.textContent.replace(/\\s+/g, ' ').trim() : '';
  const m = /第\\s*(\\d+)\\s*\\/\\s*(\\d+)\\s*页\\s*·\\s*共\\s*([0-9,]+)\\s*份/.exec(info);
  return {
    rows: rows.length,
    info,
    page: m ? Number(m[1]) : null,
    pages: m ? Number(m[2]) : null,
    total: m ? Number(m[3].replace(/,/g, '')) : null,
    firstId: rows.length ? (rows[0].querySelector('.num')?.textContent || '').trim() : '',
  };
})()`;

// 旧流程档案列表（论文页里折叠的 details#archive）。
const RESULTS_STATE = `(() => {
  const scope = document.getElementById('archive');
  if (!scope) return { missing: true };
  const rows = Array.from(scope.querySelectorAll('.ledger'));
  const info = scope.querySelector('[role="navigation"]')
    ? scope.querySelector('[role="navigation"]').textContent.replace(/\\s+/g, ' ').trim()
    : '';
  const m = /第\\s*(\\d+)\\s*\\/\\s*(\\d+)\\s*页\\s*·\\s*共\\s*([0-9,]+)\\s*篇/.exec(info);
  const simpleText = Array.from(scope.querySelectorAll('p'))
    .map(p => p.textContent.replace(/\\s+/g, ' ').trim())
    .find(t => /^共\\s*[0-9,]+\\s*篇$/.test(t)) || '';
  const simple = /^共\\s*([0-9,]+)\\s*篇$/.exec(simpleText);
  const hint = /共\\s*([0-9,]+)\\s*篇匹配/.exec(scope.textContent || '');
  const filters = Array.from(scope.querySelectorAll('button[aria-pressed]')).map(b => ({
    label: b.textContent.replace(/\\s+/g, ' ').trim(),
    pressed: b.getAttribute('aria-pressed') === 'true',
  }));
  return {
    rows: rows.length,
    ids: rows.map(r => (r.querySelector('.num')?.textContent || '').trim()),
    info,
    page: m ? Number(m[1]) : (simple || hint ? 1 : null),
    pages: m ? Number(m[2]) : (simple || hint ? 1 : null),
    total: simple ? Number(simple[1].replace(/,/g, '')) : (hint ? Number(hint[1].replace(/,/g, '')) : (m ? Number(m[3].replace(/,/g, '')) : null)),
    filters,
    hasSearch: !!scope.querySelector('input[type=search]'),
    path: location.pathname,
    search: location.search,
    hash: location.hash,
  };
})()`;

const DRAWER_STATE = `(() => {
  const d = document.querySelector('dialog.dialog-panel[open]');
  return {
    open: !!d,
    text: d ? d.textContent.replace(/\\s+/g, ' ').trim().slice(0, 4000) : '',
    title: d ? (d.querySelector('h2')?.textContent || '').trim() : '',
    titleLink: (() => { const a = d ? d.querySelector('h3 a[href^="https://arxiv.org/abs/"]') : null; return a ? { href: a.getAttribute('href'), target: a.getAttribute('target'), rel: a.getAttribute('rel'), marker: (a.textContent || '').includes('↗') } : null; })(),
    reportLen: d && d.querySelector('.prose-desk') ? d.querySelector('.prose-desk').textContent.length : 0,
    katex: d ? d.querySelectorAll('.katex').length : 0,
    path: location.pathname,
    search: location.search,
    hash: location.hash,
  };
})()`;

const FINDINGS_STATE = `(() => {
  const confirmed = Array.from(document.querySelectorAll('details[id^="paper-"]'));
  const history = ${HISTORY_DETAILS_JS};
  const groups = history ? Array.from(history.querySelectorAll('details')) : [];
  const nav = history ? history.querySelector('[role="navigation"]') : null;
  const info = nav ? nav.textContent.replace(/\\s+/g, ' ').trim() : '';
  const m = /第\\s*(\\d+)\\s*\\/\\s*(\\d+)\\s*页\\s*·\\s*共\\s*([0-9,]+)\\s*篇/.exec(info);
  const hint = /([0-9,]+)\\s*篇\\s*·\\s*[0-9,]+\\s*条\\s*·\\s*排队/.exec(history ? history.textContent : '');
  return {
    groups: groups.length,
    ids: groups.map(g => (g.querySelector('.num')?.textContent || '').trim()),
    info,
    page: m ? Number(m[1]) : (hint ? 1 : null),
    pages: m ? Number(m[2]) : (hint ? 1 : null),
    total: m ? Number(m[3].replace(/,/g, '')) : (hint ? Number(hint[1].replace(/,/g, '')) : null),
    confirmed: confirmed.length,
    confirmedOpen: confirmed.filter(d => d.open).length,
    historyOpen: history ? history.open : null,
    path: location.pathname,
    search: location.search,
    hash: location.hash,
  };
})()`;

const JOIN_STATE = `(() => {
  const isCopy = b => b.textContent.trim().startsWith('复制');
  const buttons = Array.from(document.querySelectorAll('main button')).filter(b => isCopy(b) && !b.closest('#branches'));
  const branchItems = Array.from(document.querySelectorAll('#branches > li[id^="branch-"]'));
  const bountyRows = Array.from(document.querySelectorAll('#bounty .ledger:not(.ledger-spot)'));
  const bountyClaimRows = bountyRows.filter(r => Array.from(r.querySelectorAll('button')).some(b => b.getAttribute('aria-haspopup') === 'dialog' && b.textContent.replace(/\\s+/g, ' ').trim() === '领题 prompt'));
  const order = Array.from(document.querySelectorAll('#branches, #flow, #bounty, #tasks-title, #recommend, #ai-rules')).map(el => el.id);
  const flat = s => (s || '').replace(/\\s+/g, ' ').trim();
  return {
    branches: branchItems.map(li => ({
      id: li.id,
      text: flat(li.textContent),
      topics: Array.from(li.querySelectorAll('code')).map(c => flat(c.textContent)),
      articles: li.querySelectorAll('article').length,
      interactive: li.querySelectorAll('a, button').length,
      copyLabel: flat(li.querySelector('button')?.textContent),
    })),
    branchArticles: document.querySelectorAll('#branches article').length,
    branchCopyButtons: branchItems.reduce((n, li) => n + Array.from(li.querySelectorAll('button')).filter(isCopy).length, 0),
    copyButtons: buttons.length,
    labels: buttons.map(b => flat(b.textContent)),
    flow: Array.from(document.querySelectorAll('#flow ol > li')).map(li => ({
      title: flat(li.querySelector('b')?.textContent),
      text: flat(li.textContent),
    })),
    bounty: !!document.getElementById('bounty'),
    bountyRows: bountyRows.length,
    bountyClaimRows: bountyClaimRows.length,
    aiRules: !!document.getElementById('ai-rules'),
    aiRuleTexts: Array.from(document.querySelectorAll('#ai-rules ul > li')).map(li => flat(li.textContent)),
    sectionOrder: order,
    openPrompts: Array.from(document.querySelectorAll('main details[open] pre')).map(p => p.textContent),
    closedPrompts: Array.from(document.querySelectorAll('main details:not([open]) pre')).map(p => p.textContent),
    hasHunt: !!document.getElementById('hunt'),
    hasSteps: !!document.getElementById('steps'),
    heroFlow: (() => { const a = Array.from(document.querySelectorAll('main a')).find(x => flat(x.textContent).includes('交了之后会怎样')); return a ? { href: a.getAttribute('href'), text: flat(a.textContent) } : null; })(),
    bodyText: flat(document.getElementById('main')?.textContent),
    path: location.pathname,
    search: location.search,
    bountyLinks: Array.from(document.querySelectorAll('main a[href="${RESULTS_BOUNTY_PATH}"]')).length,
    hash: location.hash,
  };
})()`;

const COPY_STATE = `(() => {
  const hero = Array.from(document.querySelectorAll('button')).find(b => b.textContent.includes('AI 参与 prompt') || b.textContent.includes('已复制'));
  return { copied: window.__copiedText || '', buttonText: hero ? hero.textContent.replace(/\\s+/g, ' ').trim() : '' };
})()`;

const COMMUNITY_STATE = `(() => {
  const main = document.getElementById('main');
  const flat = s => (s || '').replace(/\\s+/g, ' ').trim();
  const breakdowns = Array.from(document.querySelectorAll('#rank [data-score-breakdown]'));
  const scores = breakdowns.map(b => {
    const parts = Array.from(b.querySelectorAll('[data-kind]')).map(el => ({
      kind: el.getAttribute('data-kind') || '',
      points: Number(el.getAttribute('data-points')),
    }));
    const totalEl = b.querySelector('[data-score-total]');
    return {
      parts: parts.length,
      kinds: parts.map(p => p.kind),
      sum: parts.reduce((a, p) => a + (Number.isFinite(p.points) ? p.points : 0), 0),
      total: totalEl ? Number((totalEl.textContent || '').trim()) : null,
    };
  });
  const rankLinks = Array.from(document.querySelectorAll('#rank a[href^="${USER_PATH}?u="]'));
  // 早期贡献（early_points）只作荣誉：单独一行灰字，不进 [data-kind] 合计。
  const earlyRows = breakdowns.map(b => ({
    user: flat(b.closest('.leader-row')?.querySelector('.leader-name a > span:last-child')?.textContent),
    text: flat(b.textContent),
    kinds: Array.from(b.querySelectorAll('[data-kind]')).map(el => Number(el.getAttribute('data-points')) || 0),
  })).filter(r => r.text.includes('早期贡献'));
  const avatarImgs = Array.from(document.querySelectorAll('#rank img, #pioneers img'))
    .filter(img => (img.getAttribute('title') || '').startsWith('@'));
  const isAvatarSrc = src => src.startsWith('https://avatars.githubusercontent.com/') || src.startsWith('https://wsrv.nl/');
  const avatars = avatarImgs.filter(img => isAvatarSrc(img.getAttribute('src') || ''));
  return {
    rankUsers: rankLinks.length,
    rankUserHrefs: rankLinks.map(a => a.getAttribute('href')),
    rankUserTargets: rankLinks.map(a => decodeURIComponent(a.getAttribute('href') || '').slice(${USER_PATH.length + '?u='.length})),
    rankPioneerLinkedToGithub: document.querySelectorAll('#rank a[href^="https://github.com/"]').length,
    earlyRows,
    pioneers: document.querySelectorAll('#pioneers a[href^="https://github.com/"]').length,
    pioneerCards: document.querySelectorAll('#pioneers ul > li').length,
    pioneerBadgeImgs: document.querySelectorAll('#pioneers img[src*="badges/pioneer.svg"]').length,
    rankBadgeImgs: document.querySelectorAll('#rank img[src*="badges/pioneer.svg"]').length,
    scoreRows: breakdowns.length,
    scores,
    scoreRulesButton: !!Array.from(document.querySelectorAll('#rank button')).find(b => b.textContent.trim() === '计分规则' && b.getAttribute('aria-haspopup') === 'dialog'),
    avatars: avatars.length,
    avatarSrcs: avatars.map(img => img.getAttribute('src') || ''),
    avatarLoaded: avatars.filter(img => img.naturalWidth > 0).length,
    avatarBadSrc: avatarImgs.filter(img => !isAvatarSrc(img.getAttribute('src') || '')).map(img => img.getAttribute('src')),
    helpCards: document.querySelectorAll('#help article').length,
    helpTitles: Array.from(document.querySelectorAll('#help article h3')).map(h => (h.textContent || '').trim()),
    recommendHelpHref: (() => { const art = Array.from(document.querySelectorAll('#help article')).find(a => (a.querySelector('h3')?.textContent || '').trim() === '推荐论文'); const l = art ? art.querySelector('a[href^="${BASE}"]') : null; return l ? l.getAttribute('href') : ''; })(),
    claimsSection: !!document.getElementById('claims'),
    claimsTitle: (document.querySelector('#claims h2')?.textContent || '').trim(),
    claimsHeader: flat(document.querySelector('#claims-title')?.closest('section')?.firstElementChild?.textContent),
    claimsFirstRows: document.querySelectorAll('#claims [data-claim-list] [data-claim-row]').length,
    claimsAllText: (() => { const b = document.querySelector('#claims button[aria-haspopup="dialog"]'); return b ? flat(b.textContent) : ''; })(),
    relTimes: document.querySelectorAll('#claims [data-claim-list] [data-rel-time]').length,
    leaseLabels: Array.from(document.querySelectorAll('#claims [data-claim-list] [role=progressbar]')).map(el => el.getAttribute('aria-label') || ''),
    hasJoin: !!document.getElementById('join'),
    sectionIds: Array.from(document.querySelectorAll('#rank, #pioneers, #claims, #help')).map(s => s.id),
    hasNow: !!document.getElementById('now'),
    bodyText: main ? flat(main.textContent) : '',
  };
})()`;

const USER_STATE = `(() => {
  const flat = s => (s || '').replace(/\\s+/g, ' ').trim();
  const page = document.querySelector('[data-user-page]');
  const profile = document.querySelector('[data-user-profile]');
  const capsules = Array.from(document.querySelectorAll('#people button[data-user]'));
  const heat = document.querySelector('[data-heat]');
  const cells = heat ? Array.from(heat.querySelectorAll('[data-date]')) : [];
  const scroller = document.querySelector('.heat-scroll');
  const tip = document.querySelector('.heat-tip');
  const readouts = profile ? Array.from(profile.querySelectorAll('.readout')).map(el => ({
    value: flat(el.children[0]?.textContent),
    label: flat(el.children[1]?.textContent),
  })) : [];
  const partsLine = profile ? Array.from(profile.querySelectorAll('p')).map(p => flat(p.textContent)).find(t => t.startsWith('得分构成') || t.startsWith('还没有 Lean 得分')) || '' : '';
  const doing = Array.from(document.querySelectorAll('#doing [data-doing-row]'));
  const prog = document.querySelector('#progress [data-my-progress]');
  const progress = {
    section: !!document.getElementById('progress'),
    user: prog ? prog.getAttribute('data-my-progress') || '' : '',
    text: flat(document.getElementById('progress')?.textContent).slice(0, 400),
    tiles: prog ? Array.from(prog.querySelectorAll('.mp-tile-value')).map(el => flat(el.textContent)) : [],
    stations: prog ? Array.from(prog.querySelectorAll('.mp-pipeline .mp-node')).map(el => flat(el.textContent)) : [],
    papers: prog ? Array.from(prog.querySelectorAll('[data-progress-paper]')).map(el => el.getAttribute('data-progress-paper')) : [],
    duties: prog ? Array.from(prog.querySelectorAll('[data-duty]')).map(el => el.getAttribute('data-duty')) : [],
  };
  const dialog = document.querySelector('dialog.dialog-panel[open]');
  const dialogNav = dialog ? dialog.querySelector('[role="navigation"]') : null;
  return {
    page: !!page,
    path: location.pathname,
    search: location.search,
    hash: location.hash,
    h1: flat(document.querySelector('main h1')?.textContent),
    heroLede: flat(document.querySelector('main section p')?.textContent),
    profile: profile ? {
      name: profile.getAttribute('data-user-profile') || '',
      h2: flat(profile.querySelector('h2')?.textContent),
      title: profile.querySelector('h2 [title]')?.getAttribute('title') || '',
      text: flat(profile.textContent),
    } : null,
    capsules: capsules.map(b => ({ user: b.getAttribute('data-user') || '', pressed: b.getAttribute('aria-pressed') === 'true', text: flat(b.textContent) })),
    peopleHeader: flat(document.querySelector('#people-title')?.closest('section')?.firstElementChild?.textContent),
    peopleEmpty: !!Array.from(document.querySelectorAll('#people p')).find(p => flat(p.textContent).includes('没有匹配的用户')),
    readouts,
    partsLine,
    progress,
    hasHeatSection: !!document.getElementById('heat'),
    heatHeader: flat(document.querySelector('#heat-title')?.closest('section')?.firstElementChild?.textContent),
    heat: heat ? {
      cells: cells.length,
      levels: cells.map(c => Number(c.getAttribute('data-level'))),
      lastDate: cells.length ? cells[cells.length - 1].getAttribute('data-date') : '',
      lastPoints: cells.length ? Number(cells[cells.length - 1].getAttribute('data-points')) : null,
      aria: heat.getAttribute('aria-label') || '',
    } : null,
    scroller: scroller ? { scrollLeft: Math.round(scroller.scrollLeft), scrollWidth: scroller.scrollWidth, clientWidth: scroller.clientWidth } : null,
    tip: tip ? flat(tip.textContent) : '',
    hasDoingSection: !!document.getElementById('doing'),
    doingHeader: flat(document.querySelector('#doing-title')?.closest('section')?.firstElementChild?.textContent),
    doingRows: doing.map(r => ({ status: r.getAttribute('data-status') || '', text: flat(r.textContent), href: r.querySelector('a')?.getAttribute('href') || '' })),
    doingEmpty: !!Array.from(document.querySelectorAll('#doing p')).find(p => flat(p.textContent).includes('现在手上没有领着的论文')),
    allButton: (() => { const b = Array.from(document.querySelectorAll('#doing button[aria-haspopup="dialog"]')).find(x => flat(x.textContent).includes('查看全部')); return b ? flat(b.textContent) : ''; })(),
    drawer: dialog ? {
      title: flat(dialog.querySelector('h2')?.textContent),
      rows: dialog.querySelectorAll('[data-doing-row]').length,
      info: dialogNav ? flat(dialogNav.textContent) : '',
      empty: !!Array.from(dialog.querySelectorAll('p')).find(p => flat(p.textContent).includes('没有匹配的论文')),
    } : null,
  };
})()`;

const CLICK_FIRST_USER = "(() => { const b = document.querySelector('#people button[data-user]'); if (!b) return null; const user = b.getAttribute('data-user'); b.click(); return user; })()";

const CLICK_HEAT_TODAY = "(() => { const heat = document.querySelector('[data-heat]'); if (!heat) return false; const cells = heat.querySelectorAll('[data-date]'); const el = cells[cells.length - 1]; if (!el) return false; el.click(); return true; })()";

const CLICK_ME = "(() => { const b = Array.from(document.querySelectorAll('[data-user-profile] button')).find(x => (x.textContent || '').includes('这是我')); if (!b) return false; b.click(); return true; })()";

const CLICK_USER_ALL = "(() => { const b = Array.from(document.querySelectorAll('#doing button[aria-haspopup=\\\"dialog\\\"]')).find(x => (x.textContent || '').includes('查看全部')); if (!b) return false; b.click(); return true; })()";

const THEME_STATE = `(() => {
  const btn = document.querySelector('header button[aria-label^="切换到"]');
  return {
    theme: document.documentElement.dataset.theme,
    hasDark: document.documentElement.classList.contains('dark'),
    stored: localStorage.getItem('theme'),
    label: btn ? (btn.getAttribute('aria-label') || '') : '',
    pressed: btn ? (btn.getAttribute('aria-pressed') || '') : '',
    homeReady: document.querySelectorAll('.summary-figures .reading').length === 3,
  };
})()`;

const LEDGER_LAYOUT_STATE = `(() => {
  const rows = Array.from(document.querySelectorAll('main .ledger')).slice(0, 5);
  return rows.map(row => {
    const cs = getComputedStyle(row);
    const rr = row.getBoundingClientRect();
    const kids = Array.from(row.children).filter(el => getComputedStyle(el).display !== 'none');
    const title = row.querySelector('.ledger-title');
    const action = row.children[row.children.length - 1];
    const tr = title ? title.getBoundingClientRect() : null;
    const ar = action ? action.getBoundingClientRect() : null;
    return {
      display: cs.display,
      wrap: cs.flexWrap,
      kids: kids.length,
      inBounds: kids.every(el => { const r = el.getBoundingClientRect(); return r.left >= rr.left - 1 && r.right <= rr.right + 1; }),
      actionBelowTitle: !!(tr && ar) && ar.top >= tr.bottom - 2,
    };
  });
})()`;

const MOBILE_STATE = `(() => {
  const inner = window.innerWidth;
  const scrollWidth = document.documentElement.scrollWidth;
  const offenders = [];
  if (scrollWidth > inner + 1) {
    for (const el of document.querySelectorAll('body *')) {
      const r = el.getBoundingClientRect();
      if (r.right > inner + 1) {
        offenders.push(el.tagName.toLowerCase() + '.' + String(el.className || '').slice(0, 70));
        if (offenders.length >= 5) break;
      }
    }
  }
  return {
    path: location.pathname,
    search: location.search,
    hash: location.hash,
    inner,
    scrollWidth,
    bodyScrollWidth: document.body.scrollWidth,
    overflow: scrollWidth - inner,
    offenders,
  };
})()`;

/* ── 交互 helper 表达式 ─────────────────────────────────── */

const searchFill = (scope, value) => `(() => {
  const input = document.querySelector(${JSON.stringify(scope)});
  if (!input) return null;
  const setter = Object.getOwnPropertyDescriptor(HTMLInputElement.prototype, 'value').set;
  setter.call(input, ${JSON.stringify(value)});
  input.dispatchEvent(new Event('input', { bubbles: true }));
  return input.value;
})()`;

const CLICK_FILTER = label => `(() => {
  const scope = document.getElementById('archive');
  if (!scope) return false;
  const btn = Array.from(scope.querySelectorAll('button[aria-pressed]')).find(b => b.textContent.includes(${JSON.stringify(label)}));
  if (!btn) return false;
  btn.click();
  return true;
})()`;

const CLICK_FIRST_RESULT = "(() => { const row = document.querySelector('#archive .ledger'); if (!row) return false; row.click(); return true; })()";

const BOUNTY_TITLE_STATE = `(() => { const row = document.querySelector('#bounty .ledger:not(.ledger-spot)'); const a = row ? row.querySelector('a[href^="https://arxiv.org/abs/"]') : null; return a ? { href: a.getAttribute('href'), target: a.getAttribute('target'), rel: a.getAttribute('rel') } : null; })()`;

const RESULTS_TITLE_STATE = `(() => { const row = document.querySelector('#archive .ledger'); const a = row ? row.querySelector('a[href^="https://arxiv.org/abs/"]') : null; return a ? { href: a.getAttribute('href'), target: a.getAttribute('target'), rel: a.getAttribute('rel') } : null; })()`;

const CLICK_RESULTS_TITLE = `(() => { const row = document.querySelector('#archive .ledger'); const a = row ? row.querySelector('a[href^="https://arxiv.org/abs/"]') : null; if (!a) return null; const block = (e) => e.preventDefault(); document.addEventListener('click', block, { capture: true, once: true }); a.dispatchEvent(new MouseEvent('click', { bubbles: true, cancelable: true })); return { dialog: !!document.querySelector('dialog.dialog-panel[open]'), hash: location.hash }; })()`;

const CLICK_RESULTS_REPORT = "(() => { const row = document.querySelector('#archive .ledger'); const btn = row ? row.querySelector('button[aria-haspopup=\"dialog\"]') : null; if (!btn) return false; btn.click(); return true; })()";

const CLICK_RESULTS_NEXT = "(() => { const scope = document.getElementById('archive'); if (!scope) return false; const btn = Array.from(scope.querySelectorAll('button')).find(b => b.textContent.includes('下一页')); if (!btn || btn.disabled) return false; btn.click(); return true; })()";

const CLICK_FINDINGS_NEXT = "(() => { const scope = document.querySelector('main'); if (!scope) return false; const btn = Array.from(scope.querySelectorAll('button')).find(b => b.textContent.includes('下一页')); if (!btn || btn.disabled) return false; btn.click(); return true; })()";

/** 展开论文页底部折叠的「旧流程档案」（点 summary，和用户操作一致）。 */
const OPEN_ARCHIVE = "(() => { const d = document.querySelector('details#archive'); if (!d) return false; if (!d.open) d.querySelector(':scope > summary').click(); return d.open; })()";

const CLOSE_DRAWER = "(() => { const btn = document.querySelector('dialog.dialog-panel[open] button[aria-label=\"关闭\"]'); if (!btn) return false; btn.click(); return true; })()";

const CLICK_COPY_HERO = "(() => { const btn = Array.from(document.querySelectorAll('button')).find(b => b.textContent.includes('复制 AI 参与 prompt')); if (!btn) return false; btn.click(); return true; })()";

const CLIPBOARD_MOCK = "(() => { Object.defineProperty(navigator, 'clipboard', { configurable: true, value: { writeText: async (text) => { window.__copiedText = String(text); return undefined; } } }); return true; })()";

const EXPAND_HISTORY = `(() => { const d = ${HISTORY_DETAILS_JS}; if (!d) return false; if (!d.open) { const s = d.querySelector(':scope > summary'); if (!s) return false; s.click(); } return true; })()`;

const CONFIRMED_TITLE_STATE = `(() => { const d = document.querySelector('details[id^="paper-"]'); const a = d ? d.querySelector('summary a[href^="https://arxiv.org/abs/"]') : null; return a ? { href: a.getAttribute('href'), target: a.getAttribute('target'), rel: a.getAttribute('rel'), marker: (a.textContent || '').includes('↗'), open: d.open } : null; })()`;

const CLICK_CONFIRMED_TITLE = `(() => { const d = document.querySelector('details[id^="paper-"]'); const a = d ? d.querySelector('summary a[href^="https://arxiv.org/abs/"]') : null; if (!a) return null; const before = d.open; const block = (e) => e.preventDefault(); document.addEventListener('click', block, { capture: true, once: true }); a.dispatchEvent(new MouseEvent('click', { bubbles: true, cancelable: true })); return { before, after: d.open }; })()`;

const TOGGLE_CONFIRMED = `(() => { const d = document.querySelector('details[id^="paper-"]'); if (!d) return null; d.querySelector('summary').click(); return { open: d.open }; })()`;

const HISTORY_TITLE_STATE = `(() => { const h = ${HISTORY_DETAILS_JS}; if (!h) return null; const g = h.querySelector('details'); const a = g ? g.querySelector('summary a[href^="https://arxiv.org/abs/"]') : null; return a ? { href: a.getAttribute('href'), target: a.getAttribute('target'), rel: a.getAttribute('rel'), marker: (a.textContent || '').includes('↗'), open: g.open } : null; })()`;

const CLICK_HISTORY_TITLE = `(() => { const h = ${HISTORY_DETAILS_JS}; if (!h) return null; const g = h.querySelector('details'); const a = g ? g.querySelector('summary a[href^="https://arxiv.org/abs/"]') : null; if (!a) return null; const before = g.open; const block = (e) => e.preventDefault(); document.addEventListener('click', block, { capture: true, once: true }); a.dispatchEvent(new MouseEvent('click', { bubbles: true, cancelable: true })); return { before, after: g.open }; })()`;

const TOGGLE_HISTORY_GROUP = `(() => { const h = ${HISTORY_DETAILS_JS}; if (!h) return null; const g = h.querySelector('details'); if (!g) return null; g.querySelector('summary').click(); return { open: g.open }; })()`;

const CLICK_COMMUNITY_ALL = "(() => { const btn = Array.from(document.querySelectorAll('#rank button')).find(b => b.textContent.includes('查看全部')); if (!btn) return false; btn.click(); return true; })()";

/** 抽屉出场动效 170ms + 兜底 220ms，给到 2s 仍未消失即视为关闭路径卡住。 */
const DRAWER_CLOSE_TIMEOUT = 2000;

const FOCUS_AND_CLICK_FIRST_BOUNTY = `(() => {
  const row = document.querySelectorAll('#bounty .ledger:not(.ledger-spot)')[0];
  if (!row) return null;
  const btn = Array.from(row.querySelectorAll('button')).find(b => b.textContent.replace(/\\s+/g, ' ').trim() === '领题 prompt');
  if (!btn) return null;
  const id = (row.querySelector('.num')?.textContent || '').trim();
  btn.focus();
  btn.click();
  return { id, aria: btn.getAttribute('aria-label') || '', focused: document.activeElement === btn };
})()`;

const CLAIM_DRAWER_STATE = `(() => {
  const d = document.querySelector('dialog.dialog-panel[open]');
  if (!d) return { open: false };
  const prompt = d.querySelector('.prompt-box');
  const copy = Array.from(d.querySelectorAll('button')).find(b => b.textContent.includes('复制这段 prompt'));
  return {
    open: true,
    state: d.getAttribute('data-state'),
    label: d.getAttribute('aria-label') || '',
    title: (d.querySelector('h2')?.textContent || '').trim(),
    titleLink: (() => { const a = d.querySelector('h3 a[href^="https://arxiv.org/abs/"]'); return a ? { href: a.getAttribute('href'), target: a.getAttribute('target'), marker: (a.textContent || '').includes('↗') } : null; })(),
    prompt: prompt ? prompt.textContent : '',
    hasCopy: !!copy,
  };
})()`;

const CLICK_CLAIM_COPY = "(() => { const d = document.querySelector('dialog.dialog-panel[open]'); if (!d) return false; const btn = Array.from(d.querySelectorAll('button')).find(b => b.textContent.includes('复制这段 prompt')); if (!btn) return false; btn.click(); return true; })()";

const CLICK_QQ = `(() => { const btn = document.querySelector('footer button[aria-label="复制 QQ 群号 832636034"]'); if (!btn) return false; window.__copiedText = ''; btn.click(); return true; })()`;

const CLICK_SCORE_RULES = "(() => { const btn = Array.from(document.querySelectorAll('#rank button')).find(b => b.textContent.trim() === '计分规则' && b.getAttribute('aria-haspopup') === 'dialog'); if (!btn) return false; btn.focus(); btn.click(); return true; })()";

const SCORE_RULES_DRAWER_STATE = `(() => {
  const d = document.querySelector('dialog.dialog-panel[open]');
  if (!d) return { open: false };
  return {
    open: true,
    label: d.getAttribute('aria-label') || '',
    title: (d.querySelector('h2')?.textContent || '').trim(),
    rows: d.querySelectorAll('table tbody tr').length,
    cells: Array.from(d.querySelectorAll('table tbody tr')).map(tr => Array.from(tr.querySelectorAll('td')).map(td => td.textContent.replace(/\\s+/g, ' ').trim())),
    text: d.textContent.replace(/\\s+/g, ' ').trim(),
  };
})()`;

const CLAIMS_DRAWER_STATE = `(() => {
  const dlg = document.querySelector('dialog.dialog-panel[open]');
  if (!dlg) return null;
  const nav = dlg.querySelector('[role="navigation"]');
  return {
    title: (dlg.querySelector('h2')?.textContent || '').trim(),
    rows: dlg.querySelectorAll('[data-claim-row]').length,
    info: nav ? (nav.textContent || '').replace(/\\s+/g, ' ').trim() : '',
    hasSearch: !!dlg.querySelector('input[type=search]'),
  };
})()`;

const HEADER_STATE = `(() => {
  const qq = document.querySelector('footer button[aria-label="复制 QQ 群号 832636034"]');
  return {
    qq: !!qq,
    qqLabel: qq ? (qq.getAttribute('aria-label') || '') : '',
    qqText: qq ? qq.textContent.replace(/\\s+/g, ' ').trim() : '',
    github: !!document.querySelector('footer a[href^="https://github.com/"]'),
    themeBtn: !!document.querySelector('header button[aria-label^="切换到"]'),
    scrollProgress: !!document.querySelector('header .scroll-progress'),
    copied: window.__copiedText || '',
  };
})()`;

/* ── 套件 ───────────────────────────────────────────────── */

async function runSuite(name, fn) {
  pageErrors.length = 0;
  try {
    await fn();
  } catch (e) {
    const extra = pageErrors.length ? '；页面错误：' + pageErrors.slice(-3).join(' | ') : '';
    check(name + ' 页面套件', false, (e && e.message ? e.message : String(e)) + extra);
  }
  check(name + ' 页面无未捕获错误 / console.error', pageErrors.length === 0, pageErrors.slice(-3).join(' | '));
}

async function suiteRoutes() {
  for (const route of ROUTES) {
    const label = route.path ? '/' + route.path : '/';
    await goPath(route.path, route.ready, route.name + ' 路由加载');
    const state = await evaluate(ROUTE_STATE);
    check('路由 ' + label + ' 页面标题', state.h1.includes(route.title), { h1: state.h1.slice(0, 140), expected: route.title });
    check('路由 ' + label + ' 导航 aria-current' + (route.me ? '（主导航无高亮，页头「我的」图标高亮）' : ''),
      state.active === route.label && (route.me ? state.meCurrent === 'page' : state.meCurrent === ''),
      { active: state.active, expected: route.label, meCurrent: state.meCurrent });
    check('路由 ' + label + ' 地址是正式路径、不带 # 与查询',
      state.path === BASE + route.path && state.search === '' && state.hash === '',
      { path: state.path, search: state.search, hash: state.hash });
    check('路由 ' + label + ' document.title 为「' + route.docTitle + '」', state.title === route.docTitle, { title: state.title, expected: route.docTitle });
  }
  // 路由进入动画只在客户端换页时播放：从 /user 点导航到「论文」，而不是整页导航。
  const navClicked = await evaluate("(() => { const a = Array.from(document.querySelectorAll('nav[aria-label=\"主导航\"] a')).find(x => x.textContent.trim() === '论文'); if (!a) return false; a.click(); return true; })()");
  await waitFor('论文路由加载（客户端换页）', async () => (await evaluate(READY_LEAN_PAGE)) === true, NAV_TIMEOUT);
  check('导航进论文页时折叠行不提前排版所有命题',
    await evaluate("!document.querySelector('#lean details .claim-body')"))
  const navState = await evaluate("(() => { const me = document.querySelector('header a[aria-label=\"我的\"]'); return { routeEnter: !!document.querySelector('main .route-enter'), navLinks: Array.from(document.querySelectorAll('nav[aria-label=\"主导航\"] .nav-link')).map(a => a.textContent.trim()), navHrefs: Array.from(document.querySelectorAll('nav[aria-label=\"主导航\"] .nav-link')).map(a => a.getAttribute('href')), me: me ? { href: me.getAttribute('href'), inNav: !!me.closest('nav'), current: me.getAttribute('aria-current') || '' } : null, active: (document.querySelector('nav[aria-label=\"主导航\"] a[aria-current=\"page\"]')?.textContent || '').trim(), title: document.title }; })()");
  check('从导航点进论文页后主内容启用 .route-enter 进入动画（首屏不播见主题套件）',
    navClicked === true && navState.routeEnter === true, { clicked: navClicked, routeEnter: navState.routeEnter });
  const chapter = await evaluate(`({
    heading: !!document.querySelector('.chapter-heading .chapter-mark'),
    next: document.querySelector('.next-chapter a')?.getAttribute('href'),
    direction: document.querySelector('main > [data-flow]')?.dataset.flow,
  })`);
  check('论文页有章节标记、转场方向和直达问题证据的入口',
    chapter.heading && chapter.next === FINDINGS_PATH && ['forward', 'back'].includes(chapter.direction), chapter);
  check('导航 6 项且顺序为 首页/看板/加入/问题/论文/贡献榜（链接是正式路径，不含 #）',
    navState.navLinks.join('|') === NAV_NAMES
      && navState.navHrefs.join('|') === [APP_HOME, BASE + 'dashboard', BASE + 'join', BASE + 'findings', BASE + 'results', BASE + 'community'].join('|')
      && navState.navHrefs.every(href => href.indexOf('#') < 0),
    { labels: navState.navLinks, hrefs: navState.navHrefs });
  check('「我的」是页头头像图标链接（aria-label=我的，href=/user，不在主导航里）',
    !!navState.me && navState.me.href === USER_PATH && navState.me.inNav === false && navState.me.current === '',
    navState.me);
  check('/results 当前导航项「论文」高亮且 title 为「' + seoTitle('results') + '」',
    navState.active === '论文' && navState.title === seoTitle('results'),
    { active: navState.active, title: navState.title });

  // 旧路由：/lean（含查询）→ /results（查询原样带上）；/recommend → /join?section=recommend。
  // 构建期先生成 lean.html / recommend.html 的 noindex 跳转页，preview 与 GitHub Pages 都会先落到它。
  await goUrl(appUrl + 'lean');
  const leanRedirect = await waitFor('/lean 跳到 /results', async () => {
    const s = await evaluate("(() => ({ path: location.pathname, search: location.search, hash: location.hash, ready: (" + READY_PAPERS_BASE + ") }))()");
    return s.path === RESULTS_PATH && s.search === '' && s.hash === '' && s.ready ? s : null;
  }, NAV_TIMEOUT);
  check('/lean 跳到 /results 并显示 Lean 命题列表', leanRedirect.path === RESULTS_PATH && leanRedirect.hash === '' && leanRedirect.ready === true, leanRedirect);
  const leanPaper = expected.leanFirstPaper;
  await goUrl(appUrl + 'lean?paper=' + leanPaper);
  const leanQuery = await waitFor('/lean?paper= 跳到 /results?paper=', async () => {
    const s = await evaluate("(() => ({ path: location.pathname, search: location.search, hash: location.hash, q: document.querySelector('#lean input[type=search]')?.value ?? null }))()");
    return s.path === RESULTS_PATH && s.search === '?paper=' + leanPaper && s.hash === '' && s.q === leanPaper ? s : null;
  }, NAV_TIMEOUT);
  check('/lean?paper=… 跳到 /results?paper=…（查询保留，搜索框带上论文号）',
    leanQuery.search === '?paper=' + leanPaper && leanQuery.q === leanPaper, leanQuery);
  await goUrl(appUrl + 'recommend');
  const recRedirect = await waitFor('/recommend 跳到 /join?section=recommend', async () => {
    const s = await evaluate("(() => ({ path: location.pathname, search: location.search, hash: location.hash, ready: (" + READY_RECOMMEND + "), active: (document.querySelector('nav[aria-label=\"主导航\"] a[aria-current=\"page\"]')?.textContent || '').trim() }))()");
    return s.path === JOIN_PATH && s.search === '?section=recommend' && s.hash === '' && s.ready ? s : null;
  }, NAV_TIMEOUT);
  check('/recommend 跳到 /join?section=recommend，推荐区块在加入页，导航高亮「加入」',
    recRedirect.search === '?section=recommend' && recRedirect.ready === true && recRedirect.active === '加入', recRedirect);
}

async function suiteHome() {
  // F14：首页不再含 Lean 区块；用全新文档验证首页不请求 data/lean.json。
  await goUrl('about:blank');
  networkRequests.length = 0;
  await goUrl(appUrl);
  await waitFor('首页就绪（无 Lean 区块）', async () => (await evaluate(READY_HOME)) === true, NAV_TIMEOUT);
  await waitFor('首页数据请求', async () => networkRequests.some(u => u.indexOf('/data/overview.json') >= 0), 15000);
  await sleep(300);
  const homeData = Array.from(new Set(networkRequests.filter(u => u.indexOf('/data/') >= 0).map(u => u.split('/data/')[1].replace('.json', ''))));
  check('首页不请求 lean 数据（lean.json / lean_list.json / lean_text.json）', !homeData.some(n => n === 'lean' || n === 'lean_list' || n === 'lean_text'), homeData);

  const cover = await evaluate(`(() => {
    const intro = document.querySelector('.audit-cover');
    const stats = document.querySelector('.home-summary');
    return {
      links: intro?.querySelectorAll('a').length,
      evidence: intro?.querySelector('.action-alt')?.getAttribute('href'),
      steps: document.querySelectorAll('#method h3 button[aria-controls]').length,
      chapters: Array.from(document.querySelectorAll('.overview > .wrap > :is(#purpose,#method,#journey,#progress)'), e => e.id || 'stats'),
      journey: document.querySelector('.method-next')?.getAttribute('aria-controls'),
      stops: document.querySelectorAll('#journey li a').length,
      join: intro?.querySelector('.cover-actions a')?.getAttribute('href'),
      dashboard: stats?.querySelector('.summary-dashboard')?.getAttribute('href'),
      counts: Array.from(stats.querySelectorAll('.summary-figures .sr-only'), e => e.textContent),
      details: !!document.querySelector('.overview-data, #directions, #pool, #desk-ai, #next-paper'),
      action: intro?.querySelector('.cover-next')?.getAttribute('aria-controls'),
      published: stats?.querySelector('a[href*="stage=published"]')?.getAttribute('href'),
      next: intro?.nextElementSibling?.contains(stats),
      below: stats?.getBoundingClientRect().top + scrollY >= innerHeight - 1,
      background: getComputedStyle(intro).backgroundImage,
    };
  })()`);
  check('首页介绍平台与公开证据，审计流程和统计在首屏下方',
    cover.links === 2 && cover.action === 'purpose' && cover.steps === 3 && cover.journey === 'journey'
      && cover.chapters.join(',') === 'purpose,method,journey,progress'
      && cover.stops === 4 && cover.join === JOIN_PATH && cover.dashboard === BASE + 'dashboard'
      && cover.evidence === FINDINGS_PATH + '?stage=published' && cover.next && cover.below
      && cover.published === FINDINGS_PATH + '?stage=published' && cover.background === 'none', cover);
  const summary = [expected.readouts[0], expected.readouts[1], Number(expected.stages.published).toLocaleString('en-US')];
  check('首页只保留三项关键数字，统计明细移入看板',
    !cover.details && cover.counts.join('|') === summary.join('|'), { counts: cover.counts, summary });
  for (const [button, slide] of [['last', '1'], ['first', '0']]) {
    await evaluate("document.querySelector('#method .art-controls button:" + button + "-of-type').click(); 1");
    await waitFor('切换复核图解', () => evaluate("document.querySelector('.method-scene svg').dataset.step === '" + slide + "'"));
    check('图解与展开项同步 ' + slide,
      await evaluate("document.querySelector('#method-step-" + slide + "').inert === false"));
  }
  for (const step of [1, 2, 0]) {
    await evaluate("document.querySelectorAll('#method h3 button')[" + step + "].click(); 1");
    const opened = await evaluate("Array.from(document.querySelectorAll('#method .step-answer:not([inert])'), e => e.id)");
    check('复核图解只展开选中步骤 ' + (step + 1), opened.length === 1 && opened[0] === 'method-step-' + step, opened);
  }

  const figures = () => evaluate("Array.from(document.querySelectorAll('#progress .reading'), n => n.textContent)");
  const reduced = await evaluate("matchMedia('(prefers-reduced-motion: reduce)').matches");
  const before = await figures();
  if (!reduced) check('关键数字在进入视口前从 0 开始', before.every(v => v === '0'), before);
  await evaluate("document.querySelector('.summary-figures').scrollIntoView({ block: 'center', behavior: 'instant' })");
  await waitFor('关键数字在滚动后显示最终值', async () => (await figures()).join('|') === summary.join('|'), 5000);
  check('最终读数与无障碍文本一致', (await figures()).join('|') === cover.counts.join('|'), summary);
  await evaluate("window.scrollTo({top:0,behavior:'instant'})");
  await sleep(90);
  await evaluate("document.querySelector('#progress').scrollIntoView({block:'center',behavior:'instant'})");
  await sleep(120);
  check('返回同一区块不会重新归零', (await figures()).join('|') === summary.join('|'), await figures());

  const signature = await evaluate(`(() => {
    const link = document.querySelector('.footer-summary .desk-wordmark');
    link.scrollIntoView({ block: 'center', behavior: 'instant' });
    const r = link.getBoundingClientRect();
    return { x: r.left + 12, y: r.top + r.height / 2 };
  })()`);
  const peek = () => evaluate("!!document.querySelector('.footer-peek')");
  check('页尾正常阅读时不展示彩蛋', !await peek());
  await cdp.send('Input.dispatchMouseEvent', { type: 'mouseMoved', ...signature });
  await sleep(300);
  check('短暂悬停没有触发彩蛋', !await peek());
  await waitFor('停留后显示奶蛙探头原图', () => evaluate("document.querySelector('.footer-peek img')?.naturalWidth === 512"), 5000);
  const picture = () => evaluate(`(() => {
    const button = document.querySelector('.footer-peek');
    const img = button.querySelector('img');
    const style = getComputedStyle(img);
    return { src: img.src, label: button.getAttribute('aria-label'), alone: button.childElementCount === 1,
      whole: img.naturalWidth === img.naturalHeight && img.clientHeight === img.clientWidth
        && style.clipPath === 'none' && style.filter === 'none' && style.transform === 'none' };
  })()`);
  const side = await picture();
  check('只显示完整探头原图', side.alone && side.whole && side.label === '叫一下奶蛙', side);
  await evaluate("document.querySelector('.footer-peek').click(); 1");
  const guest = () => evaluate(`(() => {
    const scene = document.querySelector('.naiwa-visit[open]')
    const img = scene?.querySelector('img[data-current]')
    if (!img) return null
    const box = scene.getBoundingClientRect()
    return {
      modal: scene.matches(':modal'), taps: Number(scene.dataset.taps), src: img.src,
      fullscreen: box.height >= innerHeight - 1 && box.width >= document.documentElement.clientWidth - 1,
      whole: img.naturalWidth > 0 && img.naturalHeight > 0
        && getComputedStyle(img).objectFit === 'contain' && getComputedStyle(img).filter === 'none',
      eye: !!scene.querySelector('.naiwa-eye'), close: !!scene.querySelector('.naiwa-close'),
    }
  })()`)
  const shown = new Set([side.src])
  for (const [tap, label] of ['侧眼', '看书', '记笔记'].entries()) {
    const frame = await waitFor(label + '原图就绪', async () => {
      const g = await guest()
      return g && g.taps === tap && g.whole && !shown.has(g.src) ? g : null
    }, 5000)
    check('全屏彩蛋 · ' + label, frame.modal && frame.fullscreen && frame.eye && frame.close && !await peek(), frame)
    shown.add(frame.src)
    await evaluate("document.querySelector('.naiwa-scene').click(); 1")
  }
  await waitFor('第三次点击后退场', () => evaluate("!document.querySelector('.naiwa-visit')"), 1800)
  check('退场后保留阅读位置和焦点', await evaluate("document.activeElement?.matches('.home-signature') && scrollY > 0"))
  await cdp.send('Input.dispatchMouseEvent', { type: 'mouseMoved', x: 1, y: 1 });

  await evaluate("document.querySelector('.summary-dashboard').click(); 1");
  await waitFor('从首页打开数据看板', () => evaluate(READY_DASHBOARD), NAV_TIMEOUT);
  check('看板包含论文分布标题及筛选栏，不含首页彩蛋',
    await evaluate("!!document.querySelector('#pool .insights-toolbar select') && !document.querySelector('.home-signature')"));
  // 方向行的在做者头像是视口懒加载，先滚到方向区再等至少一张进 DOM。
  await evaluate("document.getElementById('directions').scrollIntoView({ block: 'center', behavior: 'auto' }); 1");
  await waitFor('看板方向头像加载', async () => (await evaluate("document.querySelectorAll('#directions img[title^=\"@\"]').length")) >= 1, 15000);
  const d = await evaluate(DASHBOARD_STATE);

  const values = d.readouts.map(r => r.value);
  const labels = d.readouts.map(r => r.label);
  check('看板 6 个读数与 data 推导一致（已审/写成 Lean/找到问题/等人来领/参与者/先驱者）',
    d.readouts.length === 6 && values.every((v, i) => v === expected.readouts[i])
      && labels.join('|') === '已审论文|Lean 命题|问题论文|可领取论文|参与者|审计先驱',
    { actual: values, expected: expected.readouts, labels });

  const st = expected.stages;
  const stageNums = [st.total, st.published, st.pending].concat(st.early > 0 ? [st.early] : []).concat(expected.misprints > 0 ? [expected.misprints] : []).map(n => Number(n).toLocaleString('en-US'));
  check('看板读数下有链到 /findings 的分阶段行：已公示（含早期结果）/ 等 AI 复核（+ 只有笔误），没有「公示中」',
    !!d.stageLink && d.stageLink.nums.join(',') === stageNums.join(',')
      && ['已公示', '等 AI 复核'].every(t => d.stageLink.text.includes(t)) && !d.stageLink.text.includes('公示中')
      && (st.early > 0 ? d.stageLink.text.includes('含早期结果') : true)
      && (expected.misprints > 0 ? d.stageLink.text.includes('只有笔误或轻微问题') : true),
    { link: d.stageLink, expected: stageNums });

  await evaluate("document.querySelector('#pool .matrix-view').click(); 1");
  await waitFor('审计池切到表格视图', () => evaluate("!!document.querySelector('#pool-table:not([hidden])') && !document.querySelector('#pool canvas')"));
  const segs = await evaluate("Array.from(document.querySelectorAll('#pool .matrix-strip span'), el => el.style.width)");
  const widths = segs.map(w => parseFloat(w));
  check('审计池表格包含四段比例，宽度之和为百分之百',
    widths.length === 4 && Math.abs(widths.reduce((a, b) => a + b, 0) - 100) < .01, segs);
  const tableNums = await evaluate("Array.from(document.querySelectorAll('#pool-table tbody tr'), el => el.querySelector('td').textContent.trim())");
  check('分组表格与网格图例各组数字一致', tableNums.join(',') === d.legend.slice(0, 4).join(','), tableNums);
  await evaluate("document.querySelector('#pool .matrix-view').click(); 1");
  await waitFor('返回审计池网格', () => evaluate("!!document.querySelector('#pool canvas') && !!document.querySelector('#pool-table[hidden]')"));

  const legendNums = d.legend.map(n => Number(String(n).replace(/,/g, '')));
  check('看板网格图例：已审+进行中+可领取+其他 = 审计池共 N 篇 = tasks 数，各项与 data 一致',
    d.legend.length === 5 && d.legendTotal === expected.homeTotal
      && ['已审', '进行中', '可领取', '其他', '审计池共'].every(t => d.legendText.includes(t))
      && legendNums.slice(0, 4).join(',') === [expected.pool.audited, expected.pool.doing, expected.pool.open, expected.pool.other].join(',')
      && legendNums.slice(0, 4).reduce((a, b) => a + b, 0) === legendNums[4]
      && d.legendTotal === legendNums[4],
    { legend: d.legend, text: d.legendText, total: d.legendTotal, expectedTotal: expected.homeTotal, expected: expected.pool });

  check('看板方向区是 ' + expected.directions + ' 条紧凑进度行：进度条 + 领一篇 + 「N 篇有问题」+ 在做人数/头像',
    d.dirRows === expected.directions && d.dirJoinLinks === d.dirRows && d.dirCopyButtons === 0
      && d.dirIssues.length === expected.directionIssues && d.dirIssues.every(t => /^[0-9,]+ 篇有问题$/.test(t))
      && d.dirDoing.length === d.dirRows && d.dirDoing.every(l => /在做$/.test(l))
      && d.dirAvatars >= 1,
    { rows: d.dirRows, joinLinks: d.dirJoinLinks, issues: d.dirIssues, doing: d.dirDoing, avatars: d.dirAvatars });
  check('看板每条方向行的说明、「N 篇有问题」与「已审 X · 可领 Y」与 data 推导一致',
    d.dirDetail.length === expected.dirStats.length
      && d.dirDetail.every((row, i) => row.desc === expected.dirStats[i].desc
        && row.issues === expected.dirStats[i].issues && row.stats === expected.dirStats[i].stats),
    { actual: d.dirDetail, expected: expected.dirStats });

  // 三个指标都以本方向总篇数为分母。检查最终呈现的条长，防止再次按各列最大值缩放。
  for (const [metric, caption] of [['audited', '已审占比'], ['problems', '问题论文占比'], ['open', '可领取占比']]) {
    const bars = await evaluate(`(async () => {
      const section = document.getElementById('directions');
      section.querySelector('input[value="${metric}"]').click();
      await new Promise(requestAnimationFrame);
      await Promise.allSettled(section.getAnimations({subtree: true}).map(a => a.finished));
      return Array.from(section.querySelectorAll('[role="progressbar"]'), bar => ({
        label: bar.getAttribute('aria-label'),
        text: bar.innerText,
        width: bar.querySelector('.progress-fill').getBoundingClientRect().width,
        track: bar.querySelector('.topic-track').getBoundingClientRect().width,
      }));
    })()`);
    check('方向进度的' + caption + '与该方向总篇数一致，标签、百分比和色条同步切换',
      bars.length === expected.dirStats.length && bars.every((bar, i) => {
        const row = expected.dirStats[i];
        const ratio = row.total ? row[metric] / row.total : 0;
        const text = row.total ? (100 * row[metric] / row.total).toFixed(1) + '%' : '—';
        return bar.label.includes(caption) && bar.text.includes(caption) && bar.text.includes(text)
          && bar.track > 0 && Math.abs(bar.width - bar.track * ratio) <= 1;
      }), bars);
  }

  check('看板不再渲染 Lean 命题区块，读数面板有指向 /results（论文 · 每篇写成了哪些 Lean 命题）的入口、没有 /lean 链接',
    d.leanSection === false && d.leanLink === false && d.resultsLink.includes('论文 · 每篇写成了哪些 Lean 命题'),
    { leanSection: d.leanSection, leanLink: d.leanLink, resultsLink: d.resultsLink });

  check('看板最新确认只列 desk 来源、不是笔误的前 2 条，且每条「证据与详情 →」链到 /findings?paper=…',
    d.previewFindings === Math.min(2, expected.deskFindings.length)
      && d.previewIds.join(',') === expected.deskFindings.slice(0, 2).join(',')
      && d.previewLinks === d.previewFindings,
    { findings: d.previewFindings, ids: d.previewIds, expected: expected.deskFindings.slice(0, 2), links: d.previewLinks });

  check('看板最新确认标题是 arXiv 链接（target=_blank、rel=noreferrer、带 ↗）',
    d.confirmedTitleLinks === d.previewFindings && d.confirmedTitleOk === true,
    { links: d.confirmedTitleLinks, ok: d.confirmedTitleOk });

  check('看板不再渲染赏金榜，区块顺序为最新确认 → 方向进度，且有 /results?section=bounty 入口',
    d.bounty === false && d.joinBountyLink === true && d.sectionOrder.join(',') === 'confirmed,directions',
    { bounty: d.bounty, joinBountyLink: d.joinBountyLink, order: d.sectionOrder });

  check('看板不再渲染 Lean 命题/四步机制与旧英文小标签',
    d.oldSections.length === 0 && d.details === 0 && d.leanSection === false
      && !['四步机制', 'PROTOCOL', 'LATEST VERDICTS', 'SIX DISCIPLINES', 'BOUNTY BOARD', 'LEAN FORMS'].some(t => d.bodyText.includes(t)),
    { oldSections: d.oldSections, details: d.details, leanSection: d.leanSection, text: d.bodyText.slice(0, 200) });

  const deckLink = () => evaluate("document.querySelector('#next-paper [aria-live] .paper-link')?.href");
  const first = await deckLink();
  if (first) {
    await evaluate("document.querySelectorAll('#next-paper .deck-controls button')[1].click(); 1");
    const second = await deckLink();
    check('翻页显示另一篇可领取论文', !!second && first !== second, second);
    await evaluate("document.querySelector('#next-paper .deck-controls button').click(); 1");
    check('翻回原论文且未触发领取', await deckLink() === first && !await evaluate("!!document.querySelector('dialog[open]')"), first);
  }
  check('document.title 为站点标题', d.docTitle.includes('Paper Audit Desk'), d.docTitle);

  // 审计台 AI 待办：接近视口才加载 lean.json；按快慢两条车道分组，空的类折叠成一行、不占一行。
  await evaluate("document.getElementById('desk-ai').scrollIntoView({ block: 'center', behavior: 'auto' }); 1");
  await waitFor('看板审计台 AI 待办加载', async () => (await evaluate("document.querySelectorAll('#desk-ai [data-lane]').length")) === 2, 20000);
  const ai = await evaluate(`(() => {
    const num = (t) => Number(String(t || '').replace(/[^0-9]/g, '')) || 0;
    const lanes = Array.from(document.querySelectorAll('#desk-ai [data-lane]')).map(sec => ({
      key: sec.getAttribute('data-lane'),
      total: num(sec.querySelector('h3 b')?.textContent),
      rows: Array.from(sec.querySelectorAll('ol > li > button')).map(b => num(b.querySelector('.text-xl')?.textContent)),
      idle: (sec.querySelector('[data-idle]')?.textContent || '').trim(),
    }));
    return { lanes, total: num(document.querySelector('#desk-ai .readout-value')?.textContent) };
  })()`);
  check('看板审计台 AI 待办分快、慢两条车道；只列有活的类，空的折叠成一行；各车道件数之和 = 总读数',
    ai.lanes.map(l => l.key).join(',') === 'fast,slow'
      && ai.lanes.every(l => l.rows.every(n => n > 0) && l.rows.reduce((a, b) => a + b, 0) === l.total)
      && ai.lanes.every(l => l.rows.length + (l.idle ? 1 : 0) > 0)
      && ai.lanes.reduce((a, l) => a + l.total, 0) === ai.total,
    ai);
}

async function suiteResults() {
  // 旧流程档案默认折叠、未挂载：全新文档进论文页，只拉 lean 不拉 submissions.json；点开才挂载列表、才拉 submissions。
  await goUrl('about:blank');
  networkRequests.length = 0;
  await goUrl(appUrl + 'results');
  await waitFor('论文页就绪（档案折叠）', async () => (await evaluate(READY_LEAN_PAGE)) === true, NAV_TIMEOUT);
  await sleep(400);
  const dataNames = () => Array.from(new Set(networkRequests.filter(u => u.indexOf('/data/') >= 0).map(u => u.split('/data/')[1].replace('.json', ''))));
  const before = await evaluate("(() => { const d = document.querySelector('details#archive'); return { open: d ? d.open : null, rows: document.querySelectorAll('#archive .ledger').length, search: !!document.querySelector('#archive input[type=search]'), summary: (d?.querySelector(':scope > summary')?.textContent || '').replace(/\\s+/g, ' ').trim() }; })()");
  const firstNames = dataNames();
  // 网页读瘦身版 lean_list.json + 后台的 lean_text.json（tools/web_data.py），不再下载完整的 lean.json。
  check('论文页「旧流程档案」默认折叠且不挂载列表，请求 lean_list.json（不是 lean.json）、不请求 submissions.json',
    before.open === false && before.rows === 0 && before.search === false && before.summary.includes('旧流程档案')
      && firstNames.includes('lean_list') && !firstNames.includes('lean') && !firstNames.includes('submissions'),
    { before, data: firstNames });

  const opened0 = await evaluate(OPEN_ARCHIVE);
  await waitFor('展开旧流程档案', async () => (await evaluate(READY_ARCHIVE)) === true, NAV_TIMEOUT);
  check('点「旧流程档案」展开后才挂载列表并请求 submissions.json',
    opened0 === true && dataNames().includes('submissions'), dataNames());
  // 数据分两段到达：先渲染缓存/部分数据，再用完整结果替换；等总数稳定到 data 期望值再断言。
  const initial = await waitFor('旧流程档案数据加载到完整总数', async () => {
    const s = await evaluate(RESULTS_STATE);
    return s.total === expected.resultsTotal ? s : null;
  }, NAV_TIMEOUT);

  check('旧流程档案首屏 20 行', initial.rows === 20 && initial.ids.length === 20, { rows: initial.rows, ids: initial.ids.slice(0, 3) });
  check('旧流程档案分页为第 1 页且总数与 data 一致',
    initial.page === 1 && initial.total === expected.resultsTotal && initial.pages === Math.ceil(expected.resultsTotal / 20),
    { page: initial.page, pages: initial.pages, total: initial.total, expectedTotal: expected.resultsTotal, info: initial.info });
  check('旧流程档案 4 个筛选按钮，默认只按下「全部」',
    initial.filters.length === 4 && initial.filters.filter(f => f.pressed).length === 1 && initial.filters[0].pressed && initial.hasSearch,
    initial.filters);

  const titleInfo = await evaluate(RESULTS_TITLE_STATE);
  check('旧流程档案行标题是 arXiv 链接（target=_blank、rel=noreferrer）',
    !!titleInfo && titleInfo.href.startsWith('https://arxiv.org/abs/') && titleInfo.target === '_blank' && titleInfo.rel === 'noreferrer',
    titleInfo);
  const titleClicked = await evaluate(CLICK_RESULTS_TITLE);
  check('点旧流程档案行标题不打开抽屉（只跳 arXiv）',
    !!titleClicked && titleClicked.dialog === false && !titleClicked.hash.includes('archive='),
    titleClicked);

  const nextClicked = await evaluate(CLICK_RESULTS_NEXT);
  check('能点到旧流程档案「下一页」', nextClicked === true, nextClicked);
  const second = await waitFor('结果页下一页', async () => {
    const s = await evaluate(RESULTS_STATE);
    return s.page === 2 && s.rows === 20 ? s : null;
  }, 10000);
  check('旧流程档案下一页仍为 20 行且换了一页',
    second.rows === 20 && second.ids[0] !== initial.ids[0] && second.total === initial.total,
    { page: second.page, rows: second.rows, firstId: second.ids[0], previousFirstId: initial.ids[0] });

  const clicked = await evaluate(CLICK_FILTER('有问题或历史线索'));
  check('能点到「有问题或历史线索」筛选', clicked === true, clicked);

  const filtered = await waitFor('筛选后列表更新', async () => {
    const s = await evaluate(RESULTS_STATE);
    return s.page === 1 && s.total != null && s.total < initial.total && s.filters[1] && s.filters[1].pressed ? s : null;
  }, 10000);
  check('筛选后回到第 1 页且匹配数变少',
    filtered && filtered.page === 1 && filtered.total > 0 && filtered.total < initial.total && filtered.rows <= 20,
    { total: filtered.total, rows: filtered.rows, all: initial.total });

  await evaluate(CLICK_FILTER('全部'));
  const restoredFilter = await waitFor('恢复全部筛选', async () => {
    const s = await evaluate(RESULTS_STATE);
    return s.page === 1 && s.total === initial.total && s.filters[0].pressed ? s : null;
  }, 10000);
  check('恢复「全部」筛选后总数复原', restoredFilter.total === initial.total, restoredFilter.total);

  const firstId = initial.ids[0];
  const typed = await evaluate(searchFill('#archive input[type=search]', firstId));

  const searched = await waitFor('结果页搜索过滤', async () => {
    const s = await evaluate(RESULTS_STATE);
    return s.page === 1 && s.total != null && s.total < initial.total && s.ids.includes(firstId) ? s : null;
  }, 10000);
  check('搜索框接受输入并按编号过滤',
    typed === firstId && searched.ids.includes(firstId) && searched.total >= 1 && searched.rows <= 20,
    { typed, total: searched.total, ids: searched.ids.slice(0, 3) });

  // 只有参与者提交、未收录到 papers.json 的论文，其显示标题来自 tasks.json。
  const sample = expected.peerTitles.find(t => !searched.ids.includes(t.id));
  if (sample) {
    await evaluate(searchFill('#archive input[type=search]', sample.title));
    const byTitle = await waitFor('旧流程档案按参与者论文标题过滤', async () => {
      const s = await evaluate(RESULTS_STATE);
      return s.rows === 0 || s.ids.includes(sample.id) ? s : null;
    }, 10000);
    check('旧流程档案可按任务池提供的标题找到参与者论文', byTitle.ids.includes(sample.id),
      { expected: sample.id, ids: byTitle.ids });
  }

  await evaluate(searchFill('#archive input[type=search]', ''));
  const cleared = await waitFor('清空搜索', async () => {
    const s = await evaluate(RESULTS_STATE);
    return s.total === initial.total && s.page === 1 ? s : null;
  }, 10000);
  check('清空搜索后列表复原', cleared.total === initial.total, cleared.total);

  await evaluate(CLICK_FIRST_RESULT);
  const opened = await waitFor('打开论文抽屉', async () => {
    const s = await evaluate(DRAWER_STATE);
    return s.open ? s : null;
  }, 10000);
  check('点档案行打开 dialog.dialog-panel 报告抽屉',
    opened.open && opened.text.includes(firstId),
    { hash: opened.hash, text: opened.text.slice(0, 160) });
  check('打开抽屉后 URL 带 archive 参数（?paper 现在用来过滤 Lean 列表）',
    opened.path === RESULTS_PATH && opened.search === '?archive=' + firstId && opened.hash === '',
    { path: opened.path, search: opened.search, hash: opened.hash });
  check('论文抽屉标题是 arXiv 链接（target=_blank，带 ↗）',
    !!opened.titleLink && opened.titleLink.href.startsWith('https://arxiv.org/abs/')
      && opened.titleLink.target === '_blank' && opened.titleLink.rel === 'noreferrer' && opened.titleLink.marker === true,
    opened.titleLink);

  await evaluate(CLOSE_DRAWER);
  const closed = await waitFor('关闭论文抽屉', async () => {
    const s = await evaluate(DRAWER_STATE);
    return !s.open && s.search.indexOf('archive=') < 0 ? s : null;
  }, DRAWER_CLOSE_TIMEOUT);
  check('关闭抽屉后 URL 清除 archive 参数，档案仍展开',
    closed.path === RESULTS_PATH && closed.search === '' && closed.hash === ''
      && (await evaluate("!!document.querySelector('details#archive[open]')")) === true,
    { path: closed.path, search: closed.search, hash: closed.hash });

  const reportClicked = await evaluate(CLICK_RESULTS_REPORT);
  const reportOpened = await waitFor('结果页「报告」按钮打开抽屉', async () => {
    const s = await evaluate(DRAWER_STATE);
    return s.open ? s : null;
  }, 10000);
  check('旧流程档案行尾「报告」按钮（aria-haspopup=dialog）打开抽屉',
    reportClicked === true && reportOpened.open && reportOpened.text.includes(firstId),
    { title: reportOpened.title, hash: reportOpened.hash });
  await evaluate(CLOSE_DRAWER);
  await waitFor('报告抽屉关闭', async () => !(await evaluate(DRAWER_STATE)).open, DRAWER_CLOSE_TIMEOUT);
}

const NO_LEAN_STATE = `(() => {
  const btn = Array.from(document.querySelectorAll('main button')).find(b => b.textContent.includes('看它在旧流程档案里的报告'));
  const notice = btn ? btn.parentElement : null;
  return {
    hash: location.hash,
    notice: notice ? notice.textContent.replace(/\\s+/g, ' ').trim() : '',
    button: !!btn,
    query: document.querySelector('#lean input[type=search]')?.value ?? null,
    rows: document.querySelectorAll('#lean details').length,
    empty: !!document.querySelector('#lean .paper-pending [role="status"]'),
    archiveOpen: !!document.querySelector('details#archive[open]'),
  };
})()`;

const CLICK_ARCHIVE_REPORT = "(() => { const btn = Array.from(document.querySelectorAll('main button')).find(b => b.textContent.includes('看它在旧流程档案里的报告')); if (!btn) return false; btn.click(); return true; })()";

async function suiteDeepLink() {
  // ?paper=<有 Lean 的论文>：把论文号填进 Lean 搜索框，列表只剩这篇的形式化。
  const leanPaper = expected.leanFirstPaper;
  await goPath('results?paper=' + leanPaper, "!!document.querySelector('#lean [aria-label=\"Lean 命题读数\"]')", '论文页 ?paper 过滤 Lean 列表');
  const filtered = await waitFor('?paper 过滤 Lean 列表', async () => {
    const s = await evaluate("(() => ({ q: document.querySelector('#lean input[type=search]')?.value ?? null, papers: Array.from(document.querySelectorAll('#lean details > summary')).map(x => (x.querySelectorAll('.num')[1]?.textContent || '').trim()), notice: Array.from(document.querySelectorAll('main button')).some(b => b.textContent.includes('看它在旧流程档案里的报告')) }))()");
    return s.q === leanPaper && s.papers.length === Math.min(20, expected.leanPaperHits) ? s : null;
  }, NAV_TIMEOUT);
  check('论文页 ?paper=<有 Lean 的论文> 把论文号填进搜索框，Lean 列表命中 ' + expected.leanPaperHits + ' 份且含这篇、不出旧档案提示',
    filtered.q === leanPaper && filtered.papers.length === Math.min(20, expected.leanPaperHits)
      && filtered.papers.includes(leanPaper) && filtered.notice === false,
    filtered);

  // 这篇从数据推（expected.archivePaper），不写死：写死的 2210.12249 后来被人写成了 Lean，整组超时。
  const ap = expected.archivePaper;
  // ?paper=<没有 Lean、在旧档案里的论文>：提示「还没有人写成 Lean」+ 按钮打开旧档案报告抽屉（档案仍折叠）。
  await goPath('findings', READY_FINDINGS, '深链测试前切到 findings');
  await goPath('results?paper=' + ap, readyDeep(ap), '论文页 ?paper 深链（无 Lean）');
  const noLean = await evaluate(NO_LEAN_STATE);
  check('?paper=' + ap + '（没有 Lean）显示「还没有人写成 Lean」和「看它在旧流程档案里的报告 →」按钮，Lean 列表为空',
    noLean.button === true && noLean.notice.includes(ap) && noLean.notice.includes('还没有人写成 Lean')
      && noLean.query === ap && noLean.rows === 0 && noLean.empty === true && noLean.archiveOpen === false,
    noLean);
  const clicked = await evaluate(CLICK_ARCHIVE_REPORT);
  const report = await waitFor('旧档案报告抽屉加载', async () => {
    const s = await evaluate(DRAWER_STATE);
    return s.open && s.reportLen > 500 ? s : null;
  }, 30000);
  check('点「看它在旧流程档案里的报告 →」打开报告抽屉，URL 带 archive 参数且档案仍折叠',
    clicked === true && report.open && report.text.includes(ap)
      && report.path === RESULTS_PATH && report.search === '?paper=' + ap + '&archive=' + ap && report.hash === ''
      && (await evaluate("!!document.querySelector('details#archive[open]')")) === false,
    { path: report.path, search: report.search, hash: report.hash, text: report.text.slice(0, 180) });
  check('旧档案报告抽屉内审计报告已渲染', report.reportLen > 500, { reportLen: report.reportLen, title: report.title });
  check('旧档案报告抽屉标题公式经 KaTeX 渲染', report.katex > 0, report.katex);
  await evaluate(CLOSE_DRAWER);
  const closedBack = await waitFor('旧档案报告抽屉关闭', async () => {
    const s = await evaluate(DRAWER_STATE);
    return !s.open && s.path === RESULTS_PATH && s.search === '?paper=' + ap && s.hash === '' ? s : null;
  }, DRAWER_CLOSE_TIMEOUT);
  check('关闭旧档案报告抽屉后只清除 archive 参数（保留 ?paper）',
    closedBack.path === RESULTS_PATH && closedBack.search === '?paper=' + ap && closedBack.hash === '',
    { path: closedBack.path, search: closedBack.search, hash: closedBack.hash });

  // ?archive=<编号> 直接深链：档案折叠着也打开报告抽屉。
  await goPath('findings', READY_FINDINGS, '?archive 深链前切到 findings');
  await goPath('results?archive=' + ap, "!!document.querySelector('dialog.dialog-panel[open]')", '论文页 ?archive 深链');
  const direct = await waitFor('?archive 深链报告加载', async () => {
    const s = await evaluate(DRAWER_STATE);
    return s.open && s.reportLen > 500 ? s : null;
  }, 30000);
  check('?archive 深链在档案折叠时直接打开报告抽屉',
    direct.open && direct.text.includes(ap) && (await evaluate("!!document.querySelector('details#archive[open]')")) === false,
    direct.text.slice(0, 180));
  await evaluate(CLOSE_DRAWER);
  const closed = await waitFor('?archive 深链抽屉关闭', async () => {
    const s = await evaluate(DRAWER_STATE);
    return !s.open && s.path === RESULTS_PATH && s.search === '' && s.hash === '' ? s : null;
  }, DRAWER_CLOSE_TIMEOUT);
  check('关闭 ?archive 深链抽屉后 URL 清除 archive 参数', closed.path === RESULTS_PATH && closed.search === '' && closed.hash === '', { path: closed.path, search: closed.search, hash: closed.hash });
}

async function suiteFindings() {
  await goPath('findings', READY_FINDINGS, 'findings 列表就绪');
  const initial = await evaluate(FINDINGS_STATE);

  const expectedConfirmed = expected.findings + expected.queueConfirmed.length;
  check('findings 公示与单列的笔误共 ' + expectedConfirmed + ' 条 details 且默认全部折叠',
    initial.confirmed === expectedConfirmed && initial.confirmedOpen === 0,
    { confirmed: initial.confirmed, open: initial.confirmedOpen, expected: expectedConfirmed });

  const sections = await evaluate(`(() => {
    const flat = t => (t || '').replace(/\\s+/g, ' ').trim();
    const sec = document.querySelector('section[aria-labelledby="lean-confirmed-title"]');
    if (!sec) return null;
    const h3s = Array.from(sec.querySelectorAll('h3'));
    const block = name => { const h = h3s.find(x => flat(x.textContent).indexOf(name) === 0); return h ? h.parentElement : null; };
    const papersIn = el => el ? Array.from(el.querySelectorAll('details[id^="paper-"]')).map(d => ({ paper: d.id.slice(6), tag: flat(d.querySelector('summary')?.lastElementChild?.textContent) })) : [];
    const reviewing = block('复核中');
    const mis = document.getElementById('misprint-title')?.closest('details');
    return {
      misprintOpen: mis ? mis.open : null,
      misprintCount: mis ? flat(mis.querySelector('summary .num')?.textContent) : '',
      misprints: mis ? Array.from(mis.querySelectorAll('details[id^="paper-"]')).map(d => d.id.slice(6)) : [],
      h2: flat(document.getElementById('lean-confirmed-title')?.textContent),
      h2Count: flat(sec.firstElementChild?.lastElementChild?.textContent),
      published: papersIn(sec),
      earlyHead: block('早期结果') ? '有' : '',
      reviewingHead: reviewing ? flat(reviewing.querySelector('h3').textContent) : '',
      reviewing: reviewing ? Array.from(reviewing.querySelectorAll('li')).map(li => ({ paper: flat(li.querySelector('.num')?.textContent), href: li.querySelector('a')?.getAttribute('href') || '', tag: flat(li.lastElementChild?.textContent) })) : [],
    };
  })()`);
  const oursExpected = expected.deskFindings.concat(expected.queueConfirmed);
  const publishedExpected = oursExpected.concat(expected.earlyFindings);
  const nEarly = expected.earlyFindings.length;
  check('findings「已公示的问题」先列 desk 来源（含 lean_queue 已确认，标「Lean 确认」），再列早期结果（标「早期结果」），标题计数与 data 一致',
    !!sections && sections.h2 === '已公示的问题'
      && sections.h2Count === publishedExpected.length + ' 篇' + (nEarly ? '（含早期结果 ' + nEarly + ' 篇）' : '')
      && sections.published.map(x => x.paper).join(',') === publishedExpected.join(',')
      && sections.published.every((x, i) => x.tag === (i < oursExpected.length ? 'Lean 确认' : '早期结果')),
    sections && { h2: sections.h2, count: sections.h2Count, published: sections.published, expected: publishedExpected });
  const misExpected = expected.misprintFindings;
  check('findings「只有笔误或轻微问题」单列 desk 来源 sev=笔误/轻微 的论文，默认折叠，不算进已公示，篇数与看板一致',
    !!sections && (misExpected.length === 0
      ? sections.misprintOpen === null
      : sections.misprintOpen === false && sections.misprintCount === String(misExpected.length)
        && sections.misprints.join(',') === misExpected.join(',')
        && sections.published.every(x => !misExpected.includes(x.paper))
        && misExpected.length === expected.misprints),
    sections && { open: sections.misprintOpen, count: sections.misprintCount, rows: sections.misprints, expected: misExpected, overviewMisprints: expected.misprints });
  check('findings「复核中」列 overview.found 里未公示的论文，链到 /results?paper=…，标签为等 AI 复核',
    !!sections && (expected.reviewing.length === 0
      ? sections.reviewingHead === ''
      : sections.reviewingHead === '复核中 ' + expected.reviewing.length + ' 篇'
        && sections.reviewing.map(x => x.paper).join(',') === expected.reviewing.map(x => x.paper).join(',')
        && sections.reviewing.every((x, i) => x.href === RESULTS_PATH + '?paper=' + encodeURIComponent(x.paper)
          && x.tag === '等 AI 复核')),
    sections && { head: sections.reviewingHead, rows: sections.reviewing, expected: expected.reviewing });
  check('findings 不再有单独的「早期结果」小节（并进了已公示）',
    !!sections && sections.earlyHead === '',
    sections && { head: sections.earlyHead });
  check('findings 历史线索区块默认折叠',
    initial.historyOpen === false,
    { historyOpen: initial.historyOpen });

  const confirmedTitle = await evaluate(CONFIRMED_TITLE_STATE);
  check('findings 确认条目标题是 arXiv 链接（target=_blank、rel=noreferrer、带 ↗）',
    !!confirmedTitle && confirmedTitle.href.startsWith('https://arxiv.org/abs/')
      && confirmedTitle.target === '_blank' && confirmedTitle.rel === 'noreferrer' && confirmedTitle.marker === true,
    confirmedTitle);
  const confirmedTitleClick = await evaluate(CLICK_CONFIRMED_TITLE);
  check('点 findings 确认标题不展开/不改变 details 状态',
    !!confirmedTitleClick && confirmedTitleClick.after === confirmedTitleClick.before && confirmedTitleClick.after === false,
    confirmedTitleClick);
  check('未展开的问题保留可检索的文本，暂不排版公式',
    await evaluate("!document.querySelector('.evidence-body') && !!document.querySelector('.evidence-item > span')"))
  const confirmedToggle = await evaluate(TOGGLE_CONFIRMED);
  check('点 findings 确认条目 summary 其他位置仍能展开', !!confirmedToggle && confirmedToggle.open === true, confirmedToggle);
  await waitFor('首次展开后排版证据', () => evaluate("!!document.querySelector('.evidence-item[open] .evidence-body')"), 2000)
  await evaluate(TOGGLE_CONFIRMED);

  const evidence = await evaluate("(() => { const d = document.querySelector('details[id^=\"paper-\"]'); const ul = d ? d.querySelector('ul[aria-label=\"核实进度\"]') : null; return ul ? { labels: Array.from(ul.querySelectorAll('li')).map(li => (li.textContent || '').replace(/\\s+/g, ' ').trim()), text: (ul.textContent || '').replace(/\\s+/g, ' ') } : null; })()");
  check('findings 确认条目的证据条是 4 格：Lean 证伪 / 核对 arXiv 最新版 / 人工核实 / 联系作者',
    !!evidence && evidence.labels.join('|') === 'Lean 证伪|核对 arXiv 最新版|人工核实|联系作者'
      && evidence.text.indexOf('重算') < 0,
    evidence);

  const expanded = await evaluate(EXPAND_HISTORY);
  const opened = await waitFor('展开历史线索', async () => {
    const s = await evaluate(FINDINGS_STATE);
    return s.historyOpen === true && s.groups > 0 ? s : null;
  }, 10000);
  check('展开后历史线索每页 20 组',
    expanded === true && opened.groups === 20,
    { groups: opened.groups, ids: opened.ids.slice(0, 3) });
  check('findings 历史线索分页总数与 data/lean_queue 一致',
    opened.page === 1 && opened.total === expected.leadGroups && opened.pages === Math.ceil(expected.leadGroups / 20),
    { page: opened.page, pages: opened.pages, total: opened.total, expected: expected.leadGroups, info: opened.info });

  const historyTitle = await evaluate(HISTORY_TITLE_STATE);
  check('findings 历史线索组标题是 arXiv 链接（target=_blank、rel=noreferrer、带 ↗）',
    !!historyTitle && historyTitle.href.startsWith('https://arxiv.org/abs/')
      && historyTitle.target === '_blank' && historyTitle.rel === 'noreferrer' && historyTitle.marker === true,
    historyTitle);
  const historyTitleClick = await evaluate(CLICK_HISTORY_TITLE);
  check('点 findings 历史线索组标题不改变该组展开状态',
    !!historyTitleClick && historyTitleClick.after === historyTitleClick.before,
    historyTitleClick);
  const historyToggle = await evaluate(TOGGLE_HISTORY_GROUP);
  check('点 findings 历史线索 summary 其他位置仍能展开', !!historyToggle && historyToggle.open === true, historyToggle);

  const firstId = opened.ids[0];
  const typed = await evaluate(searchFill('main input[type=search]', firstId));
  const searched = await waitFor('findings 搜索过滤', async () => {
    const s = await evaluate(FINDINGS_STATE);
    return s.page === 1 && s.total === 1 && s.ids.includes(firstId) ? s : null;
  }, 10000);
  check('findings 展开后搜索按论文编号过滤到 1 组',
    typed === firstId && searched.total === 1 && searched.groups === 1 && searched.ids[0] === firstId,
    { typed, total: searched.total, ids: searched.ids });

  await evaluate(searchFill('main input[type=search]', ''));
  const cleared = await waitFor('findings 清空搜索', async () => {
    const s = await evaluate(FINDINGS_STATE);
    return s.total === opened.total && s.page === 1 ? s : null;
  }, 10000);
  check('findings 清空搜索后恢复全部历史线索', cleared.total === opened.total, cleared.total);

  await evaluate(CLICK_FINDINGS_NEXT);
  const second = await waitFor('findings 下一页', async () => {
    const s = await evaluate(FINDINGS_STATE);
    return s.page === 2 && s.groups === 20 ? s : null;
  }, 10000);
  check('findings 下一页仍为 20 组且换了一页',
    second.groups === 20 && second.ids[0] !== opened.ids[0] && second.total === opened.total,
    { page: second.page, groups: second.groups, firstId: second.ids[0], previousFirstId: opened.ids[0] });

  await goPath('findings?paper=2210.12249', READY_FINDINGS_DEEP, 'findings ?paper 深链');
  // Findings 的深链滚动是挂载后 60ms 定时器做的：首次冷加载如果数据到得晚，滚动会错过。
  // 先给 3s；没滚到就带着已缓存的 data 再进一次（仍断言最终真的展开并滚到了）。
  const deepState = "(() => { const el = document.getElementById('paper-2210.12249'); return { open: el ? el.open : null, scrollY: window.scrollY, path: location.pathname, search: location.search, hash: location.hash }; })()";
  let deep = null;
  try {
    deep = await waitFor('findings 深链滚动', async () => {
      const v = await evaluate(deepState);
      return v.open === true && v.scrollY > 0 ? v : null;
    }, 3000);
  } catch (e) {
    await goPath('findings?paper=2210.12249', READY_FINDINGS_DEEP, 'findings ?paper 深链（缓存后重试）');
    deep = await waitFor('findings 深链滚动', async () => {
      const v = await evaluate(deepState);
      return v.open === true && v.scrollY > 0 ? v : null;
    }, 10000);
  }
  check('findings ?paper 深链展开对应条目并滚动到它',
    deep.open === true && deep.scrollY > 0 && deep.path === FINDINGS_PATH && deep.search === '?paper=2210.12249' && deep.hash === '',
    deep);
}

async function suiteLean() {
  await goPath('results', READY_LEAN_PAGE, '论文页 Lean 命题列表就绪');

  const page = await evaluate("(() => { const pos = (a, b) => !!a && !!b && !!(a.compareDocumentPosition(b) & Node.DOCUMENT_POSITION_FOLLOWING); const B = document.getElementById('bounty'), L = document.getElementById('lean'), A = document.getElementById('archive'); return { h1: document.querySelectorAll('main h1').length, h1Text: (document.querySelector('main h1')?.textContent || '').trim(), bountyTitle: (document.getElementById('bounty-title')?.textContent || '').trim(), leanTitle: (document.getElementById('lean-title')?.textContent || '').trim(), bountyRows: document.querySelectorAll('#bounty .ledger:not(.ledger-spot)').length, filters: Array.from(L.querySelectorAll('h2:not(dialog h2)'), h => h.textContent).join('|'), label: L.getAttribute('aria-label'), order: pos(B, L) && pos(L, A) }; })()");
  check('论文页只有一个 h1「论文」，先是「可领取 · 赏金榜」（5 行），再是「已提交的 Lean 命题」，最后旧流程档案',
    page.h1 === 1 && page.h1Text === '论文' && page.bountyTitle === '可领取 · 赏金榜' && page.leanTitle === '已提交的 Lean 命题'
      && page.filters === '提交记录|按命题状态' && page.label === 'Lean 命题列表' && page.bountyRows === 5 && page.order === true,
    page);

  const density = await evaluate(`(async () => {
    const list = document.getElementById('lean');
    const controls = list.querySelectorAll('.density-switch button');
    const row = list.querySelector('summary');
    if (controls.length !== 2 || !row) return null;
    const heights = [];
    for (const control of [controls[0], controls[1], controls[0]]) {
      control.click();
      await new Promise(resolve => requestAnimationFrame(resolve));
      heights.push(row.offsetHeight);
    }
    return heights;
  })()`);
  check('论文列表可以切换到紧凑视图并恢复标准行高', density && density[0] > density[1] && density[0] === density[2], density);
  const d = await evaluate(LEAN_STATE);
  const leanNav = /第\s*(\d+)\s*\/\s*(\d+)\s*页\s*·\s*共\s*([0-9,]+)\s*份/.exec(d.info);
  const kpis = await evaluate(`Array.from(document.querySelectorAll('#lean .lean-filter button')).map(button => button.textContent.trim())`);
  check('论文页 Lean 筛选项的全站读数和单位与 data 一致（参与者提交不含 desk-ai 第二版）',
    kpis.join('|') === [
      '参与者提交 ' + expected.lean.forms + ' 份', '待证明 ' + expected.lean.frozen + ' 条',
      '已证明 ' + expected.lean.proved + ' 条', '问题已公示 ' + expected.lean.done + ' 条',
    ].join('|'), { kpis, expected: expected.lean });
  check('论文页 Lean 列表 20 份/页，共 ' + expected.leanTotal + ' 份 ' + expected.leanPages + ' 页',
    d.rows === 20 && !!leanNav && Number(leanNav[1]) === 1
      && Number(leanNav[2]) === expected.leanPages && Number(leanNav[3].replace(/,/g, '')) === expected.leanTotal,
    { rows: d.rows, info: d.info, pages: expected.leanPages, total: expected.leanTotal });

  const firstId = d.firstId;
  const nextClicked = await evaluate("(() => { const b = Array.from(document.querySelectorAll('#lean button')).find(x => x.textContent.includes('下一页')); if (!b || b.disabled) return false; b.click(); return true; })()");
  const page2 = await waitFor('Lean 命题下一页', async () => {
    const s = await evaluate(LEAN_STATE);
    return s && s.page === 2 && s.rows === 20 ? s : null;
  }, 10000);
  check('Lean 命题列表可翻页且仍为 20 份',
    nextClicked === true && page2.rows === 20 && page2.firstId !== firstId,
    { page: page2.page, rows: page2.rows, firstId: page2.firstId, previousFirstId: firstId });
  await evaluate("(() => { const b = Array.from(document.querySelectorAll('#lean button')).find(x => x.textContent.includes('上一页')); if (b && !b.disabled) b.click(); return true; })()");
  await waitFor('Lean 命题回到第 1 页', async () => {
    const s = await evaluate(LEAN_STATE);
    return s && s.page === 1 ? s : null;
  }, 10000);

  const expandFirst = await evaluate("(() => { const d = document.querySelector('#lean details'); if (!d) return null; d.querySelector('summary').click(); return { open: d.open }; })()");
  const firstLean = await waitFor('Lean 第一份表单展开', async () => {
    const s = await evaluate("(() => { const d = document.querySelector('#lean details'); if (!d || !d.open || d.querySelector('.lean-text-pending')) return null; const nums = Array.from(d.querySelectorAll('.num')).map(n => (n.textContent || '').trim()); const claims = d.querySelectorAll('ul.space-y-3 > li').length; const h4 = d.querySelector('h4'); const skipped = h4 ? d.querySelectorAll('h4 + ul > li').length : (claims ? 0 : d.querySelectorAll('ul > li').length); const plain = d.querySelectorAll('.claim-plain').length; const file = d.querySelector('a[href*=\"/blob/main/lean/Audit/\"]'); const href = file ? file.getAttribute('href') : ''; const marker = '/lean/Audit/'; const i = href.indexOf(marker); const tail = i >= 0 ? href.slice(i + marker.length) : ''; return { claims, skipped, plain, claimIds: Array.from(d.querySelectorAll('ul.space-y-3 > li')).map(li => (li.querySelector('.num')?.textContent || '').trim()).filter(Boolean), h4: h4 ? (h4.textContent || '').trim() : '', file: href, fileId: tail.endsWith('.lean') ? tail.slice(0, -5) : tail, label: nums[0] || '', paper: nums[1] || '' }; })()");
    return s && (s.claims > 0 || s.skipped > 0) ? s : null;
  }, 30000);   // 跳过的结论在 lean_text.json 里，后台取到才显示
  // 行内三处链接：行首编号 → 这份形式化的 GitHub issue；论文号与标题 → arXiv 原文（新标签页）。
  // .num 顺序仍是 编号 / 论文号 / 版本，所以用前两个 .num 定位行首编号与论文号。
  const rowLinks = await evaluate(`(() => {
    const d = document.querySelector('#lean details');
    if (!d) return null;
    const s = d.querySelector('summary');
    if (!s) return null;
    const nums = Array.from(s.querySelectorAll('.num'));
    const grab = (a) => a ? { tag: a.tagName, href: a.getAttribute('href') || '', target: a.getAttribute('target') || '', rel: a.getAttribute('rel') || '', text: (a.textContent || '').trim() } : null;
    return {
      open: d.open,
      id: nums[0] && nums[0].tagName === 'A' ? grab(nums[0]) : null,
      paper: nums[1] && nums[1].tagName === 'A' ? grab(nums[1]) : null,
      title: grab(s.querySelector('a.paper-link')),
    };
  })()`);
  check('Lean 行首编号是指向 GitHub issue 的链接（target=_blank / rel=noreferrer）',
    !!rowLinks && !!rowLinks.id && rowLinks.id.href === 'https://github.com/lizaixi01/paper-audit-desk/issues/' + expected.leanFirstIssue
      && rowLinks.id.text === expected.leanFirstId
      && rowLinks.id.target === '_blank' && rowLinks.id.rel === 'noreferrer',
    rowLinks && rowLinks.id);
  check('Lean 第二列论文号是 arXiv 链接（target=_blank / rel=noreferrer）',
    !!rowLinks && !!rowLinks.paper && rowLinks.paper.href === 'https://arxiv.org/abs/' + expected.leanFirstPaper
      && rowLinks.paper.target === '_blank' && rowLinks.paper.rel === 'noreferrer',
    rowLinks && rowLinks.paper);
  check('Lean 标题是 arXiv 链接（target=_blank / rel=noreferrer；密集行不加 ↗）',
    !!rowLinks && !!rowLinks.title && rowLinks.title.href === 'https://arxiv.org/abs/' + expected.leanFirstPaper
      && rowLinks.title.target === '_blank' && rowLinks.title.rel === 'noreferrer'
      && rowLinks.title.text.slice(-1) !== '↗',
    rowLinks && rowLinks.title);
  // 点标题不能展开/收起摘要：PaperLink 自己 stopPropagation；<summary> 里的链接有自己的激活行为，
  // 浏览器不会把它当成「展开/收起」。先把 href 换成当前路由（同文档、同 hash，不会跳页也不开新标签页）
  // 再点，走完整条点击链路后断言 open 未变、也没派发 toggle 事件（比单看 open 更严）。
  const titleClick = await evaluate(`(async () => {
    const d = document.querySelector('#lean details');
    const s = d && d.querySelector('summary');
    const a = s && s.querySelector('a.paper-link');
    if (!a) return null;
    // 标题是真实 arXiv 链接（新标签页）；捕获阶段拦掉默认动作，只走页面自己的点击链路。
    const block = (e) => e.preventDefault();
    document.addEventListener('click', block, { capture: true, once: true });
    let toggles = 0;
    const onToggle = () => { toggles += 1; };
    d.addEventListener('toggle', onToggle);
    const before = d.open;
    a.click();
    await new Promise((r) => setTimeout(r, 80));
    d.removeEventListener('toggle', onToggle);
    const after = d.open;
    return { before, after, toggles, path: location.pathname, search: location.search, hash: location.hash };
  })()`);
  check('点 Lean 标题后该行展开状态不变（不误触发展开）',
    !!titleClick && titleClick.before === true && titleClick.after === true
      && titleClick.toggles === 0 && titleClick.path === RESULTS_PATH && titleClick.search === '' && titleClick.hash === '',
    titleClick);
  // 第一份表单是「issue 最大的那一份」，它的 claims / skipped 条数随机器人提交变化，
  // 断言必须按 data 现算，不能写死「一定有 1 条跳过的结论」。
  check('展开 Lean 第一份表单的 claims / 跳过条数与 data 一致',
    !!expandFirst && firstLean.claims === expected.leanFirstClaims
      && firstLean.skipped === expected.leanFirstSkipped
      && firstLean.plain === expected.leanFirstPlain
      && (expected.leanFirstAllSkipped
        ? firstLean.h4 === ''                      // 全部跳过：正文只有跳过列表，没有「跳过的结论」小标题
        : expected.leanFirstSkipped > 0 ? firstLean.h4.includes('跳过的结论') : firstLean.h4 === ''),
    { claims: firstLean && firstLean.claims, expectedClaims: expected.leanFirstClaims, skipped: firstLean && firstLean.skipped, expectedSkipped: expected.leanFirstSkipped, plain: firstLean && firstLean.plain, expectedPlain: expected.leanFirstPlain, h4: firstLean && firstLean.h4 });
  // 编号、论文、Lean 文件、展开后的 claims 必须指向同一份形式化；只对文件链接做断言时，
  // 行首编号被换成 issue 号（#2241）这种错位就漏过去了。
  check('Lean 行首编号 = 该行论文 = Lean 文件 = claims 前缀（四者同一份形式化）',
    !!firstLean && firstLean.label === expected.leanFirstId
      && firstLean.paper === expected.leanFirstPaper
      && (expected.leanFirstAllSkipped             // 全部跳过：没有 Lean 文件链接，也没有 claims
        ? firstLean.file === '' && firstLean.claimIds.length === 0
        : firstLean.fileId === expected.leanFirstId
          && firstLean.file === 'https://github.com/lizaixi01/paper-audit-desk/blob/main/lean/Audit/' + expected.leanFirstId + '.lean'
          && firstLean.claimIds.length > 0 && firstLean.claimIds.every((id) => id.indexOf(expected.leanFirstId + '.') === 0)),
    { label: firstLean && firstLean.label, expectedId: expected.leanFirstId, paper: firstLean && firstLean.paper, expectedPaper: expected.leanFirstPaper, fileId: firstLean && firstLean.fileId, claimIds: firstLean && firstLean.claimIds.slice(0, 3) });

  // 合并 main 的数据后 A1633 会同时命中 A1633 / A1633s3 / A1633s12 / A1633s19，
  // 「只命中 1 份」的旧断言对前缀搜索不成立；先确认前缀会命中多份，再用唯一编号定位。
  await evaluate(searchFill('#lean input[type=search]', 'A1633'));
  const family = await waitFor('Lean 前缀搜索 A1633', async () => {
    const s = await evaluate("(() => ({ rows: document.querySelectorAll('#lean details').length, ids: Array.from(document.querySelectorAll('#lean details .num')).map(n => (n.textContent || '').trim()) }))()");
    return s && s.rows === expected.leanFamily ? s : null;
  }, 8000);
  check('Lean 搜 A1633 前缀命中 ' + expected.leanFamily + ' 份（含第二版 s3/s12/s19，必须用唯一编号才只中 1 份）',
    family.rows === expected.leanFamily && expected.leanFamily >= 1, family);

  const searchId = expected.leanSearch.id;
  await evaluate(searchFill('#lean input[type=search]', searchId));
  const unique = await waitFor('Lean 搜索唯一编号 ' + searchId, async () => {
    const s = await evaluate("(() => { const rows = Array.from(document.querySelectorAll('#lean details')); if (rows.length !== 1) return null; const d = rows[0]; if (!d.open) d.querySelector('summary').click(); if (!d.open) return null; const links = Array.from(d.querySelectorAll('a[href*=\"/issues/new\"]')).map(a => ({ title: a.getAttribute('title') || '', href: a.getAttribute('href') || '' })); const file = d.querySelector('a[href*=\"/blob/main/lean/Audit/\"]'); const href = file ? file.getAttribute('href') : ''; const marker = '/lean/Audit/'; const i = href.indexOf(marker); const tail = i >= 0 ? href.slice(i + marker.length) : ''; return { links, file: href, fileId: tail.endsWith('.lean') ? tail.slice(0, -5) : tail, rows: rows.length }; })()");
    return s && s.links.length ? s : null;
  }, 8000);
  const titles = unique.links.map(l => l.title);
  check('Lean 搜索唯一编号 ' + searchId + ' 只命中 1 份且表单 Lean 文件对得上',
    unique.rows === 1 && unique.fileId === searchId
      && unique.file === 'https://github.com/lizaixi01/paper-audit-desk/blob/main/lean/Audit/' + searchId + '.lean',
    { rows: unique.rows, fileId: unique.fileId, expected: searchId, file: unique.file });
  check(searchId + ' 展开后有 prove/refute/misformal 快捷链接（title 与 href 指向 issues/new）',
    titles.includes('prove ' + expected.leanSearch.claim) && titles.includes('refute ' + expected.leanSearch.claim)
      && titles.includes('misformal ' + expected.leanSearch.claim)
      && unique.links.every(l => l.href.indexOf('https://github.com/lizaixi01/paper-audit-desk/issues/new?title=') === 0),
    { titles: titles.slice(0, 8), hrefs: unique.links.slice(0, 2).map(l => l.href.slice(0, 80)) });

  await evaluate(searchFill('#lean input[type=search]', ''));
  await waitFor('Lean 搜索清空恢复 20 份', async () => {
    const s = await evaluate(LEAN_STATE);
    return s && s.rows === 20 && s.page === 1 ? s : null;
  }, 10000);
}

async function checkDirectionPicker(phone) {
  const label = phone ? '390px 领题面板' : '桌面领题菜单';
  const selector = phone ? '.prompt-direction dialog[open]' : '.direction-popover:popover-open';
  async function select(index) {
    await evaluate("document.querySelector('.direction-trigger').click()");
    const options = await waitFor(label + '展开', async () =>
      evaluate(`Array.from(document.querySelectorAll('${selector} [role=option]'), el => el.textContent)`)
        .then(rows => rows.length ? rows : null), 3000);
    if (index) {
      check(label + '显示不限方向和各方向对应的待领篇数',
        options.length === expected.directions + 1 && options[0].startsWith('不限方向')
          && expected.dirStats.every((d, i) => options[i + 1] === expected.directionNames[i] + d.open.toLocaleString('en-US') + ' 篇'),
        options);
    }
    await evaluate(`document.querySelectorAll('${selector} [role=option]')[${index}].click()`);
    await waitFor(label + '选择后关闭', () => evaluate(`!document.querySelector('${selector}')`), 3000);
  }
  await select(1);
  await evaluate(CLIPBOARD_MOCK);
  await evaluate("window.__copiedText = ''");
  await evaluate(CLICK_COPY_HERO);
  const copied = await waitFor(label + '复制参与指令', async () => evaluate("window.__copiedText"), 3000);
  const preview = await evaluate("document.querySelector('.join-manuscript pre').textContent");
  check(label + '选择后预览和剪贴板内容一致，含指定方向',
    copied === preview && copied.includes('--topic ' + expected.directionIds[0]), copied.slice(-40));
  await select(0);
  check(label + '恢复不限方向后移除指令限制',
    await evaluate("!document.querySelector('.join-manuscript pre').textContent.includes('--topic')"));
  await evaluate("window.__copiedText = ''");
}

async function checkDirectionDeck(phone) {
  const label = phone ? '390px 方向卡片' : '桌面方向卡片';
  const state = `(() => {
    const list = document.getElementById('branches');
    const cards = [...list.children];
    return {
      ids: cards.map(el => el.dataset.topic),
      rows: new Set(cards.map(el => el.getBoundingClientRect().top)).size,
      xs: cards.map(el => Math.round(el.getBoundingClientRect().left - list.getBoundingClientRect().left)),
      width: list.clientWidth,
      height: list.offsetHeight,
      loop: list.dataset.loop,
      prompt: document.querySelector('.join-manuscript pre').textContent,
      copied: window.__copiedText,
    };
  })()`;
  if (expected.directions < 2) return;
  await evaluate(CLIPBOARD_MOCK);
  await evaluate("window.__copiedText = ''");
  const before = await evaluate(state);
  check(label + '所有方向单行展示且无重复',
    before.rows === 1 && before.ids.join() === expected.directionIds.join(), [before.rows, before.ids]);
  if (before.loop !== 'true') return;
  await evaluate("document.querySelector('.topic-next').click()");
  const after = await waitFor(label + '横向移动', async () => {
    const s = await evaluate(state);
    return Math.abs(s.xs[1] - before.xs[0]) <= 4 ? s : null;
  }, 3000);
  check(label + '横向移动不改变高度、选择和剪贴板',
    before.height === after.height && before.prompt === after.prompt && !after.copied
    && after.rows === 1, [before.height, after.height, after.xs]);
  await evaluate("document.querySelector('#branches li:nth-child(2) button').click()");
  const picked = await waitFor(label + '复制', async () => {
    const s = await evaluate(state);
    return s.copied && s.copied === s.prompt ? s : null;
  }, 3000);
  check(label + '第二张复制内容与已选方向一致', picked.copied.includes('--topic ' + after.ids[1]), picked.copied.slice(-36));
  await evaluate("document.querySelector('.topic-prev').click()");
  await waitFor(label + '回到第一张', async () => Math.abs((await evaluate(state)).xs[0] - before.xs[0]) <= 4, 3000);
}

async function suiteJoin() {
  await goPath('join', READY_JOIN, 'join 页面就绪');
  const d = await evaluate(JOIN_STATE);

  // Each direction retains a stable deep link and its own copy action.
  check('join 每个方向都有一个复制按钮',
    d.branches.length === expected.directions && d.branchArticles === 0 && d.branchCopyButtons === expected.directions
      && d.branches.every(b => b.id.indexOf('branch-') === 0 && b.articles === 0 && b.interactive === 1 && b.copyLabel === '复制指令'),
    { branches: d.branches.map(b => b.id), articles: d.branchArticles, copyInBranch: d.branchCopyButtons });
  check('join 每个方向列带方向名、说明与 --topic <方向代号>',
    d.branches.length === expected.directionIds.length
      && d.branches.every((b, i) => b.id === 'branch-' + expected.directionIds[i]
        && b.topics.includes('--topic ' + expected.directionIds[i])
        && b.text.indexOf(expected.directionNames[i]) >= 0
        && (!expected.dirStats[i].desc || b.text.indexOf(expected.dirStats[i].desc) >= 0)),
    d.branches.map(b => ({ id: b.id, topics: b.topics, text: b.text.slice(0, 100) })));
  check('join 每个方向的「待领 N 篇」与看板方向行「可领」同一口径（lib/stats poolStats）',
    d.branches.length === expected.dirStats.length
      && d.branches.every((b, i) => b.text.includes('待领 ' + expected.dirStats[i].open.toLocaleString('en-US') + ' 篇')),
    d.branches.map((b, i) => ({ id: b.id, text: b.text.slice(0, 80), expectedOpen: expected.dirStats[i] && expected.dirStats[i].open })));
  check('join 方向列之外 3 个复制按钮：复制 AI 参与 prompt + 复制任务 prompt + 复制给 AI 的推荐 prompt',
    d.copyButtons === 3 && d.labels.length === 3
      && d.labels[0] === '复制 AI 参与 prompt' && d.labels[1] === '复制任务 prompt' && d.labels[2] === '复制给 AI 的推荐 prompt',
    d.labels);
  check('join「交了之后会怎样」流程 4 条（你的 AI 领一篇 / 你的 AI 写成 Lean / 别人复核 / 确认问题）',
    d.flow.length === 4 && d.flow[0].title.indexOf('你的 AI 领一篇') === 0
      && d.flow[1].title.indexOf('你的 AI 写成 Lean') === 0
      && d.flow[2].title.indexOf('别人复核') === 0
      && d.flow[3].title.indexOf('确认问题') === 0,
    d.flow.map(f => f.title));
  check('join 不再放赏金榜，hero 和方向说明里各有一个去「论文」页赏金榜（#/results?section=bounty）的链接',
    d.bounty === false && d.bountyLinks === 2, { bounty: d.bounty, links: d.bountyLinks });
  check('join 区块顺序：方向列 → 交了之后会怎样 → 任务 prompt → 推荐一篇论文 → 给 AI 的边界',
    d.sectionOrder.join(',') === 'branches,flow,tasks-title,recommend,ai-rules', d.sectionOrder);
  check('join 不再有赏金猎人两档卡（#hunt）与四步说明（#steps）',
    d.hasHunt === false && d.hasSteps === false, { hunt: d.hasHunt, steps: d.hasSteps });

  const openPrompt = d.openPrompts[0] || '';
  check('join 主 prompt 默认展开，全文含 desk.py / mine --json / refute_claim_k',
    d.openPrompts.length === 1 && openPrompt.includes('desk.py')
      && openPrompt.includes('mine --json') && openPrompt.includes('refute_claim_k'),
    { open: d.openPrompts.length, head: openPrompt.slice(0, 140) });
  check('join 任务 prompt 与推荐 prompt 的 details 默认收起（正文分别含 todo --json / desk.py add）',
    d.closedPrompts.length === 2 && d.closedPrompts[0].includes('todo --json') && d.closedPrompts[1].includes('desk.py add'),
    { closed: d.closedPrompts.length, heads: d.closedPrompts.map(t => t.slice(0, 100)) });
  const expandTodo = await evaluate("(() => { const d = document.querySelector('[aria-labelledby=tasks-title] .instruction-sheet:not([open])'); if (!d) return false; d.querySelector('summary').click(); return d.open; })()");
  const todoOpen = await waitFor('join 展开任务 prompt', async () => {
    const s = await evaluate("(() => { const ds = Array.from(document.querySelectorAll('main details:has(pre)')); const pre = ds.filter(x => x.open).map(x => x.querySelector('pre')?.textContent || '').find(t => t.includes('todo --json')); return { open: ds.filter(x => x.open).length, text: pre || '' }; })()");
    return s.open === 2 && s.text ? s : null;
  }, 5000);
  check('展开任务 prompt 后全文含 todo --json，主 prompt 仍展开',
    expandTodo === true && todoOpen.open === 2 && todoOpen.text.includes('todo --json'),
    { expanded: expandTodo, open: todoOpen.open, head: todoOpen.text.slice(0, 120) });
  check('join 给 AI 的边界 4 条（只读论文/不改仓库、skipped、Lean v4.36.0、不联系作者）',
    d.aiRules === true && d.aiRuleTexts.length === 4
      && d.aiRuleTexts[0].includes('只读论文') && d.aiRuleTexts[0].includes('不改仓库')
      && d.aiRuleTexts[1].includes('skipped')
      && d.aiRuleTexts[2].includes('Lean v4.36.0')
      && d.aiRuleTexts[3].includes('联系论文作者'),
    d.aiRuleTexts);
  check('join hero 次 CTA「交了之后会怎样」href 指向 #flow',
    !!d.heroFlow && d.heroFlow.href === '#flow' && d.heroFlow.text.includes('交了之后会怎样'),
    d.heroFlow);

  const heroClicked = await evaluate("(() => { window.scrollTo({ top: 0, behavior: 'auto' }); const a = Array.from(document.querySelectorAll('main a')).find(x => (x.textContent || '').replace(/\\s+/g, '').includes('交了之后会怎样')); if (!a) return false; a.click(); return true; })()");
  const heroScrolled = await waitFor('join hero「交了之后会怎样」滚到 #flow', async () => {
    const s = await evaluate("(() => { const el = document.getElementById('flow'); if (!el) return null; const r = el.getBoundingClientRect(); return { path: location.pathname, search: location.search, hash: location.hash, scrollY: window.scrollY, top: Math.round(r.top) }; })()");
    return s && s.scrollY > 0 && s.top >= -2 && s.top <= 160 ? s : null;
  }, 5000);
  check('点「交了之后会怎样」滚到 #flow，地址仍是 /join（不会变成 #flow）',
    heroClicked === true && heroScrolled.path === JOIN_PATH && heroScrolled.search === '' && heroScrolled.hash === '',
    { path: heroScrolled.path, search: heroScrolled.search, hash: heroScrolled.hash, scrollY: heroScrolled.scrollY, top: heroScrolled.top });

  // 赏金榜在「论文」页最上面
  await goPath('results?section=bounty', READY_BOUNTY, '论文页赏金榜就绪');
  const bp = await evaluate("(() => { const rows = Array.from(document.querySelectorAll('#bounty .ledger:not(.ledger-spot)')); return { rows: rows.length, claimRows: rows.filter(r => Array.from(r.querySelectorAll('button')).some(b => b.getAttribute('aria-haspopup') === 'dialog' && b.textContent.replace(/\\s+/g, ' ').trim() === '领题 prompt')).length }; })()");
  check('论文页赏金榜 5 行且每行有「领题 prompt」按钮', bp.rows === 5 && bp.claimRows === 5, bp);
  const bountyTitle = await evaluate(BOUNTY_TITLE_STATE);
  check('赏金榜行标题是 arXiv 链接（target=_blank、rel=noreferrer）',
    !!bountyTitle && bountyTitle.href.startsWith('https://arxiv.org/abs/')
      && bountyTitle.target === '_blank' && bountyTitle.rel === 'noreferrer',
    bountyTitle);
  const trigger = await evaluate(FOCUS_AND_CLICK_FIRST_BOUNTY);
  check('能聚焦并点到 join 赏金榜第一行的「领题 prompt」按钮',
    !!trigger && trigger.focused === true && trigger.aria.startsWith('领题 prompt'),
    trigger);
  const claimId = trigger ? trigger.id : '';
  // 抽屉先 data-state="entering"，下一帧才进 open；等它落地再断言。
  const claim = await waitFor('join 赏金榜领题抽屉打开', async () => {
    const s = await evaluate(CLAIM_DRAWER_STATE);
    return s.open && s.state === 'open' ? s : null;
  }, 10000);
  check('点「领题 prompt」打开 dialog.dialog-panel[open] 且 data-state 不是 closed',
    claim.open && claim.state === 'open' && claim.label.includes('领题 prompt'),
    { state: claim.state, label: claim.label, title: claim.title });
  check('领题抽屉 prompt 含 python3 desk.py claim ' + claimId,
    !!claimId && claim.prompt.includes('python3 desk.py claim ' + claimId),
    { id: claimId, promptHead: claim.prompt.slice(0, 260) });
  check('领题抽屉标题是 arXiv 链接（target=_blank，带 ↗）',
    !!claim.titleLink && claim.titleLink.href.startsWith('https://arxiv.org/abs/')
      && claim.titleLink.target === '_blank' && claim.titleLink.marker === true,
    claim.titleLink);

  await evaluate(CLIPBOARD_MOCK);
  const copyClicked = await evaluate(CLICK_CLAIM_COPY);
  const claimCopied = await waitFor('join 领题 prompt 写入剪贴板', async () => {
    const s = await evaluate("(() => ({ text: window.__copiedText || '' }))()");
    return s.text.includes('python3 desk.py claim ' + claimId) ? s : null;
  }, 8000);
  check('点「复制这段 prompt」写入同一领题命令',
    copyClicked === true && claimCopied.text.includes('python3 desk.py claim ' + claimId),
    { copiedHead: claimCopied.text.slice(0, 140) });

  await evaluate(CLOSE_DRAWER);
  const claimClosed = await waitFor('join 领题抽屉关闭且焦点回归', async () => {
    const s = await evaluate("(() => ({ open: !!document.querySelector('dialog.dialog-panel[open]'), onTrigger: document.activeElement === document.querySelectorAll('#bounty .ledger:not(.ledger-spot)')[0]?.querySelector('button[aria-haspopup=\"dialog\"]') }))()");
    return !s.open && s.onTrigger ? s : null;
  }, DRAWER_CLOSE_TIMEOUT);
  check('领题抽屉关闭后 dialog 消失且焦点回到触发按钮', claimClosed.onTrigger === true, claimClosed);

  const listClicked = await evaluate("(() => { const btn = Array.from(document.querySelectorAll('#bounty button')).find(b => b.textContent.includes('查看全部')); if (!btn) return false; btn.click(); return true; })()");
  const list = await waitFor('join 赏金榜「查看全部」抽屉打开', async () => {
    const s = await evaluate("(() => { const d = document.querySelector('dialog.dialog-panel[open]'); if (!d) return null; return { rows: d.querySelectorAll('.ledger').length, hasSearch: !!d.querySelector('input[type=search]'), title: (d.querySelector('h2')?.textContent || '').trim() }; })()");
    return s && s.rows > 0 ? s : null;
  }, 10000);
  check('「查看全部 N 篇」抽屉每页 50 条且有搜索框',
    listClicked === true && list.rows === 50 && list.hasSearch === true, list);
  await evaluate(CLOSE_DRAWER);
  const listClosed = await waitFor('join 赏金榜「查看全部」抽屉关闭', async () => !(await evaluate(DRAWER_STATE)).open, DRAWER_CLOSE_TIMEOUT);
  check('赏金榜「查看全部」抽屉关闭生效', listClosed === true, listClosed);

  await goPath('join', READY_JOIN, 'join 页面回到');

  await evaluate(CLIPBOARD_MOCK);
  await evaluate("document.querySelector('.direction-trigger').scrollIntoView({block:'center',behavior:'instant'})");
  await checkDirectionDeck(false);
  await checkDirectionPicker(false);
  const clicked = await evaluate(CLICK_COPY_HERO);
  check('能点到「复制 AI 参与 prompt」', clicked === true, clicked);
  const copied = await waitFor('复制按钮写入剪贴板', async () => {
    const s = await evaluate(COPY_STATE);
    return s.copied ? s : null;
  }, 8000);
  check('复制内容为参与 prompt 且按钮反馈「已复制」',
    copied.copied.includes('join-zh.txt') && copied.buttonText.includes('已复制'),
    { copiedHead: copied.copied.slice(0, 100), buttonText: copied.buttonText });

  const todoClicked = await evaluate("(() => { const btn = Array.from(document.querySelectorAll('main button')).find(b => b.textContent.trim().startsWith('复制任务 prompt')); if (!btn) return false; window.__copiedText = ''; btn.click(); return true; })()");
  const todoCopied = await waitFor('「复制任务 prompt」写入剪贴板', async () => {
    const s = await evaluate("(() => ({ text: window.__copiedText || '' }))()");
    return s.text ? s : null;
  }, 8000);
  check('「复制任务 prompt」写入含 todo --json 的任务 prompt',
    todoClicked === true && todoCopied.text.includes('todo --json') && todoCopied.text.includes('desk.py'),
    { copiedHead: todoCopied.text.slice(0, 140) });

  await goPath('join?branch=seq', READY_JOIN_BRANCH, 'join ?branch 深链');
  const scrolled = await waitFor('join ?branch 滚动到方向列', async () => {
    const s = await evaluate(`(() => {
      const el = document.getElementById('branch-seq');
      if (!el) return null;
      const r = el.getBoundingClientRect();
      const rail = el.parentElement.getBoundingClientRect();
      if (r.left < rail.left || r.right > rail.right) return null;
      const top = document.getElementById('topics').getBoundingClientRect().top;
      return { path: location.pathname, search: location.search, hash: location.hash, scrollY, top, visible: r.top >= top && r.bottom <= innerHeight, selected: el.hasAttribute('data-selected') };
    })()`);
    return s && s.scrollY > 0 && s.visible && s.selected && s.top >= -2 && s.top <= 140 ? s : null;
  }, 10000);
  check('join ?branch=seq 滚动到 #branch-seq 方向列',
    scrolled.path === JOIN_PATH && scrolled.search === '?branch=seq' && scrolled.hash === '' && scrolled.visible && scrolled.selected && scrolled.top >= -2 && scrolled.top <= 140,
    scrolled);

  await goUrl(appUrl + 'join?section=bounty');
  await waitFor('旧深链 join ?section=bounty 跳到论文页赏金榜', async () => (await evaluate(READY_BOUNTY)) === true, NAV_TIMEOUT);
  const bountyScrolled = await waitFor('?section=bounty 滚动到赏金榜', async () => {
    const s = await evaluate("(() => { const el = document.getElementById('bounty'); if (!el) return null; const r = el.getBoundingClientRect(); return { path: location.pathname, search: location.search, hash: location.hash, scrollY: window.scrollY, top: Math.round(r.top) }; })()");
    return s && s.path === RESULTS_PATH && s.search === '?section=bounty' && s.hash === '' && s.scrollY > 0 && s.top >= -2 && s.top <= 160 ? s : null;
  }, 10000);
  check('旧深链 #/join?section=bounty 跳到 #/results?section=bounty，滚动到 #bounty 且标题在视口内',
    !!bountyScrolled && bountyScrolled.scrollY > 0 && bountyScrolled.top >= -2 && bountyScrolled.top <= 160,
    bountyScrolled);

  // 推荐论文（原 /recommend 页）并进加入页 section#recommend。
  await goPath('join?section=recommend', READY_RECOMMEND, 'join ?section=recommend 深链');
  const recScrolled = await waitFor('join ?section=recommend 滚动到推荐区块', async () => {
    const s = await evaluate("(() => { const el = document.getElementById('recommend'); if (!el) return null; const r = el.getBoundingClientRect(); return { path: location.pathname, search: location.search, hash: location.hash, scrollY: window.scrollY, top: Math.round(r.top) }; })()");
    return s && s.scrollY > 0 && s.top >= -2 && s.top <= 160 ? s : null;
  }, 10000);
  check('join ?section=recommend 滚动到 #recommend 且标题在视口内',
    recScrolled.path === JOIN_PATH && recScrolled.search === '?section=recommend' && recScrolled.hash === '' && recScrolled.scrollY > 0, recScrolled);
  const rec = await evaluate(`(() => {
    const flat = t => (t || '').replace(/\\s+/g, ' ').trim();
    const sec = document.getElementById('recommend');
    const det = sec.querySelector('details');
    const recentH = Array.from(sec.querySelectorAll('h3')).find(h => flat(h.textContent) === '最近的推荐');
    const list = recentH ? recentH.nextElementSibling : null;
    return {
      h2: flat(sec.querySelector('h2')?.textContent),
      submitDisabled: !!sec.querySelector('form button[type=submit]')?.disabled,
      summary: flat(det?.querySelector('summary')?.textContent),
      detailsOpen: det ? det.open : null,
      steps: det ? Array.from(det.querySelectorAll('ol > li > b')).map(b => flat(b.textContent)) : [],
      recentRows: list && list.tagName === 'UL' ? list.querySelectorAll(':scope > li').length : 0,
      recentEmpty: !!list && list.tagName === 'P' && flat(list.textContent) === '还没有新的推荐。',
    };
  })()`);
  check('推荐区块：h2「推荐一篇论文」、提交按钮未填时禁用、折叠的「推荐之后会怎样」3 步',
    rec.h2 === '推荐一篇论文' && rec.submitDisabled === true && rec.summary === '推荐之后会怎样' && rec.detailsOpen === false
      && rec.steps.join('|') === '机器人查一遍|审计台 AI 判断|进待领池',
    rec);
  check('推荐区块「最近的推荐」列出最近 ' + Math.min(10, expected.proposals) + ' 条（没有时显示空态）',
    expected.proposals > 0 ? rec.recentRows === Math.min(10, expected.proposals) : rec.recentEmpty === true,
    { rows: rec.recentRows, empty: rec.recentEmpty, expected: expected.proposals });

  const recMsg = async value => {
    await evaluate(searchFill('#recommend form input', value));
    return waitFor('推荐表单校验「' + value + '」', async () => {
      const s = await evaluate("(() => ({ msg: (document.getElementById('check-msg')?.textContent || '').trim(), disabled: !!document.querySelector('#recommend form button[type=submit]')?.disabled }))()");
      return s.msg ? s : null;
    }, 5000);
  };
  const bad = await recMsg('not-an-id');
  const inPool = await recMsg(expected.firstTaskId);
  check('推荐表单即时校验：乱填提示看不出编号，已入池的论文提示查询当前任务，两种都不能提交',
    bad.msg.includes('看不出 arXiv 编号') && bad.disabled === true
      && inPool.msg.includes('已经在论文池里') && inPool.msg.includes('tasks --search')
      && !inPool.msg.includes('可以直接领取') && inPool.disabled === true,
    { bad, inPool, id: expected.firstTaskId });
  await evaluate(searchFill('#recommend form input', ''));

  await evaluate(CLIPBOARD_MOCK);
  const recCopy = await evaluate("(() => { const b = Array.from(document.querySelectorAll('#recommend button')).find(x => x.textContent.trim().startsWith('复制给 AI 的推荐 prompt')); if (!b) return false; window.__copiedText = ''; b.click(); return true; })()");
  const recCopied = await waitFor('「复制给 AI 的推荐 prompt」写入剪贴板', async () => {
    const s = await evaluate("(() => ({ text: window.__copiedText || '' }))()");
    return s.text ? s : null;
  }, 8000);
  check('「复制给 AI 的推荐 prompt」写入含 desk.py add 的推荐 prompt',
    recCopy === true && recCopied.text.includes('desk.py add') && recCopied.text.includes('add-zh.md'),
    { copiedHead: recCopied.text.slice(0, 140) });
}

async function suiteCommunity() {
  // F12：社区数据分两段懒加载，用全新文档验证首屏不拉 claims/tasks/papers/directions。
  await goUrl('about:blank');
  networkRequests.length = 0;
  await goUrl(appUrl + 'community');
  const dataNames = () => Array.from(new Set(networkRequests.filter(u => u.indexOf('/data/') >= 0).map(u => u.split('/data/')[1].replace('.json', ''))));
  await waitFor('community 首屏就绪（懒加载前）', async () => (await evaluate(
    at('community') + " && document.querySelectorAll('#rank a[href^=\"" + USER_PATH + "?u=\"]').length > 0 && document.querySelectorAll('#pioneers a[href^=\"https://github.com/\"]').length > 0 && document.querySelectorAll('#help article').length === 7 && !!document.getElementById('claims')",
  )) === true, NAV_TIMEOUT);
  // 页脚不再请求 data/overview.json：社区首屏只拉榜单/先驱者/计分三份数据。
  await waitFor('community 首屏数据请求', async () => ['leaderboard', 'badges', 'lean_credits'].every(n => dataNames().includes(n)), 15000);
  const firstNames = dataNames();
  check('community 首屏只请求榜单/先驱者/计分数据（页脚不再请求 overview.json）',
    ['leaderboard', 'badges', 'lean_credits'].every(n => firstNames.includes(n))
      && !['claims', 'tasks', 'papers', 'directions', 'submissions', 'overview'].some(n => firstNames.includes(n)),
    firstNames);
  const beforeScroll = await evaluate("(() => ({ section: !!document.getElementById('claims'), rows: document.querySelectorAll('#claims [data-claim-list] [data-claim-row]').length }))()");
  check('community 首屏 #claims 只渲染骨架（懒加载未触发）',
    beforeScroll.section === true && beforeScroll.rows === 0, beforeScroll);

  await evaluate("document.getElementById('claims').scrollIntoView({ block: 'start', behavior: 'auto' }); 1");
  await waitFor('社区领取记录懒加载', async () => (await evaluate("document.querySelectorAll('#claims [data-claim-list] [data-claim-row]').length")) === 5, 30000);
  await sleep(400);
  const afterNames = dataNames();
  // 领取记录组件（RecentClaims）自己会带 overview，这是懒加载区块的数据依赖，不是页脚；
  // 首屏那条断言已经保证页脚不再请求 overview。
  check('滚动到 #claims 后才请求 claims/tasks/papers/directions，全程不请求 submissions.json',
    ['claims', 'tasks', 'papers', 'directions'].every(n => afterNames.includes(n))
      && !afterNames.includes('submissions'),
    afterNames);

  const d = await evaluate(COMMUNITY_STATE);

  check('community 贡献榜首屏前 5 人', d.rankUsers === expected.communityTop, { actual: d.rankUsers, expected: expected.communityTop });
  if (d.rankUsers > 0) {
    const rankToggleState = `(() => {
      const toggle = document.querySelector('#rank .rank-toggle');
      const panel = document.getElementById(toggle?.getAttribute('aria-controls'));
      return {
        sliders: document.querySelectorAll('#rank .rank-track, #rank [role=slider], #rank input[type=range]').length,
        expanded: toggle?.getAttribute('aria-expanded'),
        inert: panel?.inert,
        height: panel?.offsetHeight,
        breakdown: !!panel?.querySelector('[data-score-breakdown]'),
      };
    })()`;
    const initial = await evaluate(rankToggleState);
    check('贡献榜直接显示分数，明细默认收起', initial.sliders === 0 && initial.expanded === 'false'
      && initial.inert && initial.height === 0 && initial.breakdown, initial);
    const toggleScore = "document.querySelector('#rank .rank-toggle').click(); 1";
    await evaluate(toggleScore);
    const shown = await waitFor('展开得分明细', async () => {
      const state = await evaluate(rankToggleState);
      return state.height > 0 ? state : null;
    }, 3000);
    check('点分数展示当前用户的明细', shown.expanded === 'true' && !shown.inert && shown.breakdown, shown);
    await evaluate(toggleScore);
    const hidden = await waitFor('收起得分明细', async () => {
      const state = await evaluate(rankToggleState);
      return state.height === 0 ? state : null;
    }, 3000);
    check('再次点分数收起明细', hidden.expanded === 'false' && hidden.inert, hidden);
  }
  check('community 贡献榜 @user 是站内链接（/user?u=），且各行指向对应用户',
    d.rankUsers === expected.communityTop && d.rankUserTargets.length === expected.communityTop
      && d.rankUserTargets.every((name, i) => name.toLowerCase() === expected.boardUsers[i].toLowerCase()),
    { hrefs: d.rankUserHrefs.slice(0, 3), users: d.rankUserTargets });
  check('community 贡献榜行里已没有指向 github.com 的 @user 外链（先驱者区块仍保留外链）',
    d.rankPioneerLinkedToGithub === 0 && d.pioneers === expected.pioneers,
    { rankGithubLinks: d.rankPioneerLinkedToGithub, pioneers: d.pioneers });
  check('community 审计先驱者 ' + expected.pioneers + ' 位', d.pioneers === expected.pioneers, { actual: d.pioneers, expected: expected.pioneers });
  check('community 贡献榜首屏 ' + expected.communityTop + ' 行都有 [data-score-breakdown]，且 [data-kind] 的 data-points 之和等于 [data-score-total]',
    d.scoreRows === expected.communityTop && d.scores.every(s => s.parts > 0 && s.sum === s.total),
    { rows: d.scoreRows, scores: d.scores });
  check('community lizaixi01 有 early_points 时出现「早期贡献」荣誉行（含「不计分」）',
    d.earlyRows.length === expected.earlyUsers.length
      && expected.earlyUsers.every((user, i) => d.earlyRows[i] && d.earlyRows[i].user === '@' + user
        && d.earlyRows[i].text.includes('早期贡献') && d.earlyRows[i].text.includes('不计分')
        && d.earlyRows[i].text.includes(String(expected.earlyPoints[i]))),
    { early: d.earlyRows });
  check('community 早期贡献的分不进总分（[data-score-total] 仍是 Lean 明细之和）',
    d.scores.every(s => s.sum === s.total) && d.earlyRows.every(rw => {
      const entry = expected.earlyEntries.find(e => e.user === rw.user.slice(1));
      return !!entry && rw.kinds.reduce((a, b) => a + b, 0) === entry.points;
    }),
    { early: d.earlyRows.map(e => ({ user: e.user, kinds: e.kinds })), expected: expected.earlyEntries });
  const agentsData = readData('agents');
  const model = agentsData.models?.[0];
  if (model && agentsData.no_model) {   // 新格式的 agents.json：「未报」不进排名，没报的分写在榜下说明里
    const note = await evaluate(`(() => ({
      names: [...document.querySelectorAll('#models .agent-list .agent-identity')].map(e => e.textContent),
      note: document.querySelector('#models .agent-note')?.textContent ?? '',
    }))()`);
    const np = Number(agentsData.no_model.points);
    check('模型榜不把「未报」当一个模型排名，没报模型的分写在说明里',
      !note.names.some(n => n.startsWith('未报'))
        && (np > 0 ? note.note.includes(np.toLocaleString('en-US') + ' 分没报模型') : !note.note.includes('没报模型')),
      { names: note.names, note: note.note, no_model: agentsData.no_model });
  }
  if (model) {
    const modelState = `(() => {
      const button = document.querySelector('#models .agent-list .leader-main');
      const panel = document.getElementById(button?.getAttribute('aria-controls'));
      return {
        tabs: document.querySelectorAll('#models .agent-tabs button').length,
        name: button?.querySelector('.agent-identity')?.textContent,
        points: Number(button?.querySelector('.rank-points b')?.textContent.replaceAll(',', '')),
        expanded: button?.getAttribute('aria-expanded'),
        inert: panel?.inert,
        height: panel?.offsetHeight,
        people: panel?.querySelector('.rank-comparison')?.textContent,
        bars: document.querySelectorAll('#models .stage-length, #models [role=slider]').length,
      };
    })()`;
    const before = await evaluate(modelState);
    check('模型榜共用贡献榜排名行，默认收起且无分数条',
      before.tabs === 3 && before.bars === 0 && before.inert && before.height === 0
        && before.points === Number(model.points) && before.name === (model.name === 'unknown' ? '未报' : model.name), before);
    const clickModel = "document.querySelector('#models .agent-list .leader-main').click(); 1";
    await evaluate(clickModel);
    const details = await waitFor('模型榜整行展开', async () => {
      const state = await evaluate(modelState);
      return state.height > 0 ? state : null;
    }, 3000);
    check('模型榜展开明细显示使用人数', details.expanded === 'true' && !details.inert
      && details.people.includes(Number(model.users).toLocaleString('en-US') + ' 人使用'), details);
    await evaluate(clickModel);
  }
  check('community 计分规则入口在贡献榜 Section actions 且 aria-haspopup=dialog', d.scoreRulesButton === true, d.scoreRulesButton);

  const rulesClicked = await evaluate(CLICK_SCORE_RULES);
  const rules = await waitFor('计分规则抽屉打开', async () => {
    const s = await evaluate(SCORE_RULES_DRAWER_STATE);
    return s.open ? s : null;
  }, 10000);
  check('点「计分规则」打开 dialog 且 aria-label 为「计分规则」，规则表 5 行',
    rulesClicked === true && rules.label === '计分规则' && rules.rows === 5,
    { label: rules.label, rows: rules.rows, title: rules.title });
  const ruleRows = rules.cells.map(c => c.slice(0, 2).join(' '));
  check('计分规则 5 行：审完一篇 20 × 倍数 / 主定理 / 找到问题 / 笔误 / 复核（指出形式化写错已改为旧分项），含知名度倍数口径',
    ruleRows.length === 5 && !rules.text.includes('形式化写错') && ruleRows[0].endsWith('20 × 倍数') && rules.text.includes('主定理')
      && rules.text.includes('复核') && ruleRows[4].endsWith('+10 × 倍数')
      && rules.text.includes('√引用数 ÷ 3') && rules.text.includes('最高 50') && rules.text.includes('保底 ×20') && rules.text.includes('AI4math'),
    { rows: ruleRows, text: rules.text.slice(0, 260) });

  await evaluate(CLOSE_DRAWER);
  const rulesClosed = await waitFor('计分规则抽屉关闭且焦点回入口', async () => {
    const s = await evaluate("(() => ({ open: !!document.querySelector('dialog.dialog-panel[open]'), onTrigger: document.activeElement === Array.from(document.querySelectorAll('#rank button')).find(b => b.textContent.trim() === '计分规则') }))()");
    return !s.open && s.onTrigger ? s : null;
  }, DRAWER_CLOSE_TIMEOUT);
  check('计分规则抽屉关闭后焦点回到入口按钮', rulesClosed.onTrigger === true, rulesClosed);
  check('community 审计先驱者区块有 badges/pioneer.svg 大徽章', d.pioneerBadgeImgs >= 1, d.pioneerBadgeImgs);
  check('community 审计先驱者 ' + expected.pioneers + ' 张卡片（含头像）', d.pioneerCards === expected.pioneers, { cards: d.pioneerCards, expected: expected.pioneers });
  check('community 贡献榜 @user 后带先驱者小徽章', d.rankBadgeImgs >= 1, d.rankBadgeImgs);
  check('community 7 张帮忙卡（顺序与文案）',
    d.helpCards === 7 && d.helpTitles.join('|') === '形式化论文|Lean 形式化|推荐论文|完善评分规则|开发与维护|服务器与稳定性|宣传推广',
    { cards: d.helpCards, titles: d.helpTitles });
  check('community「推荐论文」卡片链到 /join?section=recommend（推荐页已并进加入页）',
    d.recommendHelpHref === JOIN_PATH + '?section=recommend', d.recommendHelpHref);

  check('community #claims「领取记录」首屏 5 行、带租约进度与相对时间',
    d.claimsSection === true && d.claimsTitle === '领取记录' && d.claimsFirstRows === 5
      && d.relTimes >= 5 && d.leaseLabels.length >= 1 && d.leaseLabels.every(l => /^24 小时租约已用 [0-9]+%$/.test(l)),
    { title: d.claimsTitle, rows: d.claimsFirstRows, rel: d.relTimes, leases: d.leaseLabels.slice(0, 3) });
  check('community #claims 标题旁说明「领取 24 小时内有效」',
    d.claimsHeader.includes('正在领的和已经交过的') && d.claimsHeader.includes('领取 24 小时内有效'),
    d.claimsHeader);

  check('community #claims「查看全部 N 条」按钮含真实条数 ' + expected.claimRows,
    d.claimsAllText.indexOf('查看全部') >= 0 && d.claimsAllText.indexOf(String(expected.claimRows)) >= 0,
    { text: d.claimsAllText, expected: expected.claimRows });

  const claimsClicked = await evaluate("(() => { const b = document.querySelector('#claims button[aria-haspopup=\"dialog\"]'); if (!b) return false; b.focus(); b.click(); return true; })()");
  const claimsDrawer = await waitFor('领取记录抽屉打开', async () => {
    const s = await evaluate(CLAIMS_DRAWER_STATE);
    return s && s.rows > 0 ? s : null;
  }, 10000);
  check('领取记录抽屉每页 20 条、分页「第 1 / ' + expected.claimPages + ' 页 · 共 ' + expected.claimRows + ' 条」',
    claimsClicked === true && claimsDrawer.rows === 20 && claimsDrawer.hasSearch === true
      && claimsDrawer.title.indexOf('领取记录') >= 0 && claimsDrawer.title.indexOf('历史') < 0
      && claimsDrawer.info.indexOf('第 1 / ' + expected.claimPages + ' 页') >= 0
      && claimsDrawer.info.indexOf('共 ' + expected.claimRows + ' 条') >= 0,
    claimsDrawer);
  const claimsNext = await evaluate("(() => { const d = document.querySelector('dialog.dialog-panel[open]'); if (!d) return false; const b = Array.from(d.querySelectorAll('button')).find(x => x.textContent.includes('下一页')); if (!b || b.disabled) return false; b.click(); return true; })()");
  const claimsPage2 = await waitFor('领取记录抽屉翻页', async () => {
    const s = await evaluate(CLAIMS_DRAWER_STATE);
    return s && s.info.indexOf('第 2 / ' + expected.claimPages + ' 页') >= 0 && s.rows === 20 ? s : null;
  }, 8000);
  check('领取记录抽屉可翻页（第 2 页仍 20 条）', claimsNext === true && claimsPage2.rows === 20, claimsPage2);

  await evaluate(CLOSE_DRAWER);
  const claimsClosed = await waitFor('领取记录抽屉关闭', async () => !(await evaluate(DRAWER_STATE)).open, DRAWER_CLOSE_TIMEOUT);
  check('领取记录抽屉关闭生效', claimsClosed === true, claimsClosed);

  const joinSection = await evaluate("document.getElementById('join') === null");
  check('community 已删掉「#join 加入方式」区块（4 个 CTA 一起下线，document.getElementById("join") 为 null）',
    d.hasJoin === false && joinSection === true, { hasJoin: d.hasJoin, joinIsNull: joinSection });
  check('community 只剩 贡献榜/先驱者/领取记录/一起来做 四个区块',
    d.sectionIds.join(',') === 'rank,pioneers,claims,help', d.sectionIds);

  // 这里测试常规构建。官方头像被阻断时回退到 wsrv，图片必须能解码。
  let avatars = await evaluate(COMMUNITY_STATE);
  const avatarDeadline = Date.now() + 20000;
  while (avatars.avatarLoaded < 1 && Date.now() < avatarDeadline) {
    await sleep(250);
    avatars = await evaluate(COMMUNITY_STATE);
  }
  check('community 头像使用 GitHub 官方域名或 wsrv.nl，至少一张真实加载（验证 wsrv 回退）',
    avatars.avatars >= 1 && avatars.avatarLoaded >= 1 && avatars.avatarBadSrc.length === 0
      && avatars.avatarSrcs.some(src => /wsrv\.nl/.test(src)),
    { avatars: avatars.avatars, loaded: avatars.avatarLoaded, bad: avatars.avatarBadSrc.slice(0, 3), srcs: avatars.avatarSrcs.slice(0, 3) });

  // 「查看全部」只在榜上超过 5 人时出现；数据少的时候断言它确实不出现。
  const allState = await evaluate("(() => { const button = Array.from(document.querySelectorAll('#rank button')).find(b => (b.textContent || '').includes('查看全部')); const section = document.querySelector('#rank-title')?.closest('section'); const m = /([0-9,]+) 人上榜/.exec(section?.textContent || ''); return { has: !!button, count: m ? Number(m[1].replace(/,/g, '')) : null }; })()");
  if (allState.has) {
    const clicked = await evaluate(CLICK_COMMUNITY_ALL);
    const drawer = await waitFor('community 贡献榜抽屉', async () => {
      const s = await evaluate(DRAWER_STATE);
      return s.open && s.title.includes('贡献榜') ? s : null;
    }, 10000);
    check('community「查看全部」打开贡献榜抽屉', clicked === true && drawer.open && drawer.title.includes('贡献榜'), drawer.title);
    await evaluate(CLOSE_DRAWER);
    await waitFor('community 抽屉关闭', async () => !(await evaluate(DRAWER_STATE)).open, DRAWER_CLOSE_TIMEOUT);
  } else {
    // 上榜不超过 5 人时榜单已经全部显示，本来就没有「查看全部」
    const rows = await evaluate("document.querySelectorAll('#rank [data-score-breakdown]').length");
    check('community 上榜不超过 5 人时不显示「查看全部」',
      rows <= 5 && allState.count !== null && allState.count <= 5, { rows, count: allState.count });
  }
}

async function suiteUser() {
  // 先清掉本机记住的「我」，验证默认未选人的状态。
  await evaluate("localStorage.removeItem('desk-me')");
  await goPath('user', READY_USER, '用户页就绪');

  const initial = await evaluate(USER_STATE);
  check('用户页 h1 为「用户」，说明按北京时间计日',
    initial.page === true && initial.h1 === '用户' && initial.heroLede.includes('按北京时间计日'),
    { h1: initial.h1, lede: initial.heroLede.slice(0, 80) });
  check('用户页默认未选人：不渲染个人资料、热力图与「手上正在领的论文」区块',
    initial.profile === null && initial.hasHeatSection === false && initial.hasDoingSection === false,
    { profile: initial.profile, heat: initial.hasHeatSection, doing: initial.hasDoingSection });
  check('用户页胶囊数 = activity ∪ leaderboard 去重人数',
    initial.capsules.length === expected.people,
    { capsules: initial.capsules.length, expected: expected.people });
  check('用户页胶囊按总分降序，第一个是总分最高的人，且初始都没有按下',
    initial.capsules.length > 0 && initial.capsules[0].user === expected.userName
      && initial.capsules.every(c => c.pressed === false),
    { first: initial.capsules[0] && initial.capsules[0].user, expected: expected.userName, pressed: initial.capsules.filter(c => c.pressed).length });
  check('用户页胶囊文案为「@user N 分」',
    initial.capsules.every(c => c.text.includes('@' + c.user) && /分$/.test(c.text)),
    initial.capsules.slice(0, 3).map(c => c.text));
  check('用户页「所有用户」区块标题与人数',
    initial.peopleHeader.includes('所有用户') && initial.peopleHeader.includes(expected.people + ' 人'),
    initial.peopleHeader);

  const picked = await evaluate(CLICK_FIRST_USER);
  const selected = await waitFor('用户页选中第一个用户', async () => {
    const s = await evaluate(USER_STATE);
    return s.profile && s.profile.name ? s : null;
  }, 10000);
  check('点第一个胶囊后只剩它一个 aria-pressed=true，且地址变成 /user?u=<name>',
    picked === expected.userName
      && selected.capsules.filter(c => c.pressed).length === 1 && selected.capsules[0].pressed === true
      && selected.path === USER_PATH && selected.search === '?u=' + encodeURIComponent(expected.userName) && selected.hash === '',
    { picked, path: selected.path, search: selected.search, hash: selected.hash, pressed: selected.capsules.filter(c => c.pressed).map(c => c.user) });
  check('个人资料区块 [data-user-profile] 显示 @user',
    selected.profile.name === expected.userName && selected.profile.h2.includes('@' + expected.userName)
      && selected.profile.title === '@' + expected.userName,
    selected.profile);
  check('个人资料 4 个 Readout，标签为 总分（Lean）/贡献榜/得分天数/单日最高',
    selected.readouts.length === 4
      && selected.readouts.map(r => r.label).join('|') === '总分（Lean）|贡献榜|得分天数|单日最高',
    selected.readouts);
  check('总分 Readout 与 leaderboard.points 一致',
    selected.readouts[0] && selected.readouts[0].value === expected.userPoints.toLocaleString('en-US'),
    { actual: selected.readouts[0] && selected.readouts[0].value, expected: expected.userPoints });
  check('贡献榜 Readout 显示「第 N 名」',
    selected.readouts[1] && selected.readouts[1].value === '第 ' + expected.userRank + ' 名',
    { actual: selected.readouts[1] && selected.readouts[1].value, expected: expected.userRank });
  check('得分天数 Readout 与 activity 里有分的天数一致',
    selected.readouts[2] && selected.readouts[2].value === String(expected.userDaysScored),
    { actual: selected.readouts[2] && selected.readouts[2].value, expected: expected.userDaysScored });
  const heat = heatNow();
  check('单日最高 Readout 与热力图窗口最高分一致',
    selected.readouts[3] && selected.readouts[3].value === String(heat.maxText),
    { actual: selected.readouts[3] && selected.readouts[3].value, expected: heat.maxText });
  check('个人资料下有「得分构成」行，条数与 lean_credits 明细一致',
    expected.userPartCount > 0
      ? selected.partsLine.startsWith('得分构成：')
        && selected.partsLine.replace('得分构成：', '').split('·').filter(s => s.trim()).length === expected.userPartCount
      : selected.partsLine.startsWith('还没有 Lean 得分'),
    { line: selected.partsLine.slice(0, 200), expectedParts: expected.userPartCount });
  {
    // 「我的进度」只显示 data/progress.json：三块条数、五站条数、论文顺序都直接等于 JSON（不在这里重推规则）。
    const prog = existsSync(join(ROOT, 'data', 'progress.json')) ? readData('progress') : null;
    const mine = prog && prog.users ? prog.users[expected.userName.toLowerCase()] : null;
    const p = await waitFor('用户页「进度」区块渲染', async () => {
      const s = (await evaluate(USER_STATE)).progress;
      return s.section && (s.user || s.text.includes('还没有交过论文') || s.text.includes('进度数据还在生成')) ? s : null;
    }, 10000);
    if (!prog) {
      check('没有 data/progress.json 时「进度」区块提示数据还在生成', p.text.includes('进度数据还在生成'), p);
    } else if (!mine) {
      check('progress.json 里没有这个人时「进度」区块说还没交过论文', p.text.includes('还没有交过论文'), p);
    } else {
      const fmt = n => Number(n).toLocaleString('en-US');
      const stations = prog.stages.map((_, i) => i === 0 ? mine.claimed : mine.papers.reduce((n, x) => n + (x.stages[i] || 0), 0));
      check('「进度」三块读数 = progress.json 的 todo / wait / done',
        p.user.toLowerCase() === expected.userName.toLowerCase()
          && p.tiles.join('|') === [mine.todo, mine.wait, mine.done].map(fmt).join('|'),
        { tiles: p.tiles, expected: [mine.todo, mine.wait, mine.done] });
      check('「进度」五站：第 1 站 = 领了没交的篇数，其余 = 各篇 stages 之和',
        p.stations.join('|') === stations.map(fmt).join('|'), { stations: p.stations, expected: stations });
      check('「进度」论文列表按 progress.json 顺序，先显示前 10 篇',
        p.papers.join('|') === mine.papers.slice(0, 10).map(x => x.paper).join('|'),
        { shown: p.papers, expected: mine.papers.slice(0, 10).map(x => x.paper) });
      check('「进度」最上面的「派给你的复核」= progress.json 的 duties（旧数据没有就不显示）',
        p.duties.join('|') === (mine.duties || []).map(d => d.k).join('|'), { shown: p.duties, expected: (mine.duties || []).map(d => d.k) });
    }
  }

  check('热力图是 53 周窗口的格子（≥ 360 格）',
    selected.heat !== null && selected.heat.cells === heat.cells && selected.heat.cells >= 360,
    { cells: selected.heat && selected.heat.cells, expected: heat.cells });
  check('热力图每格 data-level 都在 0–4',
    selected.heat.levels.length === selected.heat.cells && selected.heat.levels.every(l => l >= 0 && l <= 4),
    { bad: selected.heat.levels.filter(l => !(l >= 0 && l <= 4)).slice(0, 5) });
  check('热力图最后一格是北京时间今天，data-points 与当天得分一致',
    selected.heat.lastDate === heat.today && selected.heat.lastPoints === heat.points,
    { lastDate: selected.heat.lastDate, expectedToday: heat.today, points: selected.heat.lastPoints, expectedPoints: heat.points });
  check('热力图默认滚到最右（本周）：scrollLeft 等于可滚动范围',
    !!selected.scroller
      && selected.scroller.scrollLeft >= Math.max(0, selected.scroller.scrollWidth - selected.scroller.clientWidth - 1),
    selected.scroller);
  check('热力图 aria-label 带 @user 与「过去一年得分热力图」',
    selected.heat.aria.includes('@' + expected.userName) && selected.heat.aria.includes('过去一年得分热力图'),
    selected.heat.aria);
  check('热力图 Section hint 显示过去一年总分',
    selected.heatHeader.includes('过去一年得') && selected.heatHeader.includes(String(heat.totalText)),
    selected.heatHeader);

  // 选人时页面还在平滑滚动（scrollIntoView smooth）；滚动会触发 Heatmap 的 hideTip，
  // 把刚显示的 tooltip 收掉——CI 上偶发「点格子没提示」就是这么来的。
  // 先等滚动停稳、把热力图滚进视口，再点。
  await sleep(700);
  await evaluate("document.getElementById('heat')?.scrollIntoView({ block: 'center', behavior: 'auto' }); 1");
  await sleep(200);
  const cellClicked = await evaluate(CLICK_HEAT_TODAY);
  // 仍偶发被滚动收掉：没出提示就每秒重新滚进视口再点一次（先查有没有提示，有了就不再点，不会把它点掉）
  let lastClick = Date.now();
  const tipped = await waitFor('点热力图格子出现 .heat-tip', async () => {
    const s = await evaluate(USER_STATE);
    if (s.tip) return s;
    if (Date.now() - lastClick > 1000) {
      await evaluate("document.getElementById('heat')?.scrollIntoView({ block: 'center', behavior: 'auto' }); 1");
      await evaluate(CLICK_HEAT_TODAY);
      lastClick = Date.now();
    }
    return null;
  }, 8000);
  check('点热力图格子显示 .heat-tip 提示',
    cellClicked === true && tipped.tip.length > 0, tipped.tip);
  check('.heat-tip 文案含当天得分（「得 N 分」或「没有得分」）与北京日期',
    /(得 |没有得分)/.test(tipped.tip) && /^\d{4}年\d{1,2}月\d{1,2}日 /.test(tipped.tip),
    tipped.tip);

  if (expected.userClaimRows > 0) {
    check('「手上正在领的论文」首屏最多 5 行，行数与 data 里 claimed/check 一致',
      selected.hasDoingSection === true && selected.doingRows.length === Math.min(5, expected.userClaimRows),
      { rows: selected.doingRows.length, claimed: expected.userClaimRows });
    check('正在领的论文行都带 data-status（claimed / check）',
      selected.doingRows.length > 0 && selected.doingRows.every(r => r.status === 'claimed' || r.status === 'check'),
      selected.doingRows.map(r => r.status));
    check('正在领的论文行标题链接到 /results?paper=…',
      selected.doingRows.length > 0 && selected.doingRows.every(r => r.href.indexOf(RESULTS_PATH + '?paper=') === 0),
      selected.doingRows.slice(0, 2).map(r => r.href));
  } else {
    check('没有领着的论文时显示空态「现在手上没有领着的论文。」', selected.doingEmpty === true, selected.doingRows);
  }

  if (expected.userClaimRows > 5) {
    check('超过 5 篇时区块 actions 出现「查看全部 N 篇」',
      selected.allButton.includes('查看全部') && selected.allButton.includes(String(expected.userClaimRows)),
      { button: selected.allButton, expected: expected.userClaimRows });
    const allClicked = await evaluate(CLICK_USER_ALL);
    const drawer = await waitFor('用户页「查看全部」抽屉打开', async () => {
      const s = await evaluate(USER_STATE);
      return s.drawer && s.drawer.rows > 0 ? s : null;
    }, 10000);
    const firstPage = Math.min(20, expected.userClaimRows);   // 每页 20 条；不满 20 篇时就是全部
    check('「查看全部」抽屉每页 20 条（不满 20 篇时全部列出），标题带 @user 与篇数',
      allClicked === true && drawer.drawer.rows === firstPage
        && drawer.drawer.title.includes('@' + expected.userName)
        && drawer.drawer.title.includes(String(expected.userClaimRows)),
      { rows: drawer.drawer.rows, title: drawer.drawer.title });
    if (expected.userClaimRows > 20) {   // 只有一页时不显示分页
      check('抽屉分页「第 1 / N 页 · 共 M 篇」与 data 一致',
        drawer.drawer.info.includes('第 1 / ' + Math.ceil(expected.userClaimRows / 20) + ' 页')
          && drawer.drawer.info.includes('共 ' + expected.userClaimRows + ' 篇'),
        drawer.drawer.info);
    }
    await evaluate(searchFill('dialog.dialog-panel[open] input[type=search]', 'zzzz-not-a-paper'));
    const filtered = await waitFor('用户页抽屉搜索无结果', async () => {
      const s = await evaluate(USER_STATE);
      return s.drawer && s.drawer.empty ? s : null;
    }, 5000);
    check('抽屉搜不到时显示「没有匹配的论文。」且列表清空',
      filtered.drawer.empty === true && filtered.drawer.rows === 0,
      { rows: filtered.drawer.rows, empty: filtered.drawer.empty });
    await evaluate(searchFill('dialog.dialog-panel[open] input[type=search]', ''));
    await waitFor('用户页抽屉清空搜索', async () => {
      const s = await evaluate(USER_STATE);
      return s.drawer && s.drawer.rows === firstPage ? s : null;
    }, 5000);
    await evaluate(CLOSE_DRAWER);
    const closed = await waitFor('用户页「查看全部」抽屉关闭', async () => !(await evaluate(USER_STATE)).drawer, DRAWER_CLOSE_TIMEOUT);
    check('「查看全部」抽屉关闭生效', closed === true, closed);
  } else {
    check('领的论文不超过 5 篇时不出「查看全部」',
      selected.allButton === '' && selected.doingRows.length === expected.userClaimRows,
      { button: selected.allButton, rows: selected.doingRows.length });
  }

  const meClicked = await evaluate(CLICK_ME);
  const meState = await waitFor('「这是我」写进 localStorage', async () => {
    const s = await evaluate("(() => ({ stored: localStorage.getItem('desk-me') || '', text: (document.querySelector('[data-user-profile]')?.textContent || '').replace(/\\s+/g, ' ') }))()");
    return s.stored ? s : null;
  }, 5000);
  check('点「这是我」把用户名写进 localStorage.desk-me',
    meClicked === true && meState.stored === expected.userName,
    { stored: meState.stored, expected: expected.userName });
  const defaultAvatar = await evaluate("document.querySelector('.user-tool [title^=\"@\"]')?.title");
  check('「我的审计」立即显示已选用户的头像或同名占位', defaultAvatar === '@' + expected.userName, defaultAvatar);
  check('点过之后说明变成「这是你，打开「用户」默认显示」',
    meState.text.includes('这是你'), meState.text.slice(0, 120));

  await goUrl(appUrl + 'user');
  const defaulted = await waitFor('重开 /user 默认显示「我」', async () => {
    const s = await evaluate(USER_STATE);
    return s.profile && s.profile.name ? s : null;
  }, NAV_TIMEOUT);
  check('不带 ?u 重新打开 /user 时默认显示 localStorage 里的用户',
    defaulted.profile.name === expected.userName && defaulted.path === USER_PATH && defaulted.search === '' && defaulted.hash === ''
      && defaulted.capsules.filter(c => c.pressed).length === 1 && defaulted.capsules[0].pressed === true,
    { name: defaulted.profile.name, path: defaulted.path, search: defaulted.search, hash: defaulted.hash, pressed: defaulted.capsules.filter(c => c.pressed).map(c => c.user) });

  const typed = await evaluate(searchFill('#people input[type=search]', expected.userName));
  const searchState = await waitFor('用户搜索过滤胶囊', async () => {
    const s = await evaluate(USER_STATE);
    return s.capsules.length === 1 ? s : null;
  }, 5000);
  check('用户搜索按用户名过滤到 1 个胶囊',
    typed === expected.userName && searchState.capsules.length === 1 && searchState.capsules[0].user === expected.userName,
    searchState.capsules.map(c => c.user));
  check('过滤后「所有用户」hint 显示「1 人匹配」',
    searchState.peopleHeader.includes('1 人匹配'), searchState.peopleHeader);
  const emptyTyped = await evaluate(searchFill('#people input[type=search]', 'zzzz-no-such-user'));
  const emptyState = await waitFor('用户搜索无结果', async () => {
    const s = await evaluate(USER_STATE);
    return s.peopleEmpty ? s : null;
  }, 5000);
  check('搜不到用户时显示「没有匹配的用户。」',
    emptyTyped === 'zzzz-no-such-user' && emptyState.peopleEmpty === true && emptyState.capsules.length === 0,
    { empty: emptyState.peopleEmpty, capsules: emptyState.capsules.length });
  await evaluate(searchFill('#people input[type=search]', ''));
  const restored = await waitFor('清空用户搜索', async () => {
    const s = await evaluate(USER_STATE);
    return s.capsules.length === expected.people ? s : null;
  }, 5000);
  check('清空用户搜索后恢复全部胶囊', restored.capsules.length === expected.people, restored.capsules.length);

  // 窄屏下热力图卡片内横向滚动，进页默认滚到本周（桌面 1240px 下 53 周放得下，不产生滚动）。
  await cdp.send('Emulation.setDeviceMetricsOverride', { width: 390, height: 844, deviceScaleFactor: 1, mobile: false });
  try {
    await goUrl('about:blank');
    await goUrl(appUrl + 'user');
    await waitFor('390px 用户页热力图就绪', async () => {
      const s = await evaluate(USER_STATE);
      return s.profile && s.heat && s.scroller ? s : null;
    }, NAV_TIMEOUT);
    // 滚到本周是挂载后的 effect 做的，等它落地（但仍以最终读取值为准，超时就把实际值交给断言报出来）。
    let narrow = null;
    try {
      narrow = await waitFor('390px 热力图默认滚到本周', async () => {
        const s = await evaluate(USER_STATE);
        return s.scroller && s.scroller.scrollLeft > 0 ? s : null;
      }, 5000);
    } catch (e) {
      narrow = await evaluate(USER_STATE);
    }
    check('390px 下热力图在卡片内横向滚动，且默认滚到本周（scrollLeft > 0）',
      narrow.scroller.scrollWidth > narrow.scroller.clientWidth && narrow.scroller.scrollLeft > 0,
      narrow.scroller);
    const narrowDoc = await evaluate(MOBILE_STATE);
    check('390px 宽 /user 页面本身无横向滚动（超出的只有热力图卡片内部）',
      narrowDoc.overflow <= 1, narrowDoc);
  } finally {
    await cdp.send('Emulation.clearDeviceMetricsOverride');
  }
}

async function suiteTheme() {
  await goPath('', READY_HOME, '主题测试进入首页');
  await evaluate("localStorage.setItem('theme', 'dark')");
  await cdp.send('Page.reload');
  await waitFor('主题刷新后首页就绪', () => evaluate(READY_HOME), NAV_TIMEOUT);

  const dark = await evaluate(THEME_STATE);
  check('默认深色主题与按钮 aria-pressed 一致',
    dark.theme === 'dark' && dark.hasDark && dark.stored === 'dark' && dark.label === '切换到亮色' && dark.pressed === 'true',
    dark);

  const firstPaint = await evaluate("(() => ({ routeEnter: !!document.querySelector('.route-enter') }))()");
  check('首屏（刷新后）不播 .route-enter 路由进入动画', firstPaint.routeEnter === false, firstPaint);

  const toggled = await evaluate("(() => { const btn = document.querySelector('header button[aria-label=\"切换到亮色\"]'); if (!btn) return false; btn.click(); return true; })()");
  const light = await waitFor('切换到亮色主题', async () => {
    const s = await evaluate(THEME_STATE);
    return s.theme === 'light' ? s : null;
  }, 10000);
  check('切换主题后 html 属性与 localStorage 同步',
    toggled === true && light.theme === 'light' && light.hasDark === false && light.stored === 'light'
      && light.label === '切换到深色' && light.pressed === 'false',
    light);

  await cdp.send('Page.reload');
  const persisted = await waitFor('刷新后恢复亮色主题', async () => {
    const s = await evaluate(THEME_STATE);
    return s.theme === 'light' && s.stored === 'light' && s.homeReady ? s : null;
  }, NAV_TIMEOUT);
  check('刷新后主题保持亮色',
    persisted.theme === 'light' && persisted.hasDark === false && persisted.label === '切换到深色',
    persisted);

  await evaluate("(() => { const btn = document.querySelector('header button[aria-label=\"切换到深色\"]'); if (!btn) return false; btn.click(); return true; })()");
  const back = await waitFor('切回深色主题', async () => {
    const s = await evaluate(THEME_STATE);
    return s.theme === 'dark' ? s : null;
  }, 10000);
  check('切回深色主题并持久化', back.theme === 'dark' && back.hasDark === true && back.stored === 'dark', back);
}

// 回访秒开：前面的套件已经正常打开过这些页面，数据存进了本机 IndexedDB。
// 这里屏蔽所有 /data/ 请求、开全新文档再进页面：页面要靠本机存的整组数据照常显示，
// 同时提示「网络没连上，下面是某时存在本机的数据」并给重试。
const BLOCK_EXTERNAL = [
  'https://fonts.googleapis.com/*',
  'https://fonts.gstatic.com/*',
  'https://github.com/*',
  'https://avatars.githubusercontent.com/*',
];
async function suiteRevisit() {
  await cdp.send('Network.setBlockedURLs', { urls: [...BLOCK_EXTERNAL, '*/data/*'] });
  try {
    const READY_RANK = at('community') + " && document.querySelectorAll('#rank a[href^=\"" + BASE + "user?u=\"]').length > 0";
    for (const [path, ready, name] of [
      ['results', READY_LEAN_PAGE, '论文页（赏金榜 + Lean 列表）'],
      ['community', READY_RANK, '贡献榜'],
    ]) {
      await goUrl('about:blank');
      await goPath(path, ready, '断网回访 ' + name + ' 就绪');
      const note = await waitFor('断网回访 ' + name + ' 出提示', async () => evaluate(
        "(() => { const a = document.querySelector('main [role=alert]'); return a && /存在本机的数据/.test(a.textContent) ? { text: a.textContent.trim(), retry: !!a.querySelector('button') } : null })()"), NAV_TIMEOUT);
      check('断网回访：' + name + ' 用本机存的数据显示，并提示是哪时的数据、可重试',
        /网络没连上，下面是 \d\d-\d\d \d\d:\d\d 存在本机的数据/.test(note.text) && note.retry, note);
    }
    // 断网回访论文页：白话说明和跳过理由（lean_text.json）也从本机来，展开第一份不该停在「还在加载」。
    await goUrl('about:blank');
    await goPath('results', READY_LEAN_PAGE, '断网回访论文页（看展开）');
    await evaluate("(() => { const d = document.querySelector('#lean details'); if (d && !d.open) d.querySelector('summary').click(); return true })()");
    const offlineText = await waitFor('断网回访：展开第一份有文字', async () => evaluate(
      "(() => { const d = document.querySelector('#lean details'); if (!d || !d.open || d.querySelector('.lean-text-pending')) return null; const claims = d.querySelectorAll('ul.space-y-3 > li').length; const h4 = d.querySelector('h4'); return { plain: d.querySelectorAll('.claim-plain').length, skipped: h4 ? d.querySelectorAll('h4 + ul > li').length : (claims ? 0 : d.querySelectorAll('ul > li').length), failed: !!d.querySelector('.lean-text-failed') } })()"), 20000);
    // 条数从 data/lean.json 现算：第一份没有任何文字时 0 = 0 也成立，但不会把「文字没取到」当通过。
    check('断网回访：论文页展开第一份，白话说明 / 跳过的结论条数和数据一致（用本机存的文字）',
      !!offlineText && !offlineText.failed && offlineText.plain === expected.leanFirstPlain && offlineText.skipped === expected.leanFirstSkipped,
      { ...offlineText, expectedPlain: expected.leanFirstPlain, expectedSkipped: expected.leanFirstSkipped });
    // 数据格式版本不同的快照不能用（旧格式数据碰到新代码可能白屏）：改掉版本号后断网回访，应直接报加载失败。
    const marked = await evaluate(`new Promise((resolve) => {
      const req = indexedDB.open('paper-audit-desk-data');
      req.onsuccess = () => {
        const tx = req.result.transaction('groups', 'readwrite');
        const store = tx.objectStore('groups');
        let n = 0;
        tx.oncomplete = () => resolve(n);
        store.openCursor().onsuccess = (e) => {
          const cursor = e.target.result;
          if (!cursor) return;
          cursor.update({ ...cursor.value, format: 0 });
          n++;
          cursor.continue();
        };
      };
      req.onerror = () => resolve(-1);
    })`);
    await goUrl('about:blank');
    await goUrl(appUrl + 'community');
    const plain = await waitFor('别的格式版本的快照被丢弃', async () => evaluate(
      "(() => { const a = document.querySelector('main [role=alert]'); return a ? a.textContent.trim() : null })()"), NAV_TIMEOUT);
    check('断网回访：别的数据格式版本存的快照不用，直接报加载失败', marked > 0 && !/存在本机/.test(plain) && /数据加载失败/.test(plain), { marked, plain });
    // 只有 lean_text.json 取不到（大文件断线），本机也没有能用的：列表照常显示，展开处说文字没取到并给重试。
    await cdp.send('Network.setBlockedURLs', { urls: [...BLOCK_EXTERNAL, '*/data/lean_text.json'] });
    await goUrl('about:blank');
    await goPath('results', READY_LEAN_PAGE, '只断 lean_text 进论文页');
    await evaluate("(() => { const d = document.querySelector('#lean details'); if (d && !d.open) d.querySelector('summary').click(); return true })()");
    const textFail = await waitFor('lean_text 没取到的提示', async () => evaluate(
      "(() => { const f = document.querySelector('#lean details[open] .lean-text-failed'); return f ? { text: f.textContent.trim(), retry: !!f.querySelector('button'), rows: document.querySelectorAll('#lean details').length } : null })()"), NAV_TIMEOUT);
    check('lean_text 没取到：列表照常显示，展开处提示文字没取到并可重试',
      textFail.rows > 0 && /没取到/.test(textFail.text) && textFail.retry, textFail);
  } finally {
    await cdp.send('Network.setBlockedURLs', { urls: BLOCK_EXTERNAL });
  }
}

async function suiteHeader() {
  await goPath('', READY_HOME, '页头测试进入首页');
  const d = await evaluate(HEADER_STATE);
  // 顶栏去掉下拉后，QQ 群号复制和 GitHub 仓库链接放在页脚。
  check('页脚有 QQ 群号复制按钮（aria-label「复制 QQ 群号 832636034」）',
    d.qq === true && d.qqLabel === '复制 QQ 群号 832636034',
    { label: d.qqLabel });
  check('页脚有 GitHub 仓库链接，页头有主题切换按钮',
    d.github === true && d.themeBtn === true,
    { github: d.github, themeBtn: d.themeBtn });
  check('页头有 .scroll-progress 滚动进度线', d.scrollProgress === true, d.scrollProgress);

  await evaluate(CLIPBOARD_MOCK);
  const clicked = await evaluate(CLICK_QQ);
  const copied = await waitFor('QQ 群号写入剪贴板并反馈「已复制」', async () => {
    const s = await evaluate(HEADER_STATE);
    return s.copied === '832636034' && s.qqText.includes('已复制') ? s : null;
  }, 1200);
  check('点 QQ 群号按钮复制 832636034 且 1.6s 内文案含「已复制」',
    clicked === true && copied.copied === '832636034' && copied.qqText.includes('已复制'),
    { copied: copied.copied, text: copied.qqText });
}

async function suiteReducedMotion() {
  await cdp.send('Emulation.setEmulatedMedia', {
    features: [{ name: 'prefers-reduced-motion', value: 'reduce' }],
  });
  try {
    const matched = await evaluate("window.matchMedia('(prefers-reduced-motion: reduce)').matches");
    check('reduced-motion 模拟生效', matched === true, matched);

    await goPath('results', READY_RESULTS, '动效降级进入论文页');
    await evaluate(OPEN_ARCHIVE);
    await waitFor('动效降级展开旧流程档案', async () => (await evaluate(READY_ARCHIVE)) === true, NAV_TIMEOUT);
    await evaluate(CLICK_FIRST_RESULT);
    const panel = await waitFor('reduced-motion 打开抽屉', async () => {
      const s = await evaluate("(() => { const el = document.querySelector('dialog.dialog-panel[open] .drawer-panel'); if (!el) return null; const cs = getComputedStyle(el); return { transitionDuration: cs.transitionDuration, animationDuration: cs.animationDuration, transitionProperty: cs.transitionProperty }; })()");
      return s || null;
    }, 10000);
    const toMs = v => String(v).split(',').map(s => s.trim()).map(s => {
      if (s === 'none') return 0;
      if (s.endsWith('ms')) return parseFloat(s);
      if (s.endsWith('s')) return parseFloat(s) * 1000;
      return NaN;
    });
    const transitions = toMs(panel.transitionDuration);
    const animations = toMs(panel.animationDuration);
    check('reduced-motion 下 .drawer-panel 的 transition/animation 时长全部 ≤ 1ms',
      transitions.length > 0 && transitions.every(n => Number.isFinite(n) && n <= 1)
        && animations.every(n => Number.isFinite(n) && n <= 1),
      { transitionDuration: panel.transitionDuration, animationDuration: panel.animationDuration });

    await evaluate(CLOSE_DRAWER);
    const gone = await waitFor('reduced-motion 关闭抽屉', async () => !(await evaluate(DRAWER_STATE)).open, DRAWER_CLOSE_TIMEOUT);
    check('reduced-motion 下关闭抽屉生效', gone === true, gone);
  } finally {
    await cdp.send('Emulation.setEmulatedMedia', { media: '', features: [] });
  }

  const cleared = await evaluate("window.matchMedia('(prefers-reduced-motion: reduce)').matches");
  check('复位 prefers-reduced-motion 模拟后恢复动态效果', cleared === false, cleared);
}

async function suiteLegacy() {
  const ap = expected.archivePaper;
  // 旧 results.html?paper=… 迁移到 /results?paper=…：这篇没有 Lean，页面给出「看它在旧流程档案里的报告 →」按钮，点开是旧报告抽屉。
  await goUrl(appUrl + 'results.html?paper=' + ap);
  const legacyResults = await waitFor('旧 results.html 迁移', async () => {
    const s = await evaluate("(() => ({ path: location.pathname, search: location.search, hash: location.hash, button: Array.from(document.querySelectorAll('main button')).some(b => b.textContent.includes('看它在旧流程档案里的报告')), query: document.querySelector('#lean input[type=search]')?.value ?? null }))()");
    return s.path === RESULTS_PATH && s.search === '?paper=' + ap && s.hash === '' && s.button ? s : null;
  }, 20000);
  check('旧 results.html?paper=… 迁移到 /results?paper=…（地址不带 #，Lean 搜索框带上论文号，出现旧档案报告按钮）',
    legacyResults.path === RESULTS_PATH && legacyResults.search === '?paper=' + ap && legacyResults.hash === ''
      && legacyResults.query === ap && legacyResults.button === true,
    legacyResults);
  const legacyClicked = await evaluate(CLICK_ARCHIVE_REPORT);
  const legacyReport = await waitFor('旧 results.html 抽屉报告', async () => {
    const s = await evaluate(DRAWER_STATE);
    return s.open && s.reportLen > 500 ? s : null;
  }, 30000);
  check('旧 results.html 迁移后点按钮打开旧档案报告抽屉且报告正常',
    legacyClicked === true && legacyReport.reportLen > 500 && legacyReport.text.includes(ap),
    { reportLen: legacyReport.reportLen, path: legacyReport.path, search: legacyReport.search });
  await evaluate(CLOSE_DRAWER);
  await waitFor('旧 results.html 抽屉关闭', async () => !(await evaluate(DRAWER_STATE)).open, DRAWER_CLOSE_TIMEOUT);

  // 旧页内锚点 findings.html#p-… → /findings?paper=…
  await goUrl(appUrl + 'findings.html#p-2210.12249');
  const legacyFindings = await waitFor('旧 findings.html#p- 迁移', async () => {
    const s = await evaluate("(() => { const el = document.getElementById('paper-2210.12249'); return { path: location.pathname, search: location.search, hash: location.hash, open: el ? el.open : null, scrollY: window.scrollY }; })()");
    return s.path === FINDINGS_PATH && s.search === '?paper=2210.12249' && s.hash === '' && s.open === true ? s : null;
  }, 20000);
  check('旧 findings.html#p-… 迁移到 /findings?paper=… 并展开对应条目（不带 #）',
    legacyFindings.path === FINDINGS_PATH && legacyFindings.search === '?paper=2210.12249'
      && legacyFindings.hash === '' && legacyFindings.open === true,
    legacyFindings);

  // 旧页内锚点 join.html#branch-… → /join?branch=…
  await goUrl(appUrl + 'join.html#branch-seq');
  const legacyJoin = await waitFor('旧 join.html#branch- 迁移', async () => {
    const s = await evaluate('({ path: location.pathname, search: location.search, hash: location.hash })');
    return s.path === JOIN_PATH && s.search === '?branch=seq' && s.hash === '' ? s : null;
  }, 20000);
  check('旧 join.html#branch-… 迁移到 /join?branch=…（不带 #）',
    legacyJoin.path === JOIN_PATH && legacyJoin.search === '?branch=seq' && legacyJoin.hash === '',
    legacyJoin);

  await goUrl(appUrl + 'community.html');
  const legacyCommunity = await waitFor('旧 community.html 迁移', async () => {
    const s = await evaluate('({ path: location.pathname, search: location.search, hash: location.hash })');
    return s.path === BASE + 'community' && s.search === '' && s.hash === '' ? s : null;
  }, 20000);
  check('旧 community.html 迁移到 /community（不带 #）',
    legacyCommunity.path === BASE + 'community' && legacyCommunity.search === '' && legacyCommunity.hash === '',
    legacyCommunity);

  await goUrl(appUrl + 'user.html?u=' + encodeURIComponent(expected.userName));
  const legacyUser = await waitFor('旧 user.html?u=… 迁移', async () => {
    const s = await evaluate("(() => ({ path: location.pathname, search: location.search, hash: location.hash, profile: document.querySelector('[data-user-profile]')?.getAttribute('data-user-profile') || '' }))()");
    // 迁移后还要等用户数据到位：只等路径会在个人区块渲染前就通过。
    return s.path === USER_PATH && s.search === '?u=' + encodeURIComponent(expected.userName) && s.hash === ''
      && s.profile === expected.userName ? s : null;
  }, 20000);
  check('旧 user.html?u=<name> 迁移到 /user?u=<name> 并选中该用户（不带 #）',
    legacyUser.path === USER_PATH && legacyUser.search === '?u=' + encodeURIComponent(expected.userName)
      && legacyUser.hash === '' && legacyUser.profile === expected.userName,
    legacyUser);

  {
    // 命题列表的「谁负责」只翻译 data/owners.json（lean_desk.claim_owners）：挑一篇有负责人的论文，打开那份形式化看。
    const prog = existsSync(join(ROOT, 'data', 'owners.json')) ? readData('owners') : null;
    const lean = readData('lean');
    const owned = prog && prog.owners ? Object.keys(prog.owners).find(id => lean.claims[id]) : null;
    if (owned) {
      const paper = lean.claims[owned].paper;
      const ids = Object.keys(prog.owners).filter(id => (lean.claims[id] || {}).paper === paper);
      await goUrl(appUrl + 'results?paper=' + encodeURIComponent(paper));
      const form = lean.claims[owned].form;
      const o = await waitFor('命题列表的「谁负责」', async () => {
        // 命题要展开那份形式化才渲染（LeanFormRow 懒加载）
        const s = await evaluate("(() => { const d = Array.from(document.querySelectorAll('#lean details')).find(x => (x.querySelector(':scope > summary')?.textContent || '').includes(" + JSON.stringify(form) + ")); if (d && !d.open) d.open = true; return Array.from(document.querySelectorAll('#lean [data-claim-owner]'), el => ({ code: el.getAttribute('data-claim-owner'), text: el.textContent.trim() })); })()");
        return s.length ? s : null;
      }, 20000);
      check('命题列表「谁负责」：代码都来自 owners.json，文案是 says 的说明，条数不超过这篇的 owners',
        o.length <= ids.length && o.every(x => prog.says[x.code] && x.text.startsWith('谁负责：') && x.text.includes(prog.says[x.code])),
        { shown: o.slice(0, 3), owners: ids.length });
    } else {
      check('还没有 data/owners.json（机器人第一次写出之前）：命题列表不显示「谁负责」', true, null);
    }
  }

  // 旧 HashRouter 地址（#/…）：入口脚本在 React 挂载前 replaceState 成正式路径，地址栏不留 #。
  await goUrl(appUrl + '#/results?paper=2210.12249');
  const legacyHashResults = await waitFor('旧 #/results?paper= 迁移', async () => {
    const s = await evaluate("(() => ({ path: location.pathname, search: location.search, hash: location.hash, query: document.querySelector('#lean input[type=search]')?.value ?? null }))()");
    return s.path === RESULTS_PATH && s.search === '?paper=2210.12249' && s.hash === '' && s.query === '2210.12249' ? s : null;
  }, 20000);
  check('旧 #/results?paper=… 迁移到 /results?paper=…（地址栏不带 #）',
    legacyHashResults.path === RESULTS_PATH && legacyHashResults.search === '?paper=2210.12249'
      && legacyHashResults.hash === '' && legacyHashResults.query === '2210.12249',
    legacyHashResults);

  await goUrl(appUrl + '#/user?u=' + encodeURIComponent(expected.userName));
  const legacyHashUser = await waitFor('旧 #/user?u= 迁移', async () => {
    const s = await evaluate("(() => ({ path: location.pathname, search: location.search, hash: location.hash, profile: document.querySelector('[data-user-profile]')?.getAttribute('data-user-profile') || '' }))()");
    return s.path === USER_PATH && s.search === '?u=' + encodeURIComponent(expected.userName) && s.hash === ''
      && s.profile === expected.userName ? s : null;
  }, 20000);
  check('旧 #/user?u=<name> 迁移到 /user?u=<name> 并选中该用户（不带 #）',
    legacyHashUser.path === USER_PATH && legacyHashUser.search === '?u=' + encodeURIComponent(expected.userName)
      && legacyHashUser.hash === '' && legacyHashUser.profile === expected.userName,
    legacyHashUser);

  // 旧 #/lean?paper=… 先被入口脚本换成 /lean?paper=…，再由 React 的 KeepQuery 路由跳到 /results?paper=…
  const leanPaper = expected.leanFirstPaper;
  await goUrl(appUrl + '#/lean?paper=' + leanPaper);
  const legacyLean = await waitFor('旧 #/lean?paper= 迁移', async () => {
    const s = await evaluate("(() => ({ path: location.pathname, search: location.search, hash: location.hash, query: document.querySelector('#lean input[type=search]')?.value ?? null }))()");
    return s.path === RESULTS_PATH && s.search === '?paper=' + leanPaper && s.hash === '' && s.query === leanPaper ? s : null;
  }, 20000);
  check('旧 #/lean?paper=… 迁移到 /results?paper=…（查询保留、不带 #）',
    legacyLean.path === RESULTS_PATH && legacyLean.search === '?paper=' + leanPaper
      && legacyLean.hash === '' && legacyLean.query === leanPaper,
    legacyLean);

  await goUrl(appUrl + '?direction=nt#directions');
  await waitFor('旧首页筛选链接进入看板', () => evaluate("location.pathname === '" + BASE + "dashboard' && document.querySelectorAll('#directions [role=progressbar]').length === 1"), NAV_TIMEOUT);
  const oldFilters = await evaluate("Object.fromEntries(new URLSearchParams(location.search))");
  check('原方向链接保留研究方向和目标区块', oldFilters.direction === 'nt' && oldFilters.section === 'directions', oldFilters);

  await goUrl(appUrl + '#/');
  const legacyHome = await waitFor('旧 #/ 迁移到首页', async () => {
    const s = await evaluate("(() => ({ path: location.pathname, search: location.search, hash: location.hash, ready: (" + READY_HOME + ") }))()");
    return s.path === BASE && s.search === '' && s.hash === '' && s.ready ? s : null;
  }, 20000);
  check('旧 #/ 迁移到首页正式路径 /（地址栏不带 #）',
    legacyHome.path === BASE && legacyHome.search === '' && legacyHome.hash === '' && legacyHome.ready === true,
    { path: legacyHome.path, search: legacyHome.search, hash: legacyHome.hash });
}

/**
 * 构建产物检查：/lean、/recommend 的静态跳转页与 7 条正式路由的静态页由 prerender 生成，
 * preview 里 /lean、/recommend 实际都会先落到这两份 HTML（上面套件已验证跳转结果）。
 */
async function suiteStatic() {
  const read = name => readFileSync(join(DIST_DIR, name), 'utf8');
  const lean = read('lean.html');
  const recommend = read('recommend.html');
  check('dist/lean.html 是 noindex 跳转页，目标是 /paper-audit-desk/results',
    /noindex,follow/.test(lean) && lean.includes('content="0;url=/paper-audit-desk/results"'), lean.slice(0, 160));
  check('dist/recommend.html 是 noindex 跳转页，目标是 /paper-audit-desk/join?section=recommend',
    /noindex,follow/.test(recommend) && recommend.includes('content="0;url=/paper-audit-desk/join?section=recommend"'), recommend.slice(0, 160));

  const pages = [['index.html', '/'], ['dashboard.html', '/dashboard'], ['join.html', '/join'], ['findings.html', '/findings'], ['results.html', '/results'], ['community.html', '/community'], ['user.html', '/user']];
  const missing = pages.filter(([file]) => !existsSync(join(DIST_DIR, file))).map(([file]) => file);
  const badCanonical = pages.filter(([file, route]) => {
    try {
      const html = read(file);
      return !html.includes('rel="canonical" href="https://lizaixi01.github.io/paper-audit-desk' + route + '"');
    } catch (e) { return true; }
  }).map(([file]) => file);
  check('prerender 生成 7 条正式路由静态页，canonical 指向对应正式路径',
    missing.length === 0 && badCanonical.length === 0, { missing, badCanonical });

  const notFound = read('404.html');
  const sitemap = read('sitemap.xml');
  const locs = (sitemap.match(/<loc>/g) || []).length;
  check('404.html 是 noindex 且没有 canonical；sitemap 只列 7 条正式路由；robots 指向 sitemap',
    /noindex,follow/.test(notFound) && !notFound.includes('rel="canonical"')
      && locs === pages.length && sitemap.includes("/dashboard</loc>") && !sitemap.includes('/lean') && !sitemap.includes('/recommend')
      && read('robots.txt').includes('Sitemap: https://lizaixi01.github.io/paper-audit-desk/sitemap.xml'),
    { locs });
}

async function suiteMobile() {
  await cdp.send('Emulation.setDeviceMetricsOverride', {
    width: 390,
    height: 844,
    deviceScaleFactor: 1,
    mobile: false,
  });
  try {
    for (const route of ROUTES) {
      await goPath(route.path, route.ready, '390px ' + route.name + ' 就绪');
      const m = await evaluate(MOBILE_STATE);
      check('390px 宽 ' + route.name + ' 无横向滚动', m.overflow <= 1, m);
      if (route.path === 'join') {
        const prompt = await evaluate(`(() => {
          const box = document.querySelector('main details.instruction-sheet');
          const button = box.querySelector('summary');
          const closed = !box.open;
          button.click();
          const readable = box.open && box.querySelector('pre').offsetHeight > 0;
          const overflow = document.documentElement.scrollWidth - innerWidth;
          button.click();
          return { closed, readable, overflow, closes: !box.open };
        })()`);
        check('390px 加入页的参与指令默认折叠，能展开阅读并再次收起',
          prompt.closed && prompt.readable && prompt.overflow <= 1 && prompt.closes, prompt);
        const steps = await evaluate(`(() => {
          const steps = [...document.querySelectorAll('#flow li details')];
          const second = steps[1];
          if (!second || second.open || !steps[0].open) return false;
          second.querySelector('summary').click();
          const opened = second.open && !!second.querySelector('p').textContent;
          second.querySelector('summary').click();
          return steps.length === 4 && opened && !second.open;
        })()`);
        check('390px 加入页可独立展开和收起提交流程中的步骤', steps, steps);
        await checkDirectionDeck(true);
        await checkDirectionPicker(true);
      }
      if (route.path === 'results') {
        await evaluate("document.querySelector('.phone-filter').click()");
        const options = await waitFor('390px 打开论文分类', async () =>
          evaluate("document.querySelectorAll('dialog[open] .paper-options button').length"), 3000);
        const views = await evaluate("document.querySelectorAll('#lean .lean-views button').length");
        check('390px 论文分类与桌面筛选项数量一致', options > 1 && options === views, { options, views });
        await evaluate("document.querySelector('dialog[open] .paper-options [aria-pressed=true]').click()");
        await waitFor('关闭分类选择器', async () => evaluate("!document.querySelector('dialog[open]')"), 3000);
      }
    }

    for (const route of [
      { path: 'results', ready: READY_RESULTS, name: '论文页旧流程档案', archive: true },
      { path: 'results?section=bounty', ready: READY_BOUNTY, name: '论文页赏金榜' },
    ]) {
      await goPath(route.path, route.ready, '390px ' + route.name + ' 账本行就绪');
      if (route.archive) {
        await evaluate(OPEN_ARCHIVE);
        await waitFor('390px 展开旧流程档案', async () => (await evaluate(READY_ARCHIVE)) === true, NAV_TIMEOUT);
        const archiveDoc = await evaluate(MOBILE_STATE);
        check('390px 宽 论文页展开旧流程档案后无横向滚动', archiveDoc.overflow <= 1, archiveDoc);
      }
      const rows = await evaluate(LEDGER_LAYOUT_STATE);
      check('390px 宽 ' + route.name + ' 账本行改成 flex 两行且子元素不越界',
        rows.length > 0 && rows.every(r => r.display === 'flex' && r.wrap === 'wrap' && r.kids >= 4 && r.inBounds && r.actionBelowTitle),
        rows);
    }

    // 半屏以上顶栏直接放六个链接、不挂下拉也没有「目录」；手机宽度才收进全屏菜单。
    for (const width of [1024, 820, 700, 390]) {
      await cdp.send('Emulation.setDeviceMetricsOverride', { width, height: 800, deviceScaleFactor: 1, mobile: false });
      await goPath('results', READY_LEAN_PAGE, width + 'px 论文页就绪');
      const mobile = width <= 640;
      const trigger = mobile ? '.menu-trigger' : '.desk-nav .nav-link';
      await waitFor('导航适配 ' + width + 'px', async () => evaluate("!!document.querySelector('" + trigger + "')"), NAV_TIMEOUT);
      if (mobile) {
        await evaluate("document.querySelector('.menu-trigger').click()");
        await evaluate("document.querySelector('#menu-papers').click()");
        await waitFor('论文库菜单展开', async () => evaluate('!!document.querySelector("#menu-items-papers:not([inert]) .saved-trigger")'), NAV_TIMEOUT);
      }
      await sleep(450);   // 等全屏菜单展开、顶栏下划线滑到当前页（过渡 .26s）
      const nav = await evaluate(`(() => {
        const box = selector => document.querySelector(selector)?.getBoundingClientRect();
        const dialog = box('.quick-menu[open]');
        const buttons = box('.menu-actions');
        const slots = Array.from(document.querySelectorAll('.desk-nav .nav-link'));
        const rail = box('.desk-nav');
        const bar = box('.global-bar');
        return {
          noOverflow: document.documentElement.scrollWidth <= innerWidth + 1,
          primary: slots.map(a => a.textContent.trim()).join('|'),
          inRail: slots.every(a => a.offsetWidth && a.getBoundingClientRect().left >= rail.left - 1 && a.getBoundingClientRect().right <= rail.right + 1),
          oneLine: slots.every(a => a.getBoundingClientRect().height <= bar.height + 1 && a.getClientRects().length === 1),
          drops: document.querySelectorAll('header .nav-drop, header .nav-disclosure').length,
          // 下划线（.desk-nav::before，1px 宽、按 --rail-width 横向拉伸）要和当前链接左右对齐。
          underline: (() => {
            const link = document.querySelector('.desk-nav .nav-link[aria-current=page]');
            if (!link) return null;
            const m = new DOMMatrixReadOnly(getComputedStyle(document.querySelector('.desk-nav'), '::before').transform);
            const r = link.getBoundingClientRect();
            const left = rail.left + m.e, right = left + m.a;
            return { dl: Math.round(left - r.left), dr: Math.round(right - r.right) };
          })(),
          me: (document.querySelector('header .user-tool')?.offsetWidth || 0) > 0,
          contents: document.querySelectorAll('header .journal-contents').length,
          full: dialog?.width === innerWidth && dialog?.height === innerHeight && buttons.bottom <= innerHeight,
          groups: document.querySelectorAll('.menu-row').length,
        };
      })()`);
      check(width + 'px 导航不溢出，顶栏没有目录按钮', nav.noOverflow && nav.contents === 0, nav);
      if (mobile) {
        check(width + 'px 显示全屏菜单和底部操作', nav.full && nav.groups === 6, nav);
        await evaluate("document.querySelector('#menu-findings').click()");
        check('切换分组收起论文库，问题条目可访问',
          await evaluate(`document.querySelector('#menu-items-papers').inert && !document.querySelector('#menu-items-findings').inert`));
        await evaluate("document.querySelector('.menu-heading button').click()");
      } else {
        check(width + 'px 顶栏六个链接和「我的」均可见、不换行、没有下拉',
          nav.primary === NAV_NAMES && nav.inRail && nav.oneLine && nav.drops === 0 && nav.me, nav);
        check(width + 'px 当前页下划线和链接左右对齐（误差 ≤2px）',
          !!nav.underline && Math.abs(nav.underline.dl) <= 2 && Math.abs(nav.underline.dr) <= 2, nav.underline);
      }
    }
    await cdp.send('Emulation.setDeviceMetricsOverride', { width: 390, height: 844, deviceScaleFactor: 1, mobile: false });
  } finally {
    await cdp.send('Emulation.clearDeviceMetricsOverride');
  }
}

/* ── 初始化数据期望值 ───────────────────────────────────── */

function readData(name) {
  return JSON.parse(readFileSync(join(ROOT, 'data', name + '.json'), 'utf8'));
}

function buildExpected() {
  const overview = readData('overview');
  const directions = readData('directions');
  const tasks = readData('tasks');
  const papers = readData('papers');
  const submissions = readData('submissions');
  const findings = readData('findings');
  const leanQueue = readData('lean_queue');
  const claims = readData('claims');
  const badges = readData('badges');
  const leaderboard = readData('leaderboard');
  const lean = readData('lean');
  const activity = readData('activity');
  const leanCredits = readData('lean_credits');

  const known = new Set(papers.map(p => p.id));
  // 深链 / 旧地址测试用的论文：在旧流程档案里、还没有 Lean、报告原文超过 1000 字（抽屉断言渲染后正文 > 500）、标题带公式（抽屉有 KaTeX 断言）。
  const leanPaperSet = new Set(Object.values(lean.forms || {}).map(f => f.paper));
  const reportLen = id => { const f = join(ROOT, 'reports', id + '.md'); return existsSync(f) ? readFileSync(f, 'utf8').length : 0; };
  const archivePaper = (papers.find(p => !String(p.id).includes('/') && !leanPaperSet.has(p.id)
    && String(p.title || '').includes('$') && reportLen(p.id) > 1000) || {}).id || '';
  if (!archivePaper) throw new Error('数据里找不到「旧档案里、还没有 Lean、报告和标题公式都有」的论文，深链测试没法挑样本');
  const peerOnly = new Set(
    submissions
      .filter(s => s.status !== 'rejected' && !known.has(s.paper))
      .map(s => s.paper),
  );
  const leadPapers = new Set(
    leanQueue
      .filter(x => ['queued', 'in_progress'].includes(String(x.lean && x.lean.status)))
      .map(x => x.paper),
  );
  const fmt = n => Number(n).toLocaleString('en-US');
  const pioneersCount = badges.filter(b => b.badge === 'pioneer').length;
  const term = v => String(v == null ? '' : v).trim().toLowerCase().replace(/^@/, '');
  const isTrue = v => v === true || v === 'True' || v === 'true' || v === 1 || v === '1';
  const boardTop = leaderboard.filter(b => Number(b.points) > 0).length;

  // ── 首页 / 加入页统计：照搬 web/src/lib/stats.ts（overviewSets / problemStages / poolState / participants）──
  // 早期结果：findings.json 里 source 不是 desk 的论文。
  const early = [...new Set(findings.filter(f => String(f.source == null ? '' : f.source) !== 'desk').map(f => f.paper))];
  const found = overview.found || [];
  const auditedSet = new Set((overview.audited || []).map(String));
  const problemSet = new Set([...found.map(f => String(f.paper)), ...early]);
  const foundSeen = new Set(found.map(f => String(f.paper)));
  const stageCount = name => found.filter(f => f.stage === name).length;
  const earlyExtra = early.filter(p => !foundSeen.has(p)).length;
  const stages = {
    published: found.length - stageCount('pending') + earlyExtra,   // 早期结果、旧数据里的 publishing 都算进已公示
    pending: stageCount('pending'),
    early: earlyExtra,
    total: found.length + earlyExtra,
  };
  // desk.ts isOpen：没人领、在 check、或 done 但还有线索。
  const isOpenTask = id => { const c = claims[id]; return !c || c.status === 'check' || (c.status === 'done' && (c.leads || []).length > 0); };
  const poolStateOf = t => {
    if (auditedSet.has(t.id)) return 'audited';
    if (claims[t.id]?.status === 'claimed') return 'doing';
    if (overview.owned_unreviewed?.[t.id]) return 'other';   // 已有归属：不可领，也不算在做
    const skipped = Array.isArray(t.skip_reports) ? t.skip_reports.length > 0 : isTrue(t.skip_reports);
    if (isOpenTask(t.id) && !skipped) return 'open';
    return 'other';
  };
  const zero = () => ({ total: 0, audited: 0, doing: 0, open: 0, other: 0, problems: 0 });
  const pool = zero();
  const byTopic = {};
  tasks.forEach(t => {
    const topic = String(t.topic == null ? '' : t.topic);
    const row = (byTopic[topic] = byTopic[topic] || zero());
    const state = poolStateOf(t);
    for (const r of [pool, row]) {
      r.total += 1;
      r[state] += 1;
      if (problemSet.has(t.id)) r.problems += 1;
    }
  });
  const dirStats = directions.map(d => {
    const c = byTopic[String(d.id)] || zero();
    return { id: String(d.id), desc: String(d.desc || ''), issues: c.problems > 0 ? fmt(c.problems) + ' 篇有问题' : '', stats: '已审 ' + fmt(c.audited) + ' · 可领 ' + fmt(c.open), ...c };
  });
  // 参与者 = 贡献榜 points > 0 的人 ∪ claims 里 status=claimed 的人（term 后去重）。
  const activeUsers = new Set();
  leaderboard.forEach(b => { if (b.user && Number(b.points) > 0) activeUsers.add(term(b.user)); });
  Object.values(claims).forEach(c => { if (c && c.user && c.status === 'claimed') activeUsers.add(term(c.user)); });
  // 问题页三块：已公示（desk findings + lean_queue 里 lean_confirmed 且不在 findings 的）/ 复核中 / 早期结果。
  const findingPapers = new Set(findings.map(f => f.paper));
  // The queue can carry a confirmed counterexample ahead of public review.
  const awaitingReview = new Set(found.filter(f => f.stage === 'pending').map(f => f.paper));
  const queueConfirmed = leanQueue.filter(x => !awaitingReview.has(x.paper) && x.lean && x.lean.status === 'lean_confirmed' && !findingPapers.has(x.paper)).map(x => x.paper);
  // 只有笔误或轻微问题的（desk 来源、sev 是笔误或轻微）不算「找到问题」，问题页单列「只有笔误或轻微问题」
  const isDeskMisprint = f => String(f.source == null ? '' : f.source) === 'desk' && ['笔误', '轻微'].includes(String(f.sev || ''));
  const deskFindings = findings.filter(f => String(f.source == null ? '' : f.source) === 'desk' && !isDeskMisprint(f)).map(f => f.paper);
  // 另有实质性问题在等 AI 复核的（overview.found 里）不算「只有笔误」，和首页 misprints 同一口径，放进「复核中」
  const foundPapers = new Set(found.map(f => String(f.paper)));
  const misprintFindings = findings.filter(f => isDeskMisprint(f) && !foundPapers.has(String(f.paper))).map(f => f.paper);
  const earlyFindings = findings.filter(f => String(f.source == null ? '' : f.source) !== 'desk').map(f => f.paper);
  const shown = new Set([...deskFindings, ...misprintFindings, ...earlyFindings, ...queueConfirmed]);
  const reviewing = found.filter(f => f.stage === 'pending' && !shown.has(f.paper)).map(f => ({ paper: String(f.paper), stage: f.stage }));

  // Lean 命题读数与 Overview 的 leanKpis / leanFormEntries 口径一致。
  const leanForms = Object.values(lean.forms || {});
  const leanClaims = Object.values(lean.claims || {});
  const sameUser = (a, b) => term(a && a.user) === term(b && b.user);
  const confirmedLean = c => {
    if (!c || c.status !== 'refuted') return false;
    const all = lean.claims || {};
    return (c.equiv || []).some(e => {
      const other = all[e.other];
      return other && ['second', 'frozen', 'proved', 'refuted'].includes(other.status) && !sameUser(other, c);   // ci.VALID_PARTNER_STATUSES
    });
  };
  // 与 web/src/lib/desk.ts 的 isLeanDone 同口径：证伪 + 他人第二版等价（非作废）+ 没有未处理的异议，
  // 且已重算核对，或自动关卡通过（过了关卡就公示，没有公示期）。
  const hasOpenReport = c => ((c && c.reports) || []).some(r => String((r && r.status) || '') === 'open');
  const leanDone = leanClaims.filter(c => {
    if (!confirmedLean(c) || hasOpenReport(c)) return false;
    if (c.checked) return true;
    const judge = c && c.judge;
    return isTrue(judge && judge.passed);
  }).length;

  // ── 贡献榜 / 用户页（新结构）────────────────────────────────
  // 榜单序：points > 0，保持 data 顺序（页面 rank = 该序 +1）；@user 现在是站内链接。
  const boardUsers = leaderboard.filter(b => Number(b.points) > 0).map(b => String(b.user));
  const topBoardUsers = boardUsers.slice(0, Math.min(5, boardUsers.length));
  const earlyUsers = topBoardUsers.filter(u => {
    const row = leaderboard.find(b => term(b.user) === term(u));
    return !!row && Number(row.early_points) > 0;
  });
  const earlyPoints = earlyUsers.map(u => Number(leaderboard.find(b => term(b.user) === term(u)).early_points));
  const earlyEntries = earlyUsers.map((u, i) => ({
    user: u,
    points: Number(leaderboard.find(b => term(b.user) === term(u)).points),
    early: earlyPoints[i],
  }));

  // 用户页的人：activity 里出现过的人 ∪ 贡献榜上的人 ∪ 正在领论文的人，按总分降序（与 lib/activity.peopleOf 同口径）。
  const acts = activity.users || {};
  const peopleMap = new Map();
  Object.keys(acts).forEach(u => peopleMap.set(term(u), u));
  leaderboard.forEach(b => { const key = term(b.user); if (key && !peopleMap.has(key)) peopleMap.set(key, String(b.user)); });
  Object.values(claims).forEach(c => { if (!c || c.status !== 'claimed' || !c.user) return; const key = term(c.user); if (key && !peopleMap.has(key)) peopleMap.set(key, String(c.user)); });
  const peopleList = [];
  for (const user of peopleMap.values()) {
    let total = 0;
    let daysScored = 0;
    const days = {};
    for (const [date, value] of Object.entries(acts[user] || {})) {
      const n = Number(value);
      if (!(n > 0)) continue;
      days[date] = n;
      total += n;
      daysScored += 1;
    }
    peopleList.push({ user, total, daysScored, days });
  }
  peopleList.sort((a, b) => b.total - a.total || String(a.user).localeCompare(String(b.user)));
  const me = peopleList[0] || { user: '', total: 0, daysScored: 0, days: {} };
  const boardEntry = leaderboard.find(b => term(b.user) === term(me.user) && Number(b.points) > 0);
  const boardIndex = boardEntry ? boardUsers.findIndex(u => term(u) === term(me.user)) : -1;
  const userClaimRows = Object.entries(claims).filter(([, c]) =>
    !!c && (c.status === 'claimed' || c.status === 'check')
      && term(c.user || (c.auditors && c.auditors[0])) === term(me.user)).length;

  // 热力图窗口：北京时间今天往前 dow + 52 周，最后一格是今天（与 lib/activity.heatCells 一致）。
  const DAY = 86400000;
  const cnToday = now => { const t = new Date(now + 8 * 3600000); return Date.UTC(t.getUTCFullYear(), t.getUTCMonth(), t.getUTCDate()); };
  const today = cnToday(Date.now());
  const todayDow = (new Date(today).getUTCDay() + 6) % 7;
  const heatStart = today - (todayDow + 52 * 7) * DAY;
  const heatCells = Math.round((today - heatStart) / DAY) + 1;
  const ymd = t => new Date(t).toISOString().slice(0, 10);
  let userHeatTotal = 0;
  let userHeatMax = 0;
  for (let t = heatStart; t <= today; t += DAY) {
    const v = Number(me.days[ymd(t)] || 0);
    userHeatTotal += v;
    if (v > userHeatMax) userHeatMax = v;
  }
  const fmtScore = v => String(Math.round(v * 100) / 100);
  const todayPoints = Number(me.days[ymd(today)] || 0);

  // 「得分构成」条数：lean_credits 里该用户（排除 AI4math 时期）有分的动作种类。
  const SCORE_KIND_IDS = ['problem', 'prove', 'formalise', 'problem_misprint', 'peer', 'refute', 'second', 'review', 'equiv', 'correct', 'refute_misprint', 'second_misprint'];
  const creditKinds = new Set();
  for (const credit of leanCredits) {
    if (term(credit.user) !== term(me.user)) continue;
    if (term(credit.source) === 'ai4math') continue;
    if (!SCORE_KIND_IDS.includes(term(credit.kind))) continue;
    if (Number(credit.points) > 0) creditKinds.add(term(credit.kind));
  }
  let userPartCount = creditKinds.size;
  if (!userPartCount && boardEntry && boardEntry.lean) {
    userPartCount = Object.keys(boardEntry.lean).filter(k => SCORE_KIND_IDS.includes(k) && Number(boardEntry.lean[k]) > 0).length;
  }

  // Lean 列表：第一份＝issue 最大；搜索用「唯一命中且有 frozen 命题」的编号（A1633 这类前缀会命中多份）。
  const titles = {};
  [...tasks, ...papers].forEach(p => { titles[p.id] = String(p.title || ''); });
  const leanEntries = leanForms.map(form => {
    const list = leanClaims.filter(c => c.form === form.id)
      .slice()
      .sort((a, b) => String(a.id).localeCompare(String(b.id), 'en', { numeric: true }));
    return {
      id: String(form.id),
      issue: Number(form.issue) || 0,
      paper: String(form.paper || ''),
      title: titles[form.paper] || '',
      allSkipped: isTrue(form.all_skipped),
      skipped: (form.skipped || []).length,
      plain: list.filter(c => c.plain).length,
      claims: list.map(c => ({ id: String(c.id), label: String(c.label || ''), status: String(c.status) })),
    };
  });
  const leanFirst = leanEntries.slice().sort((a, b) => b.issue - a.issue)[0] || { id: '', issue: 0 };
  const blobOf = e => [e.id, e.paper, e.title, ...e.claims.map(c => c.label)].join(' ').toLowerCase();
  const uniqueLean = leanEntries
    .filter(e => !e.allSkipped && e.claims.length && leanEntries.filter(x => blobOf(x).includes(e.id.toLowerCase())).length === 1)
    .sort((a, b) => a.id.localeCompare(b.id));
  const frozenEntry = uniqueLean.find(e => e.claims.some(c => c.status === 'frozen'));
  const leanSearch = frozenEntry
    ? { id: frozenEntry.id, claim: frozenEntry.claims.find(c => c.status === 'frozen').id }
    : { id: '', claim: '' };
  const leanFamily = leanEntries.filter(e => blobOf(e).includes('a1633')).length;
  // ?paper=<论文号> 把论文号填进 Lean 搜索框：命中份数按同一搜索口径算。
  const leanPaperHits = leanEntries.filter(e => blobOf(e).includes(String(leanFirst.paper || '').toLowerCase())).length;

  return {
    // 看板读数顺序：已审 / 写成 Lean / 找到问题 / 等人来领 / 参与者 / 先驱者。
    readouts: [fmt(auditedSet.size), fmt(overview.statements), fmt(stages.total), fmt(pool.open), fmt(activeUsers.size), fmt(pioneersCount)],
    auditedListed: (overview.audited || []).length,
    participants: activeUsers.size,
    pioneersCount,
    pool,
    stages,
    misprints: Number(overview.misprints) || 0,
    dirStats,
    directionIssues: dirStats.filter(d => d.issues).length,
    deskFindings,
    misprintFindings,
    earlyFindings,
    queueConfirmed,
    reviewing,
    lean: {
      // 「份参与者提交」不算审计台 AI（desk-ai）的第二版。
      forms: leanForms.filter(f => !isTrue(f.all_skipped) && term(f.user) !== 'desk-ai').length,
      frozen: leanClaims.filter(c => String(c.status) === 'frozen').length,
      proved: leanClaims.filter(c => String(c.status) === 'proved').length,
      done: leanDone,
    },
    leanTotal: leanForms.length,
    leanPages: Math.ceil(leanForms.length / 20),
    homeTotal: tasks.length,
    resultsTotal: papers.length + peerOnly.size,
    peerTitles: tasks.filter(t => peerOnly.has(t.id) && t.title?.trim() && !/[\r\n]/.test(t.title)),
    leadGroups: leadPapers.size,
    findings: findings.length,
    directions: directions.length,
    directionIds: directions.map(d => String(d.id)),
    directionNames: directions.map(d => String(d.name || '')),
    pioneers: badges.filter(b => b.badge === 'pioneer').length,
    communityTop: Math.min(5, boardTop),
    claimRows: Object.keys(claims).length,
    claimPages: Math.ceil(Object.keys(claims).length / 20),
    boardUsers,
    earlyUsers,
    earlyPoints,
    earlyEntries,
    people: peopleList.length,
    userName: me.user,
    userPoints: boardEntry ? Number(boardEntry.points) : me.total,
    userRank: boardIndex >= 0 ? boardIndex + 1 : null,
    userDaysScored: me.daysScored,
    userHeatTotalText: fmtScore(userHeatTotal),
    userHeatMaxText: fmtScore(userHeatMax),
    userPartCount,
    userClaimRows,
    heatCells,
    today: ymd(today),
    todayPoints,
    leanFirstId: leanFirst.id,
    leanFirstIssue: leanFirst.issue,
    leanFirstPaper: leanFirst.paper,
    archivePaper,
    leanFirstClaims: leanFirst.allSkipped ? 0 : leanFirst.claims.length,
    leanFirstSkipped: leanFirst.skipped || 0,
    leanFirstPlain: leanFirst.allSkipped ? 0 : leanFirst.plain || 0,
    leanFirstAllSkipped: !!leanFirst.allSkipped,
    leanSearch,
    leanFamily,
    leanPaperHits,
    proposals: (() => { try { return readData('proposals').length; } catch (e) { return 0; } })(),
    firstTaskId: tasks.length ? String(tasks[0].id) : '',
  };
}

/**
 * 用户页热力图窗口在跨北京时间零点时会变：cells 多一格、最后一格换日、窗口最高分也可能变。
 * expected 是启动时算的；断言前用当前时间 + 同一份 data 重算，避免跑在午夜前后假红。
 */
function heatNow() {
  const activity = readData('activity');
  const days = (activity.users || {})[expected.userName] || {};
  const fmt = v => String(Math.round(v * 100) / 100);
  const now = Date.now();
  const t = new Date(now + 8 * 3_600_000);
  const today = Date.UTC(t.getUTCFullYear(), t.getUTCMonth(), t.getUTCDate());
  const dow = (new Date(today).getUTCDay() + 6) % 7;
  const start = today - (dow + 52 * 7) * 86_400_000;
  const ymd = ms => new Date(ms).toISOString().slice(0, 10);
  let total = 0;
  let max = 0;
  for (let d = start; d <= today; d += 86_400_000) {
    const v = Number(days[ymd(d)] || 0);
    total += v;
    if (v > max) max = v;
  }
  return {
    cells: dow + 52 * 7 + 1,
    today: ymd(today),
    points: Number(days[ymd(today)] || 0),
    totalText: fmt(total),
    maxText: fmt(max),
  };
}

/* ── 清理 ───────────────────────────────────────────────── */

function killTree(child) {
  if (!child || child.exitCode !== null || child.signalCode) return;
  if (IS_WIN) {
    try {
      spawnSync('taskkill', ['/pid', String(child.pid), '/T', '/F'], {
        stdio: 'ignore',
        windowsHide: true,
        timeout: 10000,
      });
    } catch (e) { /* ignore */ }
  } else {
    try { child.kill('SIGKILL'); } catch (e) { /* ignore */ }
  }
}

function cleanup() {
  if (cleaned) return;
  cleaned = true;
  try { if (cdp) cdp.close(); } catch (e) { /* ignore */ }
  killTree(browser);
  killTree(previewServer);
  if (userDataDir) {
    for (let i = 0; i < 6; i++) {
      try {
        rmSync(userDataDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 150 });
        break;
      } catch (e) {
        if (i === 5) console.error('警告：临时目录未能删除，可稍后手动删除：' + userDataDir + '（' + e.message + '）');
        else sleepSync(250);
      }
    }
  }
}

process.on('exit', cleanup);
process.on('SIGINT', () => { cleanup(); process.exit(130); });
process.on('SIGTERM', () => { cleanup(); process.exit(143); });

/* ── 主流程 ─────────────────────────────────────────────── */

async function main() {
  const started = Date.now();
  let setupOk = true;
  let browserVersion = '';

  try {
    expected = buildExpected();
  } catch (e) {
    console.error('无法读取 data/*.json：' + (e && e.message ? e.message : String(e)));
    process.exitCode = 1;
    return;
  }

  console.log('前端冒烟测试 · 仓库 ' + ROOT);
  console.log('Node ' + process.version + ' · ' + process.platform + ' · 期望：结果页 ' + expected.resultsTotal
    + ' 篇 / 历史线索 ' + expected.leadGroups + ' 组');

  try {
    if (!existsSync(join(DIST_DIR, 'index.html'))) {
      throw new Error('web/dist/index.html 不存在：请先运行 pnpm --dir web build');
    }
    if (!existsSync(VITE_BIN)) {
      throw new Error('web/node_modules/vite 不存在：请先运行 pnpm --dir web install');
    }

    await launchPreview();
    let debugPort = await freePort();
    while (debugPort === previewPort) debugPort = await freePort();

    const browserPath = findBrowser();
    console.log('vite preview ' + appUrl + '（随机端口）');
    console.log('浏览器 ' + browserPath + ' · CDP 端口 ' + debugPort);

    userDataDir = mkdtempSync(join(tmpdir(), 'paper-audit-smoke-'));
    browser = launchBrowser(browserPath, debugPort, userDataDir);
    const version = await waitDebugger(debugPort);
    browserVersion = (version && version.Browser) || 'unknown';
    console.log('DevTools 就绪 · ' + browserVersion);

    const target = await waitPageTarget(debugPort);
    cdp = new Cdp(target.webSocketDebuggerUrl);
    await cdp.connect();
    await cdp.send('Page.enable');
    await cdp.send('Runtime.enable');
    await cdp.send('Network.enable');
    // 外网字体/GitHub 头像只影响观感，阻断后让断言与首屏更稳定。
    await cdp.send('Network.setBlockedURLs', { urls: BLOCK_EXTERNAL });

    await runSuite('路由', suiteRoutes);
    await runSuite('首页和数据看板', suiteHome);
    await runSuite('结果页', suiteResults);
    await runSuite('结果页深链', suiteDeepLink);
    await runSuite('findings', suiteFindings);
    await runSuite('lean', suiteLean);
    await runSuite('join', suiteJoin);
    await runSuite('community', suiteCommunity);
    await runSuite('用户页', suiteUser);
    await runSuite('断网回访', suiteRevisit);
    await runSuite('主题', suiteTheme);
    await runSuite('页头', suiteHeader);
    await runSuite('动效降级', suiteReducedMotion);
    await runSuite('旧地址', suiteLegacy);
    await runSuite('静态产物', suiteStatic);
    await runSuite('390px', suiteMobile);
  } catch (e) {
    setupOk = false;
    console.error('\n测试初始化失败：' + (e && e.message ? e.message : String(e)));
    if (pageErrors.length) console.error('页面错误：' + pageErrors.slice(-5).join(' | '));
    if (previewLog.trim()) console.error('vite preview 输出（末段）：\n' + previewLog.trim().slice(-3000));
    if (browserStderr.trim() && !String(e && e.message).includes('浏览器提前退出')) {
      console.error('浏览器 stderr（末段）：\n' + browserStderr.trim().slice(-3000));
    }
  } finally {
    cleanup();
  }

  const failed = assertions.filter(a => !a.pass);
  const elapsed = ((Date.now() - started) / 1000).toFixed(1);
  console.log('\n' + (assertions.length - failed.length) + '/' + assertions.length + ' 条断言通过 · 用时 ' + elapsed + 's');
  if (failed.length) {
    console.log('\n失败详情：');
    for (const item of failed) console.log('  - ' + item.name + '\n      实际值: ' + brief(item.actual, 1500));
  }
  if (!setupOk || failed.length) {
    process.exitCode = 1;
  } else {
    console.log('前端冒烟测试通过');
  }
  console.log('浏览器 ' + (browserVersion || '未启动') + ' · 已清理 Chrome / vite preview / 临时用户目录');
}

await main();
