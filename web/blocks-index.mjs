// A tour of the actual application. Only presentation controls may be used as
// initial "click" actions. No submissions, outgoing links or account actions.
export const references = {
  google: ['Google Antigravity', 'https://antigravity.google/'],
  codex: ['OpenAI Codex', 'https://openai.com/codex/'],
  openai: ['OpenAI', 'https://openai.com/'],
  claude: ['Claude 产品概览', 'https://claude.com/product/overview'],
  tw: ['Tailwind CSS', 'https://tailwindcss.com/'],
  grid: ['Tailwind CSS', 'https://tailwindcss.com/docs/responsive-design'],
  ui: ['shadcn/ui', 'https://ui.shadcn.com/'],
  blocks: ['shadcn/ui', 'https://ui.shadcn.com/blocks'],
  table: ['shadcn/ui', 'https://ui.shadcn.com/docs/components/data-table'],
  empty: ['shadcn/ui', 'https://ui.shadcn.com/docs/components/empty'],
  item: ['shadcn/ui', 'https://ui.shadcn.com/docs/components/item'],
  tabs: ['shadcn/ui', 'https://ui.shadcn.com/docs/components/tabs'],
  side: ['shadcn/ui', 'https://ui.shadcn.com/docs/components/sidebar'],
}

export const entries = []
function page(group, route, base, styles) {
  return (name, target, ref, pattern, note, extras = {}) => {
    const { files = '', ...config } = extras
    const paths = [...new Set([files, base, styles, 'interaction.css', 'pages.css', 'chapters.css', 'PageHero', 'Chapter', 'motion.css', 'lib/useVisit.ts', 'lib/useSelectionRail.ts', 'lib/useRowMotion.ts'].join(' ').split(' ').filter(Boolean))]
    entries.push({ group, route, name, target, ref, pattern, note, files: paths, ...config })
  }
}

const global = page('全站导航', '', 'app/AppShell.tsx', 'research.css band.css menu.css QuickMenu')
global('顶部导航', 'header.desk-band', 'claude', '桌面与手机导航',
  '桌面点文字直达页面，悬停或点箭头看更多选项。手机点右上角菜单展开全屏导航。', { wide: true })
global('快捷菜单', '.quick-menu[open], .nav-drop:not([inert])', 'claude', '栏目导航',
  '展开论文库，分别查阅论文和 Lean 命题。切换到手机宽度时，底部始终可以查论文或加入审计。', { files: 'GroupBadge', context: true, click: ['#menu-papers'] })
global('本页目录', '#contents-list', 'side', '上下文目录',
  '目录标记当前段落。用方向键选择，回车跳转，按 Esc 关闭并返回目录按钮。', { files: 'Contents', click: '.journal-contents .folio', context: true })
global('全局快搜', '.pool-reader[data-quick]', 'ui', '命令面板',
  '输入论文编号、标题或页面名。用方向键选择，回车确认，完整页面中也可按 Ctrl / ⌘ + K 唤起。', { files: 'PoolReader Library lib/commands.ts', click: '.library-trigger' })
global('我的收藏', '.pool-reader', 'empty', '可恢复的空状态',
  '在论文菜单打开「我的收藏」。离线预览中的收藏不与线上站点同步。', { files: 'PoolReader Library lib/useBookmarks.ts', click: ['#menu-papers', '.saved-trigger'] })
global('主题面板', '.theme-panel[open]', 'tw', '配色切换',
  '颜色通过统一的变量作用到正文、分隔线和图表。选择主题可以直接看到对比变化。', { files: 'ThemePanel themes.css', click: '.panel-trigger' })
global('资源页脚', '.journal-footer', 'tw', '分栏索引',
  '保留站点标识，把任务入口、证据和项目资源分栏放置。缩小窗口观察分组换列。', { files: 'Footer HomeSignature sections.css signature.css', wide: true })

const home = page('首页', '', 'pages/Home.tsx', 'research.css overview.css home-motion.css home-summary.css')
home('首页首屏', '.audit-cover', 'tw', '标题与主要入口',
  '先介绍论文审计台的用途，再提供带 AI 加入和复查公开证据的入口。下滑了解审计流程。', { files: 'AuditIntroduction playground.css band.css', wide: true, context: true })
home('我们的初衷', '.audit-purpose', 'openai', '问题与记录',
  '从项目历史中解释为什么需要重新核对原文，附上可追溯的审计标准。', { files: 'AuditIntroduction introduction.css', warm: '#purpose' })
home('怎样减少误报', '.audit-method', 'google', '图解与折叠说明',
  '点击箭头、左右滑动图解或展开文字，逐层阅读内核检查、独立转写和人工核实的区别。', { files: 'AuditIntroduction AuditIllustration lib/usePaperDrag.ts introduction.css', warm: '#method' })
home('审计流程', '.audit-journey', 'codex', '流程和参与方式',
  '查看从领题到公示的各个步骤。每一步都链接到相关记录或参与入口。', { files: 'AuditIntroduction introduction.css', warm: '#journey' })
home('审计进展', '.home-summary', 'blocks', '关键数据',
  '查看已审论文、已审核的 Lean 命题与已公示问题论文。点击数字查看对应记录。', { files: 'ProgressCount UpdateTime lib/useProgressOverview.ts', warm: '#progress' })

const dashboard = page('数据看板', 'dashboard', 'pages/Overview.tsx', 'research.css overview.css home-motion.css home-summary.css')
dashboard('关键读数', '.overview-data .kpi-strip', 'blocks', '指标摘要',
  '已审论文、Lean 命题、问题论文和可领取论文分为四项，手机上分两列展示。点按数字进入对应列表。', { files: 'Readout' })
dashboard('审计概览', '.overview-data', 'blocks', '筛选与数据分区',
  '研究方向筛选影响论文池与查找入口，旁边的「全站问题」保持全站口径。在线版可以点按更新时间检查 GitHub。', { files: 'AuditMatrix IssueTracker UpdateTime lib/live.ts lib/releases.ts matrix.css' })
dashboard('审计池大格图', '#pool .audit-chart', 'claude', '响应式分组切换',
  '在桌面上用标签切换分组，窄屏下改用菜单。点按格子，或用方向键定位后回车，查看这一格的论文。末格按篇数填色。', { files: 'AuditMatrix lib/matrix.ts matrix.css', width: 810 })
dashboard('论文检索', '.pool-reader', 'table', '工具栏与结果列表',
  '同一份审计池支持按状态、方向和关键词缩小范围。行尾可以收藏，完整页面按 / 打开。', { files: 'PoolReader Library lib/matrix.ts', click: '.find-file' })
dashboard('逐格翻阅', '.pool-reader', 'ui', '图表下钻',
  '打开首格，核对这一组包含的论文和每格实际篇数。用下一格继续浏览该组。', { files: 'PoolReader AuditMatrix matrix.css', click: '#pool .plot-frame' })
dashboard('分组表格', '#pool .audit-chart', 'table', '图表的表格视图',
  '在原位切换网格与表格，保留当前分组。表格同时显示每组篇数和占比。', { files: 'AuditMatrix matrix.css', click: '[aria-controls=pool-table]', width: 810 })
dashboard('问题阶段', '.stage-link', 'ui', '分段比例与列表',
  '阶段色带与下方文字互相对应，悬停一行可突出对应区段。点击进入相应的证据列表。', { files: 'IssueTracker', width: 436 })
dashboard('证据与提交面板', '.dashboard-row', 'grid', '可变宽度双栏',
  '将两篇最近公示的论文和提交趋势并排。窄屏改为依次阅读，两块内容共用标题和边框规范。', { files: 'Panel SubmissionPulse sections.css', warm: '#trend', wait: '#submissions' })
dashboard('最新 Lean 确认', '#confirmed', 'item', '标题、摘要与操作',
  '从公示列表取前两篇，保留论文编号、标题和证据入口。标题过长时自然换行。', { files: 'Panel sections.css', width: 636 })
dashboard('提交趋势', '#submissions', 'ui', '活动图表',
  '一根柱代表一个北京时间小时，最后一根只统计到快照时间。移动指针或用方向键查看每小时的提交。', { files: 'SubmissionPulse lib/submissionHours.ts Panel sections.css', warm: '#trend', width: 586 })
dashboard('方向进度', '#directions', 'ui', '进度与排序',
  '每行都用该方向总篇数作分母。切换指标后，分子、进度条、占比与排序同步变化。', { files: 'sections.css' })
dashboard('AI 待办', '#desk-ai', 'ui', '处理队列',
  '各阶段的条长以待办最多的阶段为基准。展开有待办的阶段，可追到具体论文或任务。', { files: 'AiTodoPanel sections.css', warm: '#desk-ai', wait: '.queue-list' })
dashboard('待办明细', '.queue-list', 'item', '折叠明细',
  '先显示处理阶段和数量，展开后才列出条目。阶段没有任务时不会出现可展开的空明细。', { files: 'AiTodoPanel sections.css', warm: '#desk-ai', click: '.queue-list button:enabled' })

dashboard('下一篇论文', '#next-paper', 'google', '翻页与领题',
  '沿用审计池筛选的方向，左右滑动或点箭头浏览可领取的论文。查看指令不会自动领题。', { files: 'PaperDeck ClaimDrawer PaperLink lib/usePaperDrag.ts', warm: '#next-paper' })

const join = page('加入审计', 'join', 'pages/Join.tsx', 'sections.css join-chapters.css')
join('领题与指令预览', '.join-page .page-intro', 'tw', '选项与代码联动',
  '展开领题方向查看各方向可领篇数，选择后预览和复制的参与指令同步更新。手机上从底部选择，也可以下滑关闭。', { files: 'CopyButton DirectionPicker Drawer' })
join('方向卡片', '.join-topics', 'item', '单行循环画廊',
  '所有方向从左向右连续展示，移动鼠标时短暂停留，按住时暂停。点任意卡片复制指令，页首同步切换方向。', { files: 'DirectionDeck TopicFigure CopyButton direction-deck.css', warm: '#topics' })
join('提交后流程', '#flow', 'grid', '步骤序列',
  '按顺序列出四个步骤，点开任一步查看具体职责，步骤下方保留计分规则和文档入口。')
join('专项任务指令', 'section[aria-labelledby="tasks-title"]', 'tw', '可折叠代码段',
  '将补充历史线索和查漏的任务指令收纳起来。展开查看原文，也可以直接复制。')
join('推荐与草稿预览', '#recommend', 'blocks', '表单与最近记录',
  '粘贴 arXiv 链接并补充理由，核对自动生成的 GitHub 标题和正文。预览只读取表单内容。', { files: 'RecommendSection lib/recommend.ts' })
join('推荐查重', '.recommend-entry', 'ui', '字段与即时反馈',
  '输入 arXiv 编号 2507.06655，检查待领池、论文档案和推荐记录。这里只做本地核对，不会自动提交。', { files: 'RecommendSection lib/recommend.ts', width: 635 })
join('草稿与最近推荐', '.recommend-recent', 'item', '近期活动清单',
  '上方是草稿的初始状态，下方读取最近的推荐记录。没有推荐时保留空状态。切到整页可输入资料。', { files: 'RecommendSection lib/recommend.ts', width: 520 })
join('推荐处理流程', '.recommend-entry details[open]', 'tw', '折叠流程与指令',
  '查看查重、AI 判断与进入待领池的处理步骤，以及供 AI 使用的推荐指令。', { files: 'RecommendSection lib/recommend.ts', click: '#recommend details summary', width: 670 })
join('AI 参与边界', '#ai-rules', 'tw', '规则与补充说明',
  '低频说明放在操作区域之后，控制正文行长，分条列出参与限制。')

const issue = page('问题与证据', 'findings', 'pages/Findings.tsx', 'figures.css record-chapters.css')
issue('证据概览', '.findings-page .page-intro', 'tw', '控件与可视化联动',
  '按方向查看问题分布，并保留审计标准和异议入口。公示与人工核实的范围在同一屏说明。', { files: 'ReviewRing PageHero' })
issue('复核分布', '.review-figure', 'ui', '环图与可选图例',
  '已公示含早期结果，复核中单独统计。用图例读出各阶段的实际篇数，再定位到对应列表。', { files: 'ReviewRing', width: 620 })
issue('已公示的论文', '.published-list', 'item', '可展开条目',
  '默认只露出编号、题名和状态。展开任意一篇查看反例、核验线索和对应命题。', { files: 'EvidenceStrip' })
issue('单篇证据', '.evidence-item[open]', 'blocks', '详情深链',
  '使用论文号打开 2507.06655 的证据。保留正式证据和命题链接，便于从问题页追溯原始记录。', { files: 'EvidenceStrip', route: 'findings?paper=2507.06655' })
issue('复核中', '#reviewing', 'item', '等待状态',
  '默认预览前四篇待复核的论文，展开后查看全部记录。', { files: 'PreviewList' })
issue('只有笔误', '#misprints', 'item', '折叠列表',
  '只含笔误的论文单独列出，保留原文和复核记录，不计入问题总数。', { click: '#misprint-title' })
issue('历史线索', '#history', 'table', '折叠档案',
  '在摘要里提供篇数、线索数和处理状态。展开后再逐篇核对记录。', { click: '#history>summary' })

const results = page('论文与命题', 'results', 'LeanPropositions', 'sections.css record-chapters.css')
results('赏金榜', '#bounty', 'table', '精选列表',
  '汇总适合优先审计的论文。窄屏时单独展示每篇论文的标题、优先级和操作，详细指令放在抽屉里。', { files: 'BountyBoard' })
results('赏金榜检索', 'dialog[open]', 'ui', '长列表抽屉',
  '将完整榜单与页面中的精选项分开，检索时保留当前论文页位置。', { files: 'BountyBoard Drawer', click: '#bounty .section-head button' })
results('单篇领题', '.claim-sheet', 'ui', '详情与复制',
  '先看题目和得分，再阅读完整指令。底部的复制按钮随时可用，预览本身不会领题。', { files: 'ClaimDrawer Drawer', click: '#bounty button[aria-label^="领题 prompt"]' })
results('命题工作区', '#lean', 'side', '索引与明细',
  '桌面用统计卡切换视图，窄屏点当前分类打开选项，选择时保留检索词和排序。', { files: 'lib/lean.ts research.css Drawer' })
results('已证明的命题', '.lean-ledger', 'table', '带筛选的表格',
  '选取已证明的命题。汇总栏区分提交份数与命题条数，展开后仅列出符合当前条件的命题。', { route: 'results?filter=proved', files: 'lib/lean.ts' })
results('紧凑视图', '#lean', 'table', '列表密度切换',
  '通过工具栏调整行距，保留编号、论文、提交者和命题数。可在标准和紧凑之间切换。', { click: '[aria-label="紧凑视图"]', files: 'research.css' })
results('提交详情', '.lean-ledger details[open]', 'item', '行内详情',
  '在当前行下方阅读具体命题或跳过说明，避免切换页面后丢失检索位置。', { click: '.lean-ledger details summary', files: 'lib/lean.ts MathText' })
results('搜索无结果', '.lean-ledger', 'empty', '无匹配与恢复',
  '用一个不会匹配的检索词触发空状态。清除筛选后会恢复列表，试试继续输入论文编号。', { route: 'results?q=zzxxqqbafd', wait: '.no-match', files: 'Panel SearchInput' })
results('翻页器', '.lean-main [aria-label=分页]', 'table', '分页浏览',
  '每页最多列出 20 份提交。整页模式下翻页会保留查询和排序，焦点移回本页摘要。', { files: 'Pagination' })
results('旧流程档案', '#archive', 'table', '按需加载',
  '旧流程独立于当前 Lean 记录，展开档案后才加载内容。', { files: 'ArchiveList pages/Results.tsx', click: '#archive>summary' })

results('历史审计报告', 'dialog[open]', 'blocks', '档案详情抽屉',
  '从旧流程列表打开第一篇报告。保留来源和历史记录的上下文，以便与当前命题分开阅读。', { files: 'PaperDrawer ArchiveList Drawer', click: ['#archive>summary', '#archive button[aria-label^="查看 "][aria-label*="审计报告"]'] })

const community = page('社区', 'community', 'pages/Community.tsx', 'research.css people-chapters.css')
community('贡献排名', '#rank', 'tabs', '周期切换',
  '按公开 GitHub 用户名加载头像。点头像或用户名看个人记录，点分数展开计分项。搜索时保留原始名次。', { files: 'RankRow ScoreBreakdown Avatar lib/githubAvatar.ts' })
community('计分规则', 'dialog[open]', 'table', '规则明细',
  '将动作、分值与单位对齐放在抽屉中，方便在榜单上随时核对。', { files: 'Drawer', click: '#rank .section-head button:first-of-type' })
community('全部贡献者', 'dialog[open]', 'ui', '独立搜索',
  '完整榜单的搜索词与页面上的搜索词分别保存。关闭抽屉后，外层排名保留原来的条件。', { click: '#rank .section-head button:nth-of-type(2)', files: 'Drawer SearchInput' })
community('模型榜', '#models', 'tabs', '多维统计',
  '模型与贡献者共用一套排名样式。点整行展开成果、人数和各推理强度下的得分。', { files: 'AgentBoard RankRow ProviderLogo PreviewList' })
community('模型与 Harness', '#models', 'table', '交叉矩阵',
  '手机和单组数据使用组合列表。有多组数据时，桌面用交叉表比较模型和 Harness。', { files: 'AgentBoard RankRow PreviewList', click: '#models [role=group] button:last-child' })
community('审计先驱者', '#pioneers', 'tw', '社区展示',
  '先展示四位先驱者，可展开完整名单，点击用户名打开 GitHub 主页。', { files: 'PioneerBadge PreviewList' })
community('领取记录', '#claims', 'ui', '近期动态',
  '滚入视口后再取最近的领取记录。区分状态，时间进度表示 24 小时租约已经使用的比例。', { files: 'RecentClaims', warm: '#claims', wait: '[data-claim-list]' })
community('全部领取记录', 'dialog[open]', 'table', '按需检索与翻页',
  '固定搜索与分页操作，滚动浏览领取记录。换页回到第一条，关闭后保留社区页的位置。', { files: 'RecentClaims Drawer Pagination', warm: '#claims', click: '#claims .section-head button' })
community('协作入口', '#help', 'grid', '分栏行动入口',
  '将审计之外的协作方式分开说明，每一项都带有对应的参与入口。')

const profile = page('个人与状态', 'user?u=wanghaoyu-hue', 'pages/User.tsx', 'research.css people-chapters.css lib/useDefaultUser.ts lib/githubAvatar.ts')
profile('用户索引', '#people', 'table', '搜索与个人页',
  '按用户名查找参与者，进入个人资料查看得分与任务。', { route: 'user', files: 'SearchInput' })
profile('个人摘要', '.profile-summary', 'blocks', '用户与指标',
  '以公开贡献者 @wanghaoyu-hue 为例，把身份、积分和分项贡献整合在一起。', { files: 'Avatar ScoreBreakdown' })
profile('年度活动', '#heat', 'ui', '时间热力图',
  '按北京时间汇总每天的积分。查看不同日期的记录，观察年度分布。', { files: 'Heatmap' })
profile('在审论文', '#doing', 'item', '状态与任务',
  '按当前用户名筛选领取任务。没有进行中的任务时保留明确的空状态。')
profile('页面不存在', '.empty-page', 'empty', '导航恢复',
  '模拟无效地址，用可直接操作的入口引导读者返回站内。', { route: 'missing', files: 'pages/NotFound.tsx' })
