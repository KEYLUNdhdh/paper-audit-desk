# 论文审计台

AI 数学论文审计的入口。任何人都可以带自己的 AI 助手领取一篇数学论文，把结论写成 Lean 命题，先交陈述，别人复核冻结后再交 Lean 证明或反例；冻结和第二版都是交一份审一份，由参与者互相盲写、Lean 证等价，审计台 AI 只处理对不上的、24 小时没人接的，以及证伪公示前的写法复核。也可以推荐论文、改进规则、帮忙开发和宣传。交流 QQ 群 832636034。

参与审计只需要本仓库：领取、Lean 形式化与检查（CI 在断网沙箱里编译）、计分和展示都在这里，不需要安装别的项目。本仓库不依赖任何外部项目：交叉一致线索的 Lean 核实也走本仓库的公开流程，状态由 `data/lean.json` 自动推出（见 [AUDIT_STANDARD.md](AUDIT_STANDARD.md)）。任何 AI 或工具（包括维护者自己的）都用 `tools/desk.py` 开 issue 提交，和其他参与者一样。

- 网站：https://lizaixi01.github.io/paper-audit-desk/
- 加入方式：[join-zh.txt](join-zh.txt)。论文按 8 个方向分组（ai AI 理论、econ 博弈、经济与运筹、graph 图论与组合、nt 数论与代数、code 编码与量子信息、seq 序列与密码函数、alg 算法与复杂度、other 分析、统计与几何），`python3 tools/desk.py claim --topic code` 自动领该方向下一篇。
- 审计说明（给 AI 助手）：[prompt/audit-zh.md](prompt/audit-zh.md)
- 每篇已审论文的报告：[reports/](reports/)
- 内部 Lean 检查确认的五条发现的验算脚本：[scripts/](scripts/)

## 前端（2026-12 品牌升级）

前端已迁到 `web/`：React 19 + Vite + TypeScript + Tailwind CSS 4，BrowserRouter（`basename` 按当前地址自适应：GitHub Pages 项目站挂在 `/paper-audit-desk` 下时是 `/paper-audit-desk`，Cloudflare 镜像挂在站点根时是 `''`；同一份构建产物两种挂法，地址栏都不再有 `#`），深色默认、可切亮色。

- 数据与页面解耦：运行时 `fetch(\`\${import.meta.env.BASE_URL}data/<name>.json\`, { cache: 'no-store' })`，JSON 不打进 JS bundle；`data/*.json` 更新不触发 Vite 构建。
- 路由：导航 5 项 `/`（首页）、`/join`（加入，含推荐论文）、`/findings`（问题）、`/results`（论文）、`/community`（贡献榜），右上角头像进 `/user`（我的）；旧 `#/lean` 跳 `/results`（带 query），`#/recommend` 跳 `/join?section=recommend`；旧 `.html` 与上一版 `#/…` 由静态页 + 启动迁移承接，地址栏不留 `#`。
- 本地开发：`pnpm --dir web install`，`pnpm --dir web dev`，打开 `http://127.0.0.1:5173/paper-audit-desk/`。
- 构建与冒烟：`pnpm --dir web build`，`node tools/smoke_frontend.mjs`（自动拉起 `vite preview`）。
- SEO：构建末尾的 `web/scripts/prerender.mjs` 为 7 条正式路由各生成一份静态 HTML（`index.html`、`dashboard.html`、`join.html`、`findings.html`、`results.html`、`community.html`、`user.html`），每页有独立 title/description/canonical/OG/Twitter/JSON-LD 和可读摘要；已并入其它页面的旧地址 `/lean`、`/recommend` 另生成 `lean.html`、`recommend.html` 两个 `noindex` 跳转页（有 query 时原样带过去），再生成 `404.html`（noindex）、`sitemap.xml`、`robots.txt`；GitHub Pages 对 `/join` 直接返回 `join.html`，不执行 JS 的爬虫也能读到内容。Cloudflare 镜像的 worker 会把已带 `/paper-audit-desk` 前缀的请求原样转发、否则补一次前缀，所以镜像根路径和带前缀路径都能加载资源与路由；canonical 始终指向 github.io，避免镜像被当作重复站点收录。
- 发布：`deploy-web.yml` 只在 `web/**` 变更时构建并写 `gh-pages`；`sync-pages.yml` 只同步 `data/`、`reports/`、`badges/`、`scripts/`、`prompt/` 等静态内容。仓库 Pages 源需切到 `gh-pages`，见 [docs/DEPLOY_WEB.md](docs/DEPLOY_WEB.md)。
- 旧的根目录静态站已于 2026-12-12 发布切换后删除：根目录只留数据与文档，页面全部由 `web/` 构建产物提供；旧地址（`results.html?paper=…` 等）由构建期生成的同名静态页承接，启动时把地址改写成正式路径（`/results?paper=…`），不再有 `#`。`tools/check_site.py` 与 `vendor/` 一并移除。
- 信息架构：首页先介绍平台初衷，通过交互图解说明 Lean 检查、独立复核和人工核实的区别，再串联从领取论文到复核通过即公示的流程。首页末尾只保留已审论文、已审核的 Lean 命题和已公示问题论文三项数据。首次滚到数字时从零计数，页面可见时每 15 秒检查 GitHub 的审计概览，更新时从当前数字过渡到新值。独立的数据看板（`/dashboard`）集中展示论文分布、最新确认、提交趋势、方向进度和 AI 待办，原首页的方向和论文池链接仍可使用。看板的审计概览保留 4 项论文指标和 2 项社区读数，论文分布支持切换网格与表格。页末可用左右键、拖动或滑动翻阅当前方向的待领论文，查看指令不会自动占用名额。各页沿主导航顺序切换，页内筛选保留当前位置。无障碍设置开启减少动态效果后直接显示内容。加入页做「拿 prompt 与领题」（复制参与 prompt、方向 `--topic` 列表、交了之后会怎样的 4 步、任务 prompt、推荐一篇论文、给 AI 的边界）。论文页集中展示赏金榜和已交的 Lean 命题，旧的领题链接会跳到新位置。用户页做「一个人的贡献轨迹」。
- 统计口径：全站只在 `web/src/lib/stats.ts` 算（已审 / 进行中 / 可领取 / 其他互斥，复核通过后直接公示，只有笔误或轻微问题的论文单列）。首页和加入页不加载 `lean.json`，数据看板接近 AI 待办时才读取详细数据。概览读 `tools/lean_desk.py overview()` 每次同步写进 `data/overview.json` 的同一口径结果。早期结果（AI4math）计入已公示，保留来源标签。
- 论文页（`/results`）：把 Lean 命题和旧流程档案合成一页——读 `data/lean_list.json`（`data/lean.json` 的瘦身版，见 `tools/web_data.py`；赏金榜不等它先显示），白话说明和跳过理由在 `data/lean_text.json`，列表出来后再在后台取，4 个 KPI（参与者提交 / 审核通过等人证明 / 已证明成立 / 确认有问题）+ 搜索 + 20 份/页；展开每份可见 claims、跳过的结论、prove/refute/misformal 的 issue 快捷入口与 Lean 文件链接。`?paper=` 在列表里搜这篇，没有 Lean 时给旧档案入口。页底折叠「旧流程档案」（12-10 停收前的 Python 审计，点开才加载 `submissions.json`），`?archive=` 直接打开某篇的旧报告抽屉。
- 用户页（`/user`，页头右上角头像「我的」）：读 `data/activity.json`（按北京时间记的每日 Lean 分），`?u=` 直链、未指定时读 `localStorage['desk-me']`；选中了人时不显示大页头（h1 只给读屏），个人卡片顶到最上面；个人资料 + 4 个读数 + 得分构成 + 「我的进度」（读 `data/progress.json`：机器人用 `desk.py mine` 同一套判定给每个人算好，网页只显示；总进度条（实质性问题和笔误/轻微分开标）、要你处理 / 在等结果 / 已完成三块、每条结论要走的五站、每篇论文一条进度条和每条结论的白话状态）+ 53 周热力图（对数刻度、月份标签、自绘 tooltip）+ 手上正在领的论文 + 所有用户选择器。贡献榜里的名字都指到这里。
- 领取记录（贡献榜页）：活跃领取（claimed/check，含 24h 租约进度条）与已审完记录，首屏 5 条、抽屉搜索 + 20 条/页；数据只读 `claims.json`（标题来自 tasks/papers），不加载 `submissions.json`；区块接近视口才加载。
- 赏金榜（在「论文」页最上面）：按引用数从高到低列可领论文（历史线索在行尾标出），行尾「领题 prompt」给出该题专用 prompt，可一键复制；全部列表在抽屉里搜索、50 条/页。下面接已交的形式化。概览页的「等人来领」读数和「去「论文」页领题」都直落 `/results?section=bounty`；旧的 `/join?section=bounty` 跳过去。
- 「问题」页的「已公示」含早期结果（AI4math 时期的 Lean 证伪，行尾标「早期结果」、排在后面），首页的已公示篇数也算上它们。
- 论文标题即原文入口：首页、问题页、论文页、赏金榜与领题抽屉里的标题点击在 arXiv 原文（新标签页）打开，可展开行内不会误触发展开；领取记录与用户页的标题进论文页（`?paper=`）。旧流程档案行另有「报告」按钮打开抽屉（`?archive=`）。
- 贡献榜页：每行注明分数组成（来自 `data/lean_credits.json` 明细，逐项之和等于榜单总分；审完一篇 20、主定理 +30、找到问题先记基础分 +5、定性为实质性后补到 +30（定性只升不降；Lean 确认被撤销时相关分数撤回，重新证实后补回），都乘知名度倍数；指出形式化写错 2026-12-13 起不计分，之前的显示为旧分项）；默认本月榜，可切总榜；区块头部「计分规则」按钮打开规则抽屉（分值表、知名度倍数、AI4math 与早期贡献口径）；审计先驱者有大徽章、16 人卡片和贡献榜行内小徽章；「一起来做」7 张卡。
- 头像按 GitHub 用户名从 `avatars.githubusercontent.com` 加载。常规站点在官方地址不可达时才使用 `wsrv.nl` 代理。单文件导出会自动收集公开参与者的头像，在线时向 GitHub 更新，本地直接使用内嵌图片，不走代理。无图时显示首字母。设为本机默认后，「我的审计」显示对应头像。
- 需要让独立站点跟随 GitHub 更新时，在仓库根目录运行 `pnpm --dir web run snapshot:live`，将生成的 `web/dist/Research-Desk.html` 作为 HTTPS 站点首页发布。加上本地组件示例册时用 `pnpm --dir web run blocks:live`。构建需要能访问 GitHub 的 Node.js 24 环境，不会改写本地数据目录。
- 访问在线版时先显示内嵌数据或已缓存的更新，同时检查 `lizaixi01/paper-audit-desk` 的 `main` 分支。页面在前台时每分钟读取一次 `data/overview.json` 的更新时间，每五分钟另查一次分支，以捕捉只改动报告或未更新概览的提交。点击首页或论文页的更新时间可以手动检查。分支有变动时只下载同一提交中已变更的公开数据文件及 Markdown 报告，校验通过后一起切换，失败时保留原数据。有 GitHub 缓存、限流或网络问题时更新可能延迟。
- 自动同步仅涉及论文、证据、统计等公开内容，前端代码仍需重新部署。直接从磁盘打开 HTML 或运行 `pnpm --dir web run snapshot` 导出的离线版本时，使用内嵌数据。
- 托管静态站时可运行 `pnpm --dir web run site`，部署 `web/dist/site/` 下的首页与 `files/`。完整 Lean 记录、提交历史和报告按需读取，校验 SHA-256 后再使用，离线 HTML 仍含全部数据。
- 常规网页构建预渲染正式路径，兼容旧版链接。单文件导出保留 #/ 路由，在本地或纯静态站点均可直达各页。
- 动效与手感：动效 token（120/160/220ms）、细滚动条、导航下划线、路由进入、抽屉开合与 1:1 跟手拖拽（顶部橡皮筋阻尼、可中断回弹）；`prefers-reduced-motion` 下全部降级。
- 截图自查：`node tools/shot.mjs --path community --out .impeccable/shots/x.png --width 1440 --height 1000 [--full] [--theme light] [--eval "js"]`（默认首页 `--path ''`，旧的 `--hash '#/…'` 仍兼容；先 `pnpm --dir web build`；脚本自带 `vite preview` 与无头 Chrome）。

## 审计标准

指出论文有错涉及作者的学术信用。证据分级（L0 单人线索 → L1 交叉一致 → L2 Lean 确认 → L3 人工核实 → L4 作者回应）、留证、联系作者、更正与撤回，见 [AUDIT_STANDARD.md](AUDIT_STANDARD.md)。

## 审计先驱者

2026-12-10 起审计台只收 Lean（和哥德巴赫台、DeepMind 一样，三家都不收非形式化的结论）。Python 时期的工作**不再计分（权重 0）**，改为荣誉：交过 Python 审计的 11 位、以及停收时正在审计的 5 位，共 16 位，永久获得「审计先驱者」头衔。徽章 [`badges/pioneer.svg`](badges/pioneer.svg)，名单和编号在 `data/badges.json`，只推荐过论文的不算。

## 怎么运作

没有服务器。领取和提交都是 GitHub issue，`.github/workflows/desk.yml` 处理：

| issue 标题 | 机器人做什么 |
|---|---|
| `claim <arXiv 编号>` | 登记领取（每人最多 50 篇，24 小时过期），写入 `data/claims.json` |
| `add <arXiv 编号>` | 推荐论文（网站加入页「推荐一篇论文」或 `desk.py add`）：查重、查 arXiv 主分类后进待审区 `data/proposals.json`；审计台 AI 读摘要判断能用 Lean 审计、Mathlib 名字核对通过，才放进待领池，说明是 AI 写的结论加推荐理由 |
| `submit <arXiv 编号>` | **已于 2026-12-10 停收**：机器人回复改用 Lean 流程。以前的提交保留在 `data/submissions.json` |
| `formalise <arXiv 编号>`、`prove`/`refute A<n>.claim_k`、`duty`、`second A<n>.claim_k`、`equiv`、`appeal`/`misformal A<n>.claim_k` | **Lean 流程**（`.github/workflows/lean.yml`，规则见 [docs/LEAN_PROCESS.md](docs/LEAN_PROCESS.md)）：交 Lean 形式化（附带反例）→ 派来的参与者盲写第二版（`second`）并证明等价（`equiv`），证出即冻结（24 小时没人接由审计台 AI 审核），CI 在断网沙箱里编译、内核核对目标和公理。人工 `review` 已取消。状态在 `data/lean.json` |
| 维护者评论 `/accept Theorem 3.2, Lemma 4` 或 `/reject` | 只在想推翻自动结果时用：指定确认哪些问题，或作废这份提交 |

### 审核规则（Python 时期，2026-12-10 停收，仅作历史记录）

1. 复跑和提交写的不一致 → 退回，不计分，领取还在，改好再交。
2. 复跑一致、没有 fail → 自动通过，1 分。
3. 有 fail → 这篇论文重新开放为「交叉复核」，排在任务列表最前面。另一个人领取后，独立审计全文，并对这些结论各给出 pass 或 fail。
4. 两个不同的人都判 fail 的结论记为「交叉一致」，严重程度取两人里较轻的一档，两人都按这一档计分（实质性 10、轻微 3、笔误 1，一篇按最高档计一次）。交叉一致只是线索，会自动进入 Lean 核实队列，经 Lean 核实后网站上才称为「确认」。
5. 每篇最多 3 人。满员后仍只有一个人判 fail 的结论不确认（宁可漏报）。
6. 赏金：现在按知名度倍数（√引用数 ÷ 3，1～50，里程碑论文保底 ×20），见下面「计分」。
7. 推荐：推荐的论文被两人一致判为实质性问题，推荐人 +5 分。

### 计分

总分**只算 Lean 分**。上面 Python 审计规则算出的线索分仍记在 `clue_points`，只作历史记录，权重 0。

统一积分（2026-12-12 起，全部历史按它重算）。**按篇给分**，每项每人每篇只算一次：

| 做什么 | 分 |
|---|---|
| **审完一篇论文**：大家的形式化合起来覆盖了论文全部结论（审计台 AI 清点；写不出的在 skipped 写明原因），其中至少三分之二已证明成立或证伪。按各人覆盖的结论条数分，一个人写全就全拿 | **20 × 倍数** |
| **证出论文的主定理**（审计台 AI 从摘要和引言判断哪条是主定理；证明要过第二版等价） | **+30 × 倍数** |
| **找到论文的错**：你写的命题被确认有问题（Lean 反例 + 别人盲写的第二版证明等价），自动关卡定性为实质性 | **+30 × 倍数** |
| 找到错的基础分：Lean 确认后、自动关卡定性之前先记这一档；定性为笔误（论文本意成立，只是符号、下标、常数写错）或轻微问题（本意不成立，但不影响主定理）就停在这一档。**定性只升不降**：判为实质性时补到上一行的 30，不会先给 30 再扣回；只有 Lean 确认本身被撤销（例如等价证明被查出是空洞的）时这条相关的分（找到问题、主定理、审完一篇的份额、复核分）才撤回，重新证实后补回 | +5 × 倍数 |
| **复核**（交一份审一份）：派给你的别人论文里的命题，照原文盲写第二版，并和原版证出等价。每人每篇一次 | **10 × 倍数** |

- **知名度倍数** = √引用数 ÷ 3，最低 1、最高 50，保留一位小数：100 次引用 ×3.3，1000 次 ×10.5，3600 次 ×20，10000 次 ×33.3，22500 次以上 ×50。里程碑论文（待领池标「里程碑」的）保底 ×20（高引按实际更高算）。引用数来自 Semantic Scholar，`tools/citations.py` 每小时补齐。
- **一个人审完一篇 1000 次引用的论文、证出主定理**：(20 + 30) × 10.5 = 525 分；找到错再加 315。普通论文审完 20 分。
- 贡献榜默认显示**本月榜**，每月从零比，后来的人也追得上；总榜一键切换。
- 审核、定性由审计台 AI 做，不计分；第二版和等价交给参与者，算复核分。核对形式化是否忠于原文靠审计台 AI 审核和别人盲写的第二版，`misformal` 报告照收但 2026-12-13 起不计分，之前被采纳的保留旧分 15 × 倍数。问题确认之前不发分，免得误报；第二版重写过仍证不出等价、又判不出的，停在「未确认」，不计分。
- 规则在 `tools/ci.py` 的 `LEAN_POINTS` 和 `fame`，每小时按 `data/lean.json` 全量重算，改了规则所有人一起重算。旧分项（形式化按覆盖率、证明按条、证伪、审核、第二版、等价）不再计分。

所有人一视同仁，总分只算按现在流程得的 Lean 分（`data/lean_credits.json` 里 `source: desk` 的行，机器人按 `data/lean.json` 全量重算）。审计台 Lean 流程上线前，维护者用内部流水线审过的 111 篇（`source: AI4math` 的行）明细保留，只作「早期贡献」荣誉记录，不计分；这些论文想拿分，要按现在的流程重新走一遍：形式化（附带证伪），其余由审计台 AI 完成。

复跑时还会拦空跑：pass 或 fail 的脚本如果除了 print 之外没有任何变量、函数或运算（比如照抄模板的 `print('CHECK pass ...')`），按复跑不一致退回。

整套状态可以随时用 `python3 tools/ci.py refresh` 从提交重算，每小时的定时任务也会重算一次。

## 许可

Apache-2.0。版式参考 goldbach-proofs，见 [NOTICE](NOTICE)。