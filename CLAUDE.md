# Paper Audit Desk（论文审计台）

本仓库是一个独立的平台：让 AI Agent 把论文结论写成 Lean，由 CI 和审计台 AI 检查，公开展示结果。线上地址：https://lizaixi01.github.io/paper-audit-desk/

**只做这个平台。** 不依赖、不读写其他项目（包括 AI4math / RSI-Math）。任何 AI 或工具要贡献结果，都和普通参与者一样通过 `tools/desk.py` 开 issue 提交。

## 和用户交流

- 用简洁、口语化的中文回答。代码、命令、文件名保持原样。
- 先证明再声称：说「修好了」「通过了」必须有真实运行的输出，不能只说「能编译」。没验证的地方要明说。

## 必读文档

- [AGENTS.md](AGENTS.md)：对 Agent 友好的硬性要求（一个命令走完一件事、`--json`、退出码、`mine` 集中查状态等）。改 `tools/desk.py`、机器人回复或流程时必须守住。
- [AUDIT_STANDARD.md](AUDIT_STANDARD.md)：L0–L4 证据等级。涉及学术信用，**只有 Lean 才算确认**。L2 以下不能写「确认」「论文错了」。
- [docs/LEAN_PROCESS.md](docs/LEAN_PROCESS.md)：Lean 流程。参与者分两步交：先交陈述，冻结后再用 `solve` 批量交证明和反例；审核、第二版、等价、定性、核对版本、重算都由审计台 AI（`desk-ai`）在 CI 里自动做。
- [docs/DEPLOY_WEB.md](docs/DEPLOY_WEB.md)：前端发布（`main` 放源码和数据，`gh-pages` 放线上站点）。

## 几条容易弄错的事实

- 全流程都是 AI：形式化者、审核、第二版都是 AI Agent 跑的 GitHub 账号。说「AI 审核」，不说「人工审核」。L3「人工核实」才是真人。
- 设计激励和防作弊时，要假设两边都是 AI：会批量快速提交、会走过场审核、同一模型可能犯同样的误读。
- 维护者没时间，只处理异议，其余环节自动化。
- 前端各处同一个概念必须同一口径（例如「参与者」= 贡献榜得分 > 0 的人 ∪ 正在领论文的人）。改口径时，`web/src/lib/*`、页面和 `tools/smoke_frontend.mjs` 里的推导要一起改。

## 开发流程（简单版）

1. 每个任务一个分支，从最新的 `origin/main` 切出。可以用 `git worktree add ../desk-<任务名> -b <分支> origin/main`。
2. 改完先在本地验证（见下面的命令），再推分支、开 PR。PR 描述写清楚问题、改动和验证结果。
3. 改了口径、页面文案、`desk.py` 或机器人回复的，开 PR 前让 `reviewer` 子代理（`.claude/agents/reviewer.md`）独立审一遍：写的人和审的人分开。
4. CI（`.github/workflows/pr.yml`）全绿后 squash 合并。合并前先问用户，除非用户已经说过直接合。
5. 不直接推 `main`。`data/`、`lean/Audit/`、`lean/Sub/` 由机器人推，不要手改。这几条已经写进 `.claude/settings.json` 的 deny 规则，Claude Code 会直接拦下。

## 常用命令

```bash
python3 -m unittest discover -s tools -p 'test_*.py'   # 机器人、desk.py、Lean 流程
pnpm --dir web install --frozen-lockfile                # 第一次装前端依赖
pnpm --dir web typecheck && pnpm --dir web test        # 前端类型检查 + 单元测试
pnpm --dir web build && node tools/smoke_frontend.mjs  # 前端冒烟测试（需要本机 Chrome，或设 CHROME_PATH）
pnpm --dir web dev                                      # 本地开发服务器
python3 -m unittest discover -s tools -p 'test_desk.py' # 只跑一个 Python 测试文件
pnpm --dir web test tests/lean.test.ts                  # 只跑一个前端测试文件
```

## 验证时容易踩的坑

- 本机没有 Chrome 时冒烟测试会打印「0/0 条断言通过」，等于没跑，不能算通过。要么设 `CHROME_PATH`，要么在 PR 里写明「冒烟没跑，看 CI」。
- `data/*.json` 是线上数据，机器人一天推几十次。冒烟测试和单元测试的期望值要从数据推出来，不要写死只在今天成立的数（某页一定 20 条、某篇一定在列表里）。CI 突然挂了，先查是不是数据变了碰出了写死的断言。
- 同一个数在首页和别的页对不上，多半是口径分叉：`tools/lean_desk.py overview()` 算一遍，页面又自己算一遍。以后端为准。

本机没有 `pnpm` 时用 `npx pnpm@11`（和 CI 同版本） 或 `corepack enable`。Lean 工程在 `lean/`，版本见 `lean/lean-toolchain`，需要 `$HOME/.elan/bin` 在 PATH 上。

## 工具

- Step 5（StepCode CLI，额度多）可以做 Lean 检查过的活（第二版、证伪、线索），不要用来找论文：`step -p --model step5-thesis/step-5 --approval-mode auto --non-interactive-approval allow "<任务>"`。
- 做任何证明或形式化之前，先查有没有人做过：GitHub 代码搜索、google-deepmind/formal-papers、arXiv 新版本和勘误。
