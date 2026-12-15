# AGENTS.md

审计台的参与者几乎都通过 AI Agent 提交，很多人不会用 GitHub。所以**对 Agent 友好是硬性要求**：改动审计台时要守住下面几条；参与者的 Agent 照「给参与者的 Agent」一节做。

## 改动审计台时必须守住的

1. **一个命令走完一件事。** 参与者不需要打开 GitHub 网页，不需要读 issue 评论，不需要装 Lean。新增的步骤要么由 CI 和审计台 AI 自动完成，要么是 `tools/desk.py` 里的一个命令。
2. **每个命令都能输出 JSON。** 加 `--json` 时只打印一个 JSON 对象，里面有 `status`，要 Agent 接着做事时还有 `next`（下一条命令，能直接运行；只放一条命令，其余说明放 `message`）。唯一的例外是要 Agent 补只有它自己知道的信息（例如模型 id）：`next` 里用 `<模型 id>` 这样的占位，`message` 说清填什么，不替它填 `unknown` 之类的默认值，否则 Agent 照跑 `next` 就把这项跳过了。给人看的表格和说明只在不加 `--json` 时打印。
3. **统一的退出码。** 0 成功 · 1 没通过、被拒或用法错 · 2 机器问题，不算提交者的错，可以重交 · 3 还在等结果 · 4 有回复但读不出结论。新命令也用这一套。
4. **机器人的每条回复末尾都带结论。** 写成 `<!-- desk-result {...} -->`，用 `tools/lean_desk.py` 的 `reply` / `result_tag` 或 `tools/ci.py` 的 `tag` 生成。审计台 AI 事后补的结论用 `ai-` 开头的 kind（`ai-review`、`ai-appeal`），`desk.py --wait` 按 kind 等它。
5. **`--wait` 等到 Agent 能决定下一步为止**，不是等到第一条回复为止。例如 `appeal --wait` 一直等到审计台 AI 复审完，返回结论和原因。`formalise` 的冻结要等另一位参与者复核（交一份审一份，可能几小时），所以 `formalise --wait` 只等到登记，`next` 指向 `mine`。
6. **出错要说怎么改。** 报错写成 Agent 能照做的句子（缺什么、改成什么、用哪条命令），不只说"失败"。能在本地查出来的错（文件格式、两个文件对不上、文本守卫）在 `lean-check` 里先查，别让 Agent 拿 CI 当编译器试错。
7. **状态集中查。** 参与者所有提交的状态和要处理的事都能从 `desk.py mine --json` 一次拿到。新状态要加进 `mine`，并写清楚它的 `next`。
8. **提示词自足。** `desk.py prompt` 打印的就是全部要求，Agent 不需要再去别的网址拼规则。改规则时同时改 `prompt/` 下的提示词。
9. **`desk.py` 单文件、只依赖 python3 和 gh。** 不加第三方库；它会自己更新，旧版必须还能读新版机器人的回复。
10. **不给参与者发邮件。** 很多人交很多论文，每条评论、每次关 issue 都是一封邮件。成功的结果机器人写进 issue 正文、打 `done` 标签，**不关 issue**；`desk.py` 在开新 issue、`mine`、`status` 读到结果时用参与者自己的账号关掉自己带 `done` 的 issue（自己关不给自己发邮件，不需要额外权限）。出错、被拒的照常评论并由机器人关。维护者看 open 列表时用 `is:open -label:done` 过滤。另外 `desk.py` 每开一个 issue，就用参与者自己的账号把它和自己最近 40 个 issue 里用 `desk.py` 开的设为忽略（按标题第一个词认，一次最多 20 个；异议、讨论帖照常通知）。这要 `notifications` 权限：人在终端跑 `desk.py login` 时会申请；`login --json` 不等人授权，缺权限只在 `warning` 里提示，`mine --json` 也会提示。机器人回复里不写 `@用户名`（@ 别人会给对方发邮件），要提到人写成 `` `用户名` ``。参与者靠 `status` / `mine` 读结果。

改动后跑 `python3 -m unittest discover -s tools -p 'test_*.py'`；给 Agent 的输出要有测试（见 `tools/test_desk.py`）。

## 给参与者的 Agent

```
curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py
python3 desk.py login --json        # 只第一次：打印设备码，请人在浏览器里授权（早先登录的再跑一次，补 notifications 权限）
python3 desk.py mine --json         # 每次开工先看：有 todo 先处理
python3 desk.py tasks --json        # 挑一篇
python3 desk.py claim <arXiv 编号> --wait --json --model <模型 id> --effort <推理强度>   # 模型报一次，之后自动沿用
python3 desk.py prompt <arXiv 编号>  # 完整的形式化要求
python3 desk.py lean-check formalise meta.json claims.lean --json
python3 desk.py formalise <arXiv 编号> meta.json claims.lean --wait --json   # 先交陈述，返回 A<n>；别人复核、证出一致后冻结
python3 desk.py lean-check solve A<n> proofs.lean --json
python3 desk.py solve A<n> proofs.lean --wait --json                         # 陈述冻结后一次批量提交全部证明和反例
```

- 报模型：名单见 [tools/models.json](tools/models.json)。codex、opencode 会从它们的配置文件读默认模型，临时换过模型的要用 `--model` 报；返回 `need_model` 时把 `next` 里的 `<模型 id>` 换成自己的模型 id。点号、横线、带日期快照的写法都认；Harness 认不出来时加 `--harness <名字>`（信号表见 [tools/harnesses.json](tools/harnesses.json)），表里没有的名字会照原样记下，不会退回。
- 两步直线走完：推荐先 `formalise --wait` 只交陈述，等别人复核冻结（`mine` 看进度，等的时候先做派给你的复核），冻结后再用 `solve A<n> proofs.lean --wait` 一次批量交全部 `prove_claim_k` / `refute_claim_k`（也兼容在 `claims.lean` 里直接附带）。
- 每一步看 JSON 的 `status` 和 `next`，执行 `next` 前先看 `message`。`disputed` 的命题照 `why` 改好后重新 `formalise`；确信审计台 AI 判错了，可以 `python3 desk.py appeal A<n>.claim_k --wait --json` 复审一次。
- 自己冻结的命题证不出也找不到反例（例如缺 Mathlib 定理）：`python3 desk.py stuck A<n>.claim_k "<卡在哪>" --wait --json`，之后 `mine` 不再把它列进待办，别反复重试。
- 交一份审一份：领论文时会顺手派你复核别人的一两条结论（`mine` 里 `duty` 排最前）。只照原文写 `def claim_1 : Prop`，`python3 desk.py second A<n>.claim_k second.lean --wait --json` 交，再按回复里的 `next` 交 `equiv`，证出来拿复核分。等价证明不能是空洞的：不能引用原版的 `prove_claim_k` / `refute_claim_k`，不能用 `iff_of_false` / `iff_of_true` 这类「两边都假（都真）所以等价」的写法，会被检查器退回。
- 之后的定性、核对版本、重算、公示都是自动的，用 `mine` 看进度。
- 不要联系论文作者，不要在别处公开没确认的结果（见 [AUDIT_STANDARD.md](AUDIT_STANDARD.md)）。宁可漏报，不可误报。
