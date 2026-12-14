#!/usr/bin/env python3
"""把筛选过、判断能用 Lean 审计的论文一键放进待领池（维护者本机运行，在审计台仓库的 clone 里）。

流程：screen.py 按 arXiv 主分类和查重筛 → 本脚本 todo 出待判断清单 → 侦察 Agent 照 prompt/screen-zh.md
逐篇判断，写 judgements.jsonl → 本脚本 add 核对后放进待领池。

  python3 tools/add_screened.py todo <screened.jsonl> [--judged judgements.jsonl] [--out todo.jsonl] [--limit 2000]
      列出还没判断过的论文（title、primary、abstract），优先 AI 理论、博弈经济、图论组合、编码、序列、数论，同方向按引用数从高到低。

  python3 tools/add_screened.py add <screened.jsonl> <judgements.jsonl> [--limit 500] [--mathlib 目录] [--pr]
      逐篇核对：在 screened.jsonl 里且通过了筛选；不在审计台已有的论文里；判断为 formalisable；
      mathlib 里列的名字 1–20 个，且每个都能在本地 Mathlib 源码里找到（一个找不到就整篇不收）。
      通过的按引用数从高到低取前 --limit 篇，写进 data/tasks.json，重算 overview / directions 的计数，
      明细写到 judgements.jsonl 旁边的 add_report.json。
      加 --pr：从 origin/main 切新分支、提交、推送并开 PR（工作区要干净）。不加只改本地文件，方便先看结果。
"""
import argparse, json, re, subprocess, sys, time
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import ci  # noqa: E402
import screen  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
MATHLIB = ROOT / 'lean' / '.lake' / 'packages' / 'mathlib' / 'Mathlib'
PRIORITY = ['ai', 'econ', 'graph', 'code', 'seq', 'nt', 'alg', 'other']   # 优先 AI 理论与博弈经济，再按 Mathlib 覆盖从好到差
TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?₀-₉]*(?:\.[A-Za-z_][A-Za-z0-9_'!?₀-₉]*)*")
DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*'
                  r'(?:def|abbrev|structure|class|inductive|theorem|lemma|instance|opaque|axiom)\s+([^\s:({\[]+)')
NS = re.compile(r'^\s*(namespace|section|end)(?:\s+([^\s]+))?\s*$')


def read_jsonl(path):
    rows, bad = [], 0
    for line in Path(path).read_text(encoding='utf-8').splitlines():
        if line.strip():
            try:
                rows.append(json.loads(line))
            except ValueError:
                bad += 1
    return rows, bad


def mathlib_names(root):
    """Mathlib 里出现过的名字：源码中所有带点或不带点的标识符，加上按 namespace 拼出的声明全名。"""
    root = Path(root)
    if not root.is_dir():
        sys.exit(f'找不到 Mathlib 源码：{root}（先在 lean/ 下 lake exe cache get，或用 --mathlib 指定）')
    names = set()
    for f in root.rglob('*.lean'):
        text = f.read_text(encoding='utf-8', errors='ignore')
        names.update(TOKEN.findall(text))
        stack = []
        for line in text.splitlines():
            m = NS.match(line)
            if m:
                if m.group(1) == 'namespace':
                    stack.append(('namespace', m.group(2).split('.')))
                elif m.group(1) == 'section':
                    stack.append(('section', m.group(2).split('.') if m.group(2) else []))
                elif not m.group(2):
                    # Lean permits a bare `end`, which closes the most recent
                    # namespace or section command. Keep frames so
                    # `namespace A.B; end` removes both components, while a
                    # section's `end` does not accidentally close its namespace.
                    if stack:
                        stack.pop()
                else:
                    target = m.group(2).split('.')
                    while target and stack:
                        _, frame = stack[-1]
                        if len(target) >= len(frame) and target[-len(frame):] == frame:
                            target = target[:-len(frame)]
                            stack.pop()
                        elif len(target) <= len(frame) and frame[-len(target):] == target:
                            kind, _ = stack[-1]
                            stack[-1] = (kind, frame[:-len(target)])
                            target = []
                        else:
                            break
                continue
            m = DECL.match(line)
            if m:
                name = m.group(1).removeprefix('_root_.')
                prefix = [part for kind, frame in stack if kind == 'namespace' for part in frame]
                names.add('.'.join(prefix + [name]) if prefix and not m.group(1).startswith('_root_.') else name)
    return names


def existing():
    s = {screen.base(t['id']) for t in ci.load('tasks.json', []) + ci.load('papers.json', [])}
    s |= {screen.base(f['paper']) for f in ci.load('lean.json', {}).get('forms', {}).values()}
    return s


def todo(a):
    rows, _ = read_jsonl(a.screened)
    judged = {screen.base(j.get('arxiv', '')) for j in read_jsonl(a.judged)[0]} if a.judged and Path(a.judged).exists() else set()
    have = existing()
    keep = [r for r in rows if r['screen']['keep'] and r['arxiv'] not in judged and r['arxiv'] not in have]
    keep.sort(key=lambda r: (PRIORITY.index(r['screen']['topic']) if r['screen']['topic'] in PRIORITY else 9,
                             -(r.get('citations') or 0)))
    with open(a.out, 'w', encoding='utf-8') as f:
        for r in keep[:a.limit]:
            f.write(json.dumps(dict(arxiv=r['arxiv'], title=r.get('title'), primary=r['screen']['primary'],
                                    abstract=r['screen'].get('abstract')), ensure_ascii=False) + '\n')
    print(json.dumps(dict(waiting=len(keep), written=min(len(keep), a.limit), out=a.out,
                          by_topic=dict(Counter(r['screen']['topic'] for r in keep[:a.limit]))), ensure_ascii=False))


def check(j, screened, have, names):
    """返回 (通过与否, 原因)。原因是固定的几种，方便计数。"""
    pid = screen.base(j.get('arxiv', ''))
    r = screened.get(pid)
    if not r:
        return False, '不在筛选结果里'
    if not r['screen']['keep']:
        return False, '没通过第一道筛选'
    if pid in have:
        return False, '审计台已有'
    if j.get('formalisable') is not True:
        return False, '判断为写不出'
    ml = j.get('mathlib')
    if not isinstance(ml, list) or not 1 <= len(ml) <= 20 or not all(isinstance(x, str) and x.strip() for x in ml):
        return False, 'mathlib 字段不合格'
    if not str(j.get('claim', '')).strip() or not str(j.get('why', '')).strip():
        return False, '缺 claim 或 why'
    missing = [x for x in ml if x.strip() not in names]
    if missing:
        return False, 'Mathlib 里查不到：' + '、'.join(missing[:3])
    return True, '通过'


def add(a):
    rows, _ = read_jsonl(a.screened)
    screened = {r['arxiv']: r for r in rows}
    judgements, bad = read_jsonl(a.judgements)
    print(f'读入判断 {len(judgements)} 行（{bad} 行不是 JSON），正在索引 Mathlib …', file=sys.stderr)
    names = mathlib_names(a.mathlib)
    have = existing()
    reasons, ok, seen, report = Counter(), [], set(), []
    reasons['不是 JSON'] = bad
    for j in judgements:
        pid = screen.base(j.get('arxiv', ''))
        if pid in seen:
            reasons['重复'] += 1
            continue
        seen.add(pid)
        good, why = check(j, screened, have, names)
        reasons[why.split('：')[0]] += 1
        report.append(dict(arxiv=pid, ok=good, reason=why))
        if good:
            ok.append((screened[pid], j))
    ok.sort(key=lambda x: -(x[0].get('citations') or 0))
    take, later = ok[:a.limit], ok[a.limit:]

    if a.pr:
        branch = f'data/add-screened-{time.strftime("%Y%m%d-%H%M%S")}'
        git('diff', '--quiet')
        git('diff', '--cached', '--quiet')
        git('fetch', '-q', 'origin')
        git('switch', '-q', '-c', branch, 'origin/main')
    tasks = ci.load('tasks.json', [])
    have_now = {t['id'] for t in tasks}
    added = []
    for r, j in take:
        if r['arxiv'] in have_now:
            continue
        s = r['screen']
        row = dict(id=r['arxiv'], title=r.get('title') or '', year=s.get('year') or r.get('year'), field=s['primary'],
                   topic=s['topic'], citations=r.get('citations') or 0, citations_checked=bool(r.get('citations')),
                   why=str(j['claim']).strip()[:200], source='screened', added_by=a.by, added_at=ci.now(),
                   lean_ready=dict(mathlib=[x.strip() for x in j['mathlib']], why=str(j['why']).strip()[:200]))
        spot = str(j.get('spotlight') or r.get('spotlight') or '').strip()[:80]
        if spot:
            row['spotlight'] = spot
        added.append(row)
    tasks.extend(added)
    ci.save('tasks.json', tasks)
    ci.sync_counts(tasks)
    summary = dict(judged=len(judgements), passed=len(ok), added=len(added), left_for_next_batch=len(later),
                   reasons=dict(reasons.most_common()), by_topic=dict(Counter(t['topic'] for t in added)),
                   open_tasks=len(tasks))
    Path(a.judgements).with_name('add_report.json').write_text(
        json.dumps(dict(summary=summary, papers=report), ensure_ascii=False, indent=1), encoding='utf-8')
    print(json.dumps(summary, ensure_ascii=False, indent=1))
    if a.pr and added:
        git('add', 'data/tasks.json', 'data/overview.json', 'data/directions.json')
        title = f'data: 待领池加入 {len(added)} 篇判断可用 Lean 审计的论文'
        body = ('由 `tools/add_screened.py add` 生成：先经 `screen.py` 按 arXiv 主分类和查重筛选，'
                '再由侦察 Agent 按 `prompt/screen-zh.md` 判断，本脚本核对格式并在本地 Mathlib 源码里查过每个名字。\n\n'
                f'```json\n{json.dumps(summary, ensure_ascii=False, indent=1)}\n```\n\n'
                '「判断可写」不等于一定写得出；写不出的会走全部跳过、两人确认后移出待领池。')
        git('commit', '-q', '-m', title)
        git('push', '-q', '-u', 'origin', branch)
        print(subprocess.run(['gh', 'pr', 'create', '--title', title, '--body', body], cwd=ROOT,
                             capture_output=True, text=True, check=True).stdout.strip())


def git(*args):
    r = subprocess.run(['git', *args], cwd=ROOT, capture_output=True, text=True)
    if r.returncode:
        sys.exit(f'git {" ".join(args)} 失败' + ('：工作区有未提交的改动，先提交或清掉' if 'diff' in args else f'：{r.stderr.strip()}'))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    t = sub.add_parser('todo')
    t.add_argument('screened')
    t.add_argument('--judged')
    t.add_argument('--out', default='todo.jsonl')
    t.add_argument('--limit', type=int, default=2000)
    d = sub.add_parser('add')
    d.add_argument('screened')
    d.add_argument('judgements')
    d.add_argument('--limit', type=int, default=500)
    d.add_argument('--mathlib', default=str(MATHLIB))
    d.add_argument('--by', default='workbuddy-hy4', help='记在 added_by 里的侦察者')
    d.add_argument('--pr', action='store_true')
    a = ap.parse_args()
    todo(a) if a.cmd == 'todo' else add(a)


if __name__ == '__main__':
    main()
