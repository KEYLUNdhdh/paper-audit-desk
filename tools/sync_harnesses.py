#!/usr/bin/env python3
"""对照上游检查 Harness 表（tools/harnesses.json）：少收了谁、有哪些名字没人认。

  python3 tools/sync_harnesses.py                # best-of-Agent-Harnesses 里、表里还没有的项目（按 star 排）
  python3 tools/sync_harnesses.py --all          # 全都列出来，不只缺的
  python3 tools/sync_harnesses.py --limit 20     # 只列前 20 个（默认 40）
  python3 tools/sync_harnesses.py --audit        # data/lean.json 里自报过、表里没有的 Harness 名

只打印、不改文件。那张表里每一行都是一条探测信号，认错就会把别人的活记到错的人头上；
新信号要看上游（agent-detector 的 README 有信号和顺序）再手写，不自动生成。
上游数据：best-of-Agent-Harnesses（CC-BY-SA-4.0）、agent-detector（MIT）。
"""
import json
import re
import sys
import urllib.request
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
import agents  # noqa: E402

BEST_OF = 'https://ryanalberts.github.io/best-of-Agent-Harnesses/harnesses.json'


def fetch_json(url):
    req = urllib.request.Request(url, headers={'Accept': 'application/json',
                                               'User-Agent': 'paper-audit-desk-harness-sync/1.0'})
    with urllib.request.urlopen(req, timeout=30) as r:
        return json.loads(r.read())


def norm(s):
    """比对名字用：去掉大小写、连字符、点，只留字母数字。"""
    return re.sub(r'[^a-z0-9]', '', str(s or '').lower())


def known_names():
    """表里认得出的写法：id、显示名、别名。"""
    return {norm(x) for x in agents.HARNESSES} | {norm(x) for x in agents.HARNESS_NAMES.values()} \
        | {norm(x) for x in agents.HARNESS_ALIASES}


def projects():
    data = fetch_json(BEST_OF)
    return [dict(id=p.get('github_id') or '', stars=p.get('stars') or 0, desc=p.get('desc') or '')
            for p in data.get('projects') or []]


def audit():
    """data/lean.json 里自报过、表里没有的 Harness 名（都记在「其他」下）。"""
    lean = json.loads((ROOT / 'data' / 'lean.json').read_text(encoding='utf-8'))
    seen = Counter()
    for rec in list(lean.get('forms', {}).values()) + [c.get('result') or {} for c in lean.get('claims', {}).values()]:
        name = (rec.get('agent') or {}).get('harness_claimed')
        if name:
            seen[name] += 1
    return seen.most_common()


def main(argv):
    if '--audit' in argv:
        rows = audit()
        for name, n in rows:
            print(f'{n:5}  {name}')
        print(f'表里没有的 Harness 名 {len(rows)} 个', file=sys.stderr)
        return 0
    known = known_names()
    try:
        items = projects()
    except Exception as e:  # noqa: BLE001  网络问题不算失败
        print(f'拉不到 {BEST_OF}：{e}', file=sys.stderr)
        return 2
    missing = [p for p in items if norm(p['id'].split('/')[-1]) not in known]
    limit = len(items) if '--all' in argv else int(argv[argv.index('--limit') + 1]) if '--limit' in argv else 40
    shown = (items if '--all' in argv else missing)
    for p in sorted(shown, key=lambda p: -p['stars'])[:limit]:
        print(f'{p["stars"]:6}  {p["id"]}')
    print(f'best-of 收录 {len(items)} 个，表里对得上 {len(items) - len(missing)} 个，'
          f'没对上的 {len(missing)} 个（多是框架、基准、MCP，不都是 Harness）', file=sys.stderr)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
