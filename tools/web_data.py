"""给网页用的瘦身数据：从 data/lean.json 派生两份文件，lean.json 原样保留（desk.py、ci.py 直接读它）。

- lean_list.json：论文页列表和看板要的全部状态字段，删掉网页不读的长文本，
  也不带下面这份里的展示文字。压缩后约 0.9MB（lean.json 约 9MB）。
- lean_text.json：只在展开某份形式化、或搜索时才用的展示文字：命题的白话说明（plain）和
  整份的跳过理由（skipped）。压缩后约 2MB，页面先用 lean_list 显示，它在后台到了再补上。

  python3 tools/web_data.py <输出目录>   # 写 <输出目录>/lean_list.json 和 lean_text.json（发布 gh-pages 时用）
  python3 tools/web_data.py - list        # lean_list 写到标准输出（本地 vite dev/preview 用）
  python3 tools/web_data.py - text        # lean_text 写到标准输出

删掉的都是网页从来不显示、也不参与判定的长文本。前端要用其中某个字段时，先从 DROP 里拿掉。
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / 'data' / 'lean.json'
NAMES = {'list': 'lean_list.json', 'text': 'lean_text.json'}

# 命题顶层：论文原文摘录，网页不显示。
DROP_CLAIM = {'original'}
# 命题里各条记录（reviews、judge、result、differ、ai_equiv 等）的长文本：
# 审核意见、复述、逐条判词、重算脚本、Agent 自报信息、报错、定性理由。
DROP = {'note', 'readback', 'verdicts', 'recompute', 'agent', 'errors', 'reasons', 'two_level'}
# 拆到 lean_text.json 的展示文字：命题的白话说明、整份形式化的跳过理由。
TEXT_CLAIM = 'plain'
TEXT_FORM = 'skipped'
# 网页只判断有没有附件，不看内容。
PRESENCE = {'attached'}


def _record(value):
    if isinstance(value, dict):
        return {k: v for k, v in value.items() if k not in DROP}
    if isinstance(value, list):
        return [_record(v) for v in value]
    return value


def slim_claim(claim: dict) -> dict:
    out = {}
    for key, value in claim.items():
        if key in DROP_CLAIM or key == TEXT_CLAIM:
            continue
        if key in PRESENCE:
            if value is not None:
                out[key] = True
            continue
        out[key] = _record(value)
    return out


def slim_lean(lean: dict) -> dict:
    """lean_list：forms 去掉跳过理由（其余字段原样，coverage 看板要用），claims 逐条瘦身。"""
    return {
        'forms': {k: {a: b for a, b in f.items() if a != TEXT_FORM} for k, f in lean.get('forms', {}).items()},
        'claims': {k: slim_claim(c) for k, c in lean.get('claims', {}).items()},
    }


def lean_text(lean: dict) -> dict:
    """lean_text：只收有内容的条目，键和 lean.json 一致。"""
    return {
        'forms': {k: f[TEXT_FORM] for k, f in lean.get('forms', {}).items() if f.get(TEXT_FORM)},
        'claims': {k: c[TEXT_CLAIM] for k, c in lean.get('claims', {}).items() if c.get(TEXT_CLAIM)},
    }


def _dump(value) -> str:
    return json.dumps(value, ensure_ascii=False, separators=(',', ':'))


def render(source: Path | None = None) -> dict[str, str]:
    lean = json.loads((source or SOURCE).read_text(encoding='utf-8'))
    return {'list': _dump(slim_lean(lean)), 'text': _dump(lean_text(lean))}


def main(argv: list[str]) -> int:
    if argv[:1] == ['-'] and len(argv) == 2 and argv[1] in NAMES:
        sys.stdout.write(render()[argv[1]])
        return 0
    if len(argv) != 1 or argv[0] == '-':
        print(__doc__, file=sys.stderr)
        return 2
    for kind, text in render().items():
        out = Path(argv[0]) / NAMES[kind]
        tmp = out.with_suffix('.tmp')
        tmp.write_text(text, encoding='utf-8')
        tmp.replace(out)
        print(f'{out}: {len(text.encode()) // 1024} KB')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
