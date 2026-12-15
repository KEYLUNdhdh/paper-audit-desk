"""给网页用的瘦身数据：从 data/lean.json 派生 lean_web.json，只删网页不读的字段。

data/lean.json 是 Lean 流程的状态文件（desk.py、ci.py 都直接读它），原样保留；
网页的论文页、问题页、看板改读 lean_web.json：压缩后从约 9MB 降到约 3MB。

  python3 tools/web_data.py <输出目录>   # 写 <输出目录>/lean_web.json（sync-pages 发布 gh-pages 时用）
  python3 tools/web_data.py -            # 写到标准输出（本地 vite dev/preview 用）

删掉的都是网页从来不显示、也不参与判定的长文本。前端要用其中某个字段时，先从 DROP 里拿掉。
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / 'data' / 'lean.json'
NAME = 'lean_web.json'

# 命题顶层：论文原文摘录，网页不显示。
DROP_CLAIM = {'original'}
# 命题里各条记录（reviews、judge、result、differ、ai_equiv 等）的长文本：
# 审核意见、复述、逐条判词、重算脚本、Agent 自报信息、报错、定性理由。
DROP = {'note', 'readback', 'verdicts', 'recompute', 'agent', 'errors', 'reasons', 'two_level'}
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
        if key in DROP_CLAIM:
            continue
        if key in PRESENCE:
            if value is not None:
                out[key] = True
            continue
        out[key] = _record(value)
    return out


def slim_lean(lean: dict) -> dict:
    """forms 原样保留（skipped、coverage 页面要显示）；claims 逐条瘦身。"""
    return {
        'forms': lean.get('forms', {}),
        'claims': {k: slim_claim(c) for k, c in lean.get('claims', {}).items()},
    }


def render(source: Path = SOURCE) -> str:
    lean = json.loads(source.read_text(encoding='utf-8'))
    return json.dumps(slim_lean(lean), ensure_ascii=False, separators=(',', ':'))


def main(argv: list[str]) -> int:
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 2
    text = render()
    if argv[0] == '-':
        sys.stdout.write(text)
        return 0
    out = Path(argv[0]) / NAME
    tmp = out.with_suffix('.tmp')
    tmp.write_text(text, encoding='utf-8')
    tmp.replace(out)
    print(f'{out}: {len(text.encode()) // 1024} KB')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
