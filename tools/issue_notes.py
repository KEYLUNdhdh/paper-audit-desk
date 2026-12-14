"""把审计台 AI 一轮巡检的回复（notes.json，tools/lean_desk.py ai_record 写的）发到 issue 上。

- 没有 key 的：要提交者知道或处理的（判 problem、反例、复审结果……），照常发评论，提交者会收到邮件。
- 有 key（命题编号）的：第二版、等价这类进度，不需要提交者做什么。写进 issue 正文末尾的一块进度区，
  同一条命题只留最新一行。改正文不发通知；改不了（取不到正文、太长）就不写，绝不退回发评论。

用法：python3 tools/issue_notes.py notes.json
"""
import json, re, subprocess, sys
from pathlib import Path

PREFIX = '**审计台 AI**：'
START, END = '<!-- desk-ai-progress -->', '<!-- /desk-ai-progress -->'
HEAD = '**审计台 AI 进度**（第二版和等价，每条命题只留最新一条；这里更新不发通知）：'
LINE = re.compile(r'^- `([^`]+)`：(.*)$')
BODY_SEP = '\n\n---\n\n**审计台机器人**：'   # 和 desk.py、.github/actions/commit-and-reply 一致
LIMIT = 60000   # GitHub issue 正文上限 65536 字符，留点余量


def merge(body, items):
    """把 [(命题编号, 回复)] 并进正文的进度区（没有就加在末尾），同一命题后来的覆盖先前的。返回新正文。"""
    body = body or ''
    rows = {}
    if START in body and END in body:
        head, rest = body.split(START, 1)
        block, tail = rest.split(END, 1)
        for line in block.splitlines():
            m = LINE.match(line)
            if m:
                rows[m.group(1)] = m.group(2)
    elif BODY_SEP in body:
        # 放在机器人追加的结果段前面：desk.py status 只读最后一个分隔之后的结果段，进度不掺进去
        head, tail = body.split(BODY_SEP, 1)
        head, tail = head.rstrip() + '\n\n', '\n' + BODY_SEP + tail
    else:
        head, tail = body.rstrip() + '\n\n', ''
    for key, text in items:
        rows[key] = ' '.join(str(text).split())   # 一条一行，免得换行把进度区拆坏
    block = '\n'.join([HEAD, ''] + [f'- `{k}`：{v}' for k, v in rows.items()])
    return f'{head}{START}\n{block}\n{END}{tail}'


def gh(*args, **kw):
    timeout = kw.pop('timeout', 30)
    try:
        return subprocess.run(['gh', *args], capture_output=True, text=True, timeout=timeout, **kw)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(['gh', *args], 124, '', 'timeout')


def send(notes, run=gh):
    """评论逐条发；进度按 issue 合并，每个 issue 一轮只改一次正文。返回 (评论数, 改正文的 issue 数)。"""
    comments, edits, quiet = 0, 0, {}
    for n in notes:
        if n.get('key'):
            quiet.setdefault(n['issue'], []).append((n['key'], n['text']))
        else:
            out = run('issue', 'comment', str(n['issue']), '--body', PREFIX + n['text'])
            if out.returncode:
                print(f'#{n["issue"]}: 未确认评论发送成功（gh 退出码 {out.returncode}），请先核对该 issue 的评论', file=sys.stderr)
            else:
                comments += 1
    for issue, items in quiet.items():
        out = run('issue', 'view', str(issue), '--json', 'body', '-q', '.body')
        if out.returncode:   # 取不到正文就不能改，否则会把提交者的正文整个换掉
            print(f'#{issue}: 取不到正文，进度这轮不写', file=sys.stderr)
            continue
        body = merge(out.stdout.rstrip('\n'), items)
        if len(body) > LIMIT:
            print(f'#{issue}: 正文太长，进度这轮不写', file=sys.stderr)
            continue
        if run('issue', 'edit', str(issue), '--body-file', '-', input=body).returncode == 0:
            edits += 1
    return comments, edits


def report(notes, run=gh):
    """先处理完全部回复，再报告未送达的评论。进度区更新仍然允许跳过。"""
    expected = sum(1 for n in notes if not n.get('key'))
    comments, edits = send(notes, run=run)
    print(f'评论 {comments}/{expected} 条，进度写进 {edits} 个 issue 的正文')
    return 0 if comments == expected else 1


if __name__ == '__main__':
    f = Path(sys.argv[1] if len(sys.argv) > 1 else 'notes.json')
    if f.exists():
        sys.exit(report(json.loads(f.read_text(encoding='utf-8'))))
