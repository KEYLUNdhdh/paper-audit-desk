#!/usr/bin/env python3
"""智能唤醒 / 自续跑审计台 AI 工作流（desk-ai.yml 与 desk-ai-slow.yml）。

解决两个长期导致审计台 AI 停摆的问题：
1. GitHub Actions 的 schedule 定时触发经常被推迟或丢掉 10–18 小时；
2. 无条件触发 workflow_dispatch 或绑定 workflow_run: [lean] 会在高并发时不断取消 pending 队列造成活锁饥饿。

策略（幂等、防活锁）：
- 先按本地 data/ 跑 ai_desk.plan(lane)：没有待办（shards == 0）直接跳过，不占 runner；
- 再查该 workflow 最近 10 条 run：只要除当前 run（GITHUB_RUN_ID）之外已经有一条处于
  queued / pending / waiting / requested 状态，就跳过（绝不顶掉已排队的下一轮）；
- 否则调用 GitHub REST API 触发一次 workflow_dispatch（ref=main）。

任何网络或权限错误只打告警、返回 0，绝不拖垮上游的 record / expire job。

用法：python3 tools/trigger_desk_ai.py [fast|slow|both]
"""
import json
import os
import sys
import urllib.error
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ai_desk  # noqa: E402

WORKFLOWS = {
    'fast': 'desk-ai.yml',
    'slow': 'desk-ai-slow.yml',
}
PENDING_STATUSES = {'queued', 'pending', 'waiting', 'requested'}


def github_api(method, path, payload=None, token=None, timeout=15):
    url = 'https://api.github.com' + path
    headers = {
        'Accept': 'application/vnd.github+json',
        'User-Agent': 'paper-audit-desk-trigger',
        'X-GitHub-Api-Version': '2022-11-28',
    }
    if token:
        headers['Authorization'] = 'Bearer ' + token
    data = None
    if payload is not None:
        data = json.dumps(payload).encode('utf-8')
        headers['Content-Type'] = 'application/json'
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        raw = resp.read().decode('utf-8').strip()
        return json.loads(raw) if raw else {}


def maybe_dispatch(lane, repo=None, token=None, ref=None, current_run_id=None, api=None, planner=None):
    """按待办量与队列状态决定是否触发某条车道。返回结构化结果字典。"""
    if lane not in WORKFLOWS:
        raise ValueError(f'未知车道：{lane}（应为 fast 或 slow）')
    repo = repo or os.environ.get('GITHUB_REPOSITORY', 'lizaixi01/paper-audit-desk')
    token = token if token is not None else (os.environ.get('GH_TOKEN') or os.environ.get('GITHUB_TOKEN') or '')
    ref = ref or os.environ.get('DESK_AI_REF', 'main')
    cur_id = str(current_run_id if current_run_id is not None else (os.environ.get('GITHUB_RUN_ID') or '')).strip()
    wf = WORKFLOWS[lane]
    plan_fn = planner or ai_desk.plan
    p = plan_fn(lane)
    if not p.get('shards'):
        return {'lane': lane, 'workflow': wf, 'action': 'skip', 'reason': 'idle',
                'total': p.get('total', 0), 'shards': 0}
    if not token and api is None:
        return {'lane': lane, 'workflow': wf, 'action': 'skip', 'reason': 'no_token',
                'total': p.get('total', 0), 'shards': p.get('shards', 0)}
    call = api or (lambda method, path, payload=None: github_api(method, path, payload=payload, token=token))
    try:
        res = call('GET', f'/repos/{repo}/actions/workflows/{wf}/runs?per_page=10')
        runs = (res or {}).get('workflow_runs') or []
        for r in runs:
            rid = str(r.get('id') or '')
            if cur_id and rid == cur_id:
                continue
            if r.get('status') in PENDING_STATUSES:
                return {'lane': lane, 'workflow': wf, 'action': 'skip', 'reason': 'already_pending',
                        'pending_id': r.get('id'), 'pending_status': r.get('status'),
                        'total': p.get('total', 0), 'shards': p.get('shards', 0)}
        call('POST', f'/repos/{repo}/actions/workflows/{wf}/dispatches', {'ref': ref})
        return {'lane': lane, 'workflow': wf, 'action': 'dispatched',
                'total': p.get('total', 0), 'shards': p.get('shards', 0)}
    except urllib.error.HTTPError as e:
        body = ''
        try:
            body = e.read().decode('utf-8', 'replace')[:200]
        except Exception:
            pass
        return {'lane': lane, 'workflow': wf, 'action': 'error', 'reason': f'http_{e.code}',
                'detail': body, 'total': p.get('total', 0), 'shards': p.get('shards', 0)}
    except Exception as e:
        return {'lane': lane, 'workflow': wf, 'action': 'error', 'reason': type(e).__name__,
                'detail': str(e)[:200], 'total': p.get('total', 0), 'shards': p.get('shards', 0)}


def main(argv=None):
    args = list(sys.argv[1:] if argv is None else argv)
    target = args[0] if args else 'both'
    if target == 'both':
        lanes = ['fast', 'slow']
    elif target in WORKFLOWS:
        lanes = [target]
    else:
        print(f'用法：python3 tools/trigger_desk_ai.py [fast|slow|both]（收到 {target!r}）', file=sys.stderr)
        return 1
    out = [maybe_dispatch(lane) for lane in lanes]
    for row in out:
        print('trigger_desk_ai:', json.dumps(row, ensure_ascii=False))
    return 0


if __name__ == '__main__':
    sys.exit(main())
