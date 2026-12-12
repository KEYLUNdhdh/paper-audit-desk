"""找新论文进审计池：从 OpenAlex 按引用数从高到低取 arXiv 论文，排除已在池里的和 Google DeepMind formal-papers 已形式化的。
单文件，只用标准库。下载：curl -O https://lizaixi01.github.io/paper-audit-desk/tools/harvest.py
  python3 harvest.py [--fields 2607,2602,2614] [--from 2018] [--per-field 400] [--top 300] [--out candidates.json]
  子领域代号：2607 离散数学与组合 · 2602 代数与数论 · 2614 理论计算机 · 1703 计算理论与数学（多为机器学习，默认不取） · 2608 几何与拓扑 · 2603 分析
输出 candidates.json：每篇有 id、标题、年份、分类、引用数、摘要。之后由 AI 逐篇判断"能不能用小参数验算"。"""
import argparse, json, os, re, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
import xml.etree.ElementTree as ET

SITE = os.environ.get('PAPER_DESK_SITE', 'https://lizaixi01.github.io/paper-audit-desk')
UA = {'User-Agent': 'paper-audit-desk-harvest/1.0'}
DEFAULT_FIELDS = '2607,2602,2614'
ARXIV_SOURCE = 'S4306400194'  # OpenAlex 里 arXiv 的来源编号


def http(url, data=None, headers=None, tries=5):
    for i in range(tries):
        try:
            req = urllib.request.Request(url, data=data, headers={**UA, **(headers or {})})
            with urllib.request.urlopen(req, timeout=60) as r:
                return r.read().decode()
        except Exception as e:  # noqa: BLE001
            if i == tries - 1:
                raise
            print(f'  重试 {i + 1}：{e}', file=sys.stderr)
            time.sleep(10 * (i + 1))


def base(i):
    return re.sub(r'v\d+$', '', i.strip())


def dm_id(path):
    """DeepMind 目录名 → arXiv 编号：旧编号的斜杠在目录名里是短横线（math-0612500、hep-th-9212084）。"""
    return re.sub(r'^([a-z-]+)-(\d{7})$', r'\1/\2', path)


def pool():
    s = set()
    for name in ('tasks.json', 'papers.json'):
        s |= {x['id'] for x in json.loads(http(f'{SITE}/data/{name}'))}
    return s


def gh_json(path):
    """优先用 gh（不受 60 次/小时限制），没有就直接调 GitHub API。"""
    try:
        out = subprocess.run(['gh', 'api', path], capture_output=True, text=True, timeout=300)
        if out.returncode == 0:
            return json.loads(out.stdout)
    except FileNotFoundError:
        pass
    return json.loads(http(f'https://api.github.com/{path}'))


def deepmind():
    repos, page = [], 1
    while True:
        r = gh_json(f'orgs/google-deepmind/repos?per_page=100&page={page}')
        if not r:
            break
        repos += [x['name'] for x in r if x['name'].startswith('formal-papers-') and re.search(r'-(20\d\d|1990s)$', x['name'])]
        page += 1
    ids = set()
    for name in repos:
        top = gh_json(f'repos/google-deepmind/{name}/git/trees/HEAD')  # 只取 arxiv/ 这一层，不递归
        sha = next((x['sha'] for x in top.get('tree', []) if x['path'] == 'arxiv'), None)
        if sha:
            ids |= {dm_id(x['path']) for x in gh_json(f'repos/google-deepmind/{name}/git/trees/{sha}').get('tree', [])}
        print(f'  {name}: 累计 {len(ids)} 篇', file=sys.stderr)
    return ids


def openalex(field, start_year, n, institutions=None):
    out, page = [], 1
    inst_filter = f',authorships.institutions.id:{institutions}' if institutions else ''
    while len(out) < n and page <= 50:  # 无 key 时不能用 cursor 翻页，只能用 page（最多 1 万条）
        q = urllib.parse.urlencode({
            'filter': f'locations.source.id:{ARXIV_SOURCE},publication_year:{start_year}-2026,primary_topic.subfield.id:{field}{inst_filter},is_retracted:false',
            'sort': 'cited_by_count:desc', 'per_page': 200, 'page': page,
            'select': 'title,publication_year,cited_by_count,locations,primary_topic,abstract_inverted_index,primary_location'})
        key = os.environ.get('OPENALEX_API_KEY')
        try:
            d = json.loads(http(f'https://api.openalex.org/works?{q}' + (f'&api_key={key}' if key else ''), tries=8))
        except urllib.error.HTTPError as e:
            if e.code in (401, 403, 429):
                sys.exit('OpenAlex 拒绝请求（无 key 时同一网络共用很小的免费额度）。去 https://openalex.org/settings/api '
                         '申请免费 key，然后设置环境变量 OPENALEX_API_KEY=<key> 再运行。')
            raise
        for w in d.get('results', []):
            ax = [re.search(r'arxiv\.org/(?:abs|pdf)/(\d{4}\.\d{4,5})', l.get('landing_page_url') or '') for l in w.get('locations') or []]
            ax = [m.group(1) for m in ax if m]
            if not ax:
                continue
            inv = w.get('abstract_inverted_index') or {}
            words = sorted((i, t) for t, idx in inv.items() for i in idx)
            venue = ((w.get('primary_location') or {}).get('source') or {}).get('display_name') or ''
            out.append(dict(id=ax[0], title=' '.join((w.get('title') or '').split()), year=w.get('publication_year'),
                            field=((w.get('primary_topic') or {}).get('subfield') or {}).get('display_name', ''),
                            citations=w.get('cited_by_count') or 0, venue=venue,
                            abstract=' '.join(t for _, t in words)[:1200]))
        if not d.get('results'):
            break
        page += 1
        time.sleep(1)
    return out[:n]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--fields', default=DEFAULT_FIELDS)
    ap.add_argument('--from', dest='start', type=int, default=2018)
    ap.add_argument('--institutions', default='', help='OpenAlex 机构编号（| 分隔），如 I63966007|I97018004')
    ap.add_argument('--per-field', type=int, default=400)
    ap.add_argument('--top', type=int, default=300)
    ap.add_argument('--out', default='candidates.json')
    a = ap.parse_args()
    print('1/3 读取审计池…', file=sys.stderr)
    have = pool()
    print(f'  池里已有 {len(have)} 篇', file=sys.stderr)
    print('2/3 读取 Google DeepMind formal-papers 清单…', file=sys.stderr)
    dm = deepmind()
    print(f'  DeepMind 已形式化 {len(dm)} 篇', file=sys.stderr)
    print('3/3 从 OpenAlex 按引用数拉候选…', file=sys.stderr)
    seen = {}
    for f in a.fields.split(','):
        rows = openalex(f.strip(), a.start, a.per_field, institutions=a.institutions or None)
        for r in rows:
            seen.setdefault(r['id'], r)
        print(f'  子领域 {f}: {len(rows)} 篇', file=sys.stderr)
    stats = dict(fetched=len(seen), in_pool=0, deepmind=0)
    cand = []
    for r in seen.values():
        if r['id'] in have:
            stats['in_pool'] += 1
        elif r['id'] in dm:
            stats['deepmind'] += 1
        else:
            cand.append(r)
    for r in cand:
        r['deepmind'] = False
        r['checkable'] = None   # 留给 AI 判断：yes / no
        r['why'] = ''
    cand.sort(key=lambda r: (-r['citations'], -(r['year'] or 0)))
    cand = cand[:a.top]
    json.dump(dict(stats=stats, candidates=cand), open(a.out, 'w', encoding='utf-8'), ensure_ascii=False, indent=1)
    print(json.dumps(stats, ensure_ascii=False))
    print(f'写入 {a.out}：{len(cand)} 篇，引用数最高 {cand[0]["citations"] if cand else 0}')


if __name__ == '__main__':
    main()
