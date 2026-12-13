#!/usr/bin/env python3
"""侦察候选进待领池前的第一道筛选：只用 arXiv 自己的元数据和查重，不靠 AI 判断，结果可复现。

  python3 tools/screen.py <candidates.jsonl> [--out screened.jsonl] [--cache arxiv_cache.json] [--no-deepmind] [--check-tex]

逐篇做四件事：
  1. 去重，并排除审计台已有的（待领池 tasks.json、已审 papers.json、Lean 形式化 lean.json）
  2. 向 arXiv API 取主分类、全部分类、标题、年份、摘要（每批 100 篇，间隔 3 秒；结果存进 --cache，中断后重跑会接着取）
  3. 按主分类过滤：留 KEEP 里的数学、离散与理论计算机、AI 理论、经济博弈、量子信息与控制等有严格数学定理的分类，纯实验/工程/观测物理等一律不要
  4. 排除 Google DeepMind formal-papers 已形式化的（用 harvest.py 的查法，需要已登录的 gh；--no-deepmind 跳过）
  （可选 --check-tex：再核对 arXiv 有 LaTeX 源码，过滤掉只有 PDF 没法由审计台 AI 审核的论文）
方向（topic）按主分类定，不再按标题关键词猜；只有 cs.IT / math.IT / cs.CR / eess.SP 再按标题细分子方向。

输出 screened.jsonl：每行是原候选加一个 screen 字段 {keep, reason, primary, cats, year, abstract}，最后打印各原因的计数。
这一步不改 data/ 里的任何文件；通过的论文还要再判断「能不能形式化」、抽样试做，才分批并进待领池。"""
import argparse, gzip, json, re, sys, time, urllib.parse, urllib.request
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import harvest  # noqa: E402

DATA = Path(__file__).resolve().parents[1] / 'data'
API = 'https://export.arxiv.org/api/query?'
BATCH = 100

# 主分类 → 方向。不在这里的主分类一律不收（实验/工程/观测物理等直接挡在门外；AI/经济/量子等交叉分类由第二道 AI 筛掉非纯定理的论文）。
KEEP = {
    'cs.LG': 'ai', 'stat.ML': 'ai', 'cs.AI': 'ai',
    'cs.GT': 'econ', 'econ.TH': 'econ', 'q-fin.MF': 'econ', 'q-fin.PR': 'econ',
    'math.OC': 'econ', 'cs.SY': 'econ', 'eess.SY': 'econ',
    'quant-ph': 'code', 'cs.IT': 'code', 'math.IT': 'code',
    'cs.CR': 'seq',
    'math.CO': 'graph', 'cs.DM': 'graph',
    'math.NT': 'nt', 'math.AC': 'nt', 'math.RA': 'nt', 'math.GR': 'nt',
    'math.AG': 'nt', 'math.RT': 'nt', 'math.KT': 'nt', 'cs.SC': 'nt',
    'cs.CC': 'alg', 'cs.DS': 'alg', 'cs.CG': 'alg', 'cs.FL': 'alg',
    'cs.LO': 'alg', 'cs.PL': 'alg', 'cs.DC': 'alg', 'cs.NI': 'alg', 'cs.AR': 'alg',
    'math.LO': 'other', 'math.PR': 'other', 'math.CA': 'other', 'math.FA': 'other', 'math.MG': 'other',
    'math.GN': 'other', 'math.GT': 'other', 'math.AT': 'other', 'math.CT': 'other', 'math.DS': 'other',
    'math.CV': 'other', 'math.AP': 'other', 'math.SP': 'other', 'math.OA': 'other', 'math.DG': 'other',
    'math.QA': 'other', 'math.SG': 'other', 'math.ST': 'other', 'math.GM': 'other', 'math.NA': 'other',
    'cs.NA': 'other', 'stat.TH': 'other', 'math-ph': 'other', 'math.MP': 'other', 'eess.SP': 'other',
}
SEQ = r'sequence|boolean|bent|nonlinear|differential|apn|cipher|crypt|correlation|walsh|s-box|zcz|complementary|ambiguity'
CODE = r'\bcodes?\b|coding|mds|reed|cyclic|self-dual|lcd|hull|decod|weight distribution|locally repairable|lrc|polariz|stabilizer|error.?correct'


def base(pid):
    """去掉版本号和旧编号里的子类（math.CO/0207208v2 → math/0207208），和 ci.norm_id 一致。"""
    pid = re.sub(r'v\d+$', '', str(pid).strip())
    return re.sub(r'^([a-z-]+)\.[A-Z]{2}/', r'\1/', pid)


def topic(primary, title):
    t = KEEP.get(primary)
    low = (title or '').lower()
    if primary in ('cs.IT', 'math.IT', 'cs.CR', 'eess.SP'):   # 信息论、密码学、信号处理按标题细分子方向
        return 'seq' if re.search(SEQ, low) and not re.search(CODE, low) else 'code' if re.search(CODE, low) else t
    return t


def has_latex(pid, timeout=30):
    """检查 arXiv e-print 是否有 LaTeX 源码（排除只有 PDF 的论文，审计台 AI 审核依赖 LaTeX 源码）。"""
    req = urllib.request.Request(f'https://arxiv.org/e-print/{pid}', headers={'User-Agent': 'paper-audit-desk-screen/1.0'})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        head = r.read(64)
    if head[:4] == b'%PDF':
        return False
    if head[:2] == b'\x1f\x8b':
        return True
    try:
        data = gzip.decompress(head)
        return data[:4] != b'%PDF'
    except OSError:
        return b'\\' in head or b'%' in head or len(head) > 0


def parse_feed(xml):
    """arXiv Atom 结果 → {编号: dict(primary, cats, title, year, abstract)}。"""
    out = {}
    for e in re.findall(r'<entry>(.*?)</entry>', xml, re.S):
        m = re.search(r'<id>https?://arxiv\.org/abs/([^<]+)</id>', e)
        if not m:
            continue
        txt = lambda tag: re.sub(r'\s+', ' ', (re.search(rf'<{tag}>(.*?)</{tag}>', e, re.S) or [None, ''])[1]).strip()
        out[base(m.group(1))] = dict(
            primary=(re.search(r'arxiv:primary_category[^>]*term="([^"]+)"', e) or [None, ''])[1],
            cats=re.findall(r'<category[^>]*term="([^"]+)"', e),
            title=txt('title'), year=int(txt('published')[:4]) if txt('published')[:4].isdigit() else None,
            abstract=txt('summary'))
    return out


def fetch_meta(ids, cache_path):
    cache = json.loads(Path(cache_path).read_text(encoding='utf-8')) if cache_path and Path(cache_path).exists() else {}
    todo = [i for i in ids if i not in cache]
    print(f'arXiv 元数据：缓存 {len(ids) - len(todo)} 篇，要取 {len(todo)} 篇', file=sys.stderr)
    for k in range(0, len(todo), BATCH):
        chunk = todo[k:k + BATCH]
        got = parse_feed(harvest.http(API + urllib.parse.urlencode({'id_list': ','.join(chunk), 'max_results': len(chunk)})))
        for i in chunk:
            cache[i] = got.get(i)   # None：arXiv 上没有这个编号
        if cache_path:
            Path(cache_path).write_text(json.dumps(cache, ensure_ascii=False), encoding='utf-8')
        print(f'  {min(k + BATCH, len(todo))}/{len(todo)}', file=sys.stderr)
        time.sleep(3)
    return cache


def known():
    s = set()
    for name in ('tasks.json', 'papers.json'):
        p = DATA / name
        if p.exists():
            s |= {base(x['id']) for x in json.loads(p.read_text(encoding='utf-8'))}
    p = DATA / 'lean.json'
    if p.exists():
        s |= {base(f['paper']) for f in json.loads(p.read_text(encoding='utf-8')).get('forms', {}).values()}
    return s


def decide(pid, meta, have, dm):
    """返回 (keep, reason)。reason 是固定的几种，方便计数。"""
    if pid in have:
        return False, '审计台已有'
    if meta is None:
        return False, 'arXiv 查不到'
    if meta['primary'] not in KEEP:
        return False, f'主分类不收：{meta["primary"] or "未知"}'
    if pid in dm:
        return False, 'DeepMind 已形式化'
    return True, '通过'


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('candidates')
    ap.add_argument('--out', default='screened.jsonl')
    ap.add_argument('--cache', default='arxiv_cache.json')
    ap.add_argument('--no-deepmind', action='store_true')
    ap.add_argument('--check-tex', action='store_true')
    a = ap.parse_args()

    rows, seen = [], set()
    for line in Path(a.candidates).read_text(encoding='utf-8').splitlines():
        if line.strip():
            c = json.loads(line)
            pid = base(c.get('arxiv') or c.get('id'))
            if pid not in seen:
                seen.add(pid)
                rows.append((pid, c))
    print(f'候选 {len(rows)} 篇（去重后）', file=sys.stderr)
    have = known()
    meta = fetch_meta([p for p, _ in rows if p not in have], a.cache)
    dm = set() if a.no_deepmind else {base(i) for i in harvest.deepmind()}

    reasons, rejected, topics = Counter(), Counter(), Counter()
    with open(a.out, 'w', encoding='utf-8') as f:
        for pid, c in rows:
            m = meta.get(pid)
            keep, reason = decide(pid, m, have, dm)
            if keep and a.check_tex:
                try:
                    if not has_latex(pid):
                        keep, reason = False, 'arXiv 只有 PDF，没有 LaTeX 源码'
                except Exception:  # noqa: BLE001
                    keep, reason = False, 'arXiv 源码检查失败'
            reasons[reason.split('：')[0]] += 1
            m = m or {}
            if reason.startswith('主分类不收'):
                rejected[m.get('primary') or '未知'] += 1
            t = topic(m.get('primary'), m.get('title') or c.get('title')) if keep else None
            topics[t] += keep
            c['screen'] = dict(keep=keep, reason=reason, primary=m.get('primary'), cats=m.get('cats'),
                               year=m.get('year'), topic=t, abstract=m.get('abstract'))
            f.write(json.dumps(dict(c, arxiv=pid), ensure_ascii=False) + '\n')
    print(json.dumps(dict(reasons=dict(reasons.most_common()), rejected_primary_top=dict(rejected.most_common(15)),
                          kept_by_topic={k: v for k, v in topics.items() if k}), ensure_ascii=False, indent=1))


if __name__ == '__main__':
    main()
