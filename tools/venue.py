"""给论文标「是否正式发表」，前端据此标出纯预印本。只发送 arXiv 编号。
  python3 tools/venue.py                  查一批并写回（本地用）
  python3 tools/venue.py --fetch F.json   只联网查，结果存到 F.json（CI 在推送重试循环外跑一次）
  python3 tools/venue.py --apply F.json   只把 F.json 写回最新的 data/，不联网（CI 在推送重试循环里跑）
  加 --all 全部重查。默认查：没查过的、30 天前查过仍是预印本的（之后可能发表）。每次最多 LIMIT 篇，没试过的优先。
写进 data/tasks.json、data/papers.json 的字段：
  venue          发表处（期刊/会议名，或 arXiv 上作者填的 journal_ref）；预印本没有这个字段
  preprint       True = 三个来源都没查到正式发表版本（前端标「未查到发表版本」）；False = 查到了
  venue_checked  查出结论的日期 YYYY-MM-DD
  venue_tried    最近一次没查出结论的日期；当天不再查，免得同一批失败的每轮重试
来源：OpenAlex（合并后的出版位置，source.type 为期刊/会议/丛书）、Semantic Scholar（venue、journal，含 DBLP 的会议信息）、
arXiv API（作者自填的 journal_ref、doi）。OpenAlex 常把会议版存成另一条，所以要 S2 补会议。
任一来源查到发表就算已发表；三边都查成功且都没有，才标纯预印本（宁可漏标，不误标）。取不到的不写，下次再查。只用标准库。"""
import json, os, re, sys, time, urllib.parse, urllib.request
import xml.etree.ElementTree as ET
from datetime import date, timedelta
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / 'data'
UA = {'User-Agent': 'paper-audit-desk-venue/1.0'}
RECHECK_DAYS = 30
LIMIT = 300  # 每次最多查这么多篇（几分钟内查完）；剩下的下次接着查
PUBLISHED_TYPES = {'journal', 'conference', 'book series', 'ebook platform'}
# 这些是预印本库或「还没发表」的说法，不算发表处
NOT_VENUE = re.compile(r'arxiv|ssrn|social science research network|research ?square|researchgate|preprint|zenodo|'
                       r'\bcorr\b|eprint|e-print|colloquium comput|\beccc\b|biorxiv|medrxiv|techrxiv|optimization online', re.I)
NOT_PUBLISHED = re.compile(r'submit|under review|in review|preparation|in progress|draft|preprint', re.I)
ARXIV_ID = re.compile(r'^(\d{4}\.\d{4,5}|[a-z][a-z.-]*(\.[A-Z]{2})?/\d{7})$')
ATOM = '{http://www.w3.org/2005/Atom}'
ARXIV_NS = '{http://arxiv.org/schemas/atom}'


def get(url, tries=4):
    for k in range(tries):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=60) as r:
                return r.read().decode()
        except Exception as e:  # noqa: BLE001  限流时退避重试
            code = getattr(e, 'code', None)
            if k == tries - 1 or (code and 400 <= code < 500 and code != 429):  # 4xx 是请求本身有问题，重试也一样
                print(f'放弃：{url[:80]}… {e}', file=sys.stderr)
                return None
            time.sleep(5 * (k + 1))


def arxiv_id(url):
    """从 arXiv 链接或 arXiv 的 DOI（10.48550/arXiv.<编号>）里取不带版本号的编号。"""
    m = (re.search(r'arxiv\.org/(?:abs|pdf)/(.+?)(?:v\d+)?(?:\.pdf)?/?$', url or '')
         or re.search(r'10\.48550/arxiv\.(.+?)(?:v\d+)?$', url or '', re.I))
    return m.group(1) if m else None


def journal_ref_venue(ref):
    """arXiv 的 journal_ref 是作者自填的；「已投稿」不算发表。"""
    ref = ' '.join((ref or '').split())
    if not ref or NOT_PUBLISHED.search(ref):
        return None
    return ref[:160]


def parse_arxiv(xml):
    """arXiv API 返回 → {编号: 发表处或 None}。"""
    out = {}
    for e in ET.fromstring(xml).iter(ATOM + 'entry'):
        pid = arxiv_id((e.findtext(ATOM + 'id') or '').strip())
        if not pid:
            continue
        ref = journal_ref_venue(e.findtext(ARXIV_NS + 'journal_ref'))
        doi = (e.findtext(ARXIV_NS + 'doi') or '').strip()
        out[pid] = ref or (f'DOI {doi}' if doi and not doi.lower().startswith('10.48550/') else None)
    return out


def parse_openalex(body):
    """OpenAlex works 返回 → {编号: 发表处或 None}（编号从条目里 arXiv 那一处位置的链接认出来）。"""
    out = {}
    for w in json.loads(body).get('results') or []:
        locs = w.get('locations') or []
        ids = {arxiv_id(l.get(k)) for l in locs for k in ('landing_page_url', 'doi')} | {arxiv_id(w.get('doi'))}
        ids -= {None}
        venue = next((s['display_name'] for l in locs for s in [l.get('source') or {}]
                      if s.get('type') in PUBLISHED_TYPES and s.get('display_name') and not NOT_VENUE.search(s['display_name'])), None)
        for pid in ids:
            out[pid] = out.get(pid) or venue
    return out


def parse_s2(row):
    """Semantic Scholar 一条 → 发表处或 None。只在 arXiv 上的论文 venue 是 arXiv.org、journal.name 是 ArXiv。"""
    pv = row.get('publicationVenue') or {}
    for name in (row.get('venue'), (row.get('journal') or {}).get('name'), pv.get('name')):
        name = ' '.join((name or '').split())
        if name and not NOT_VENUE.search(name):
            return name[:160]
    return None


def from_s2(ids, tries=5):
    out = {}
    for i in range(0, len(ids), 400):
        chunk = ids[i:i + 400]
        body = json.dumps({'ids': [f'ARXIV:{x}' for x in chunk]}).encode()
        for k in range(tries):
            try:
                req = urllib.request.Request('https://api.semanticscholar.org/graph/v1/paper/batch?fields=venue,journal,publicationVenue',
                                             data=body, headers={**UA, 'Content-Type': 'application/json'})
                with urllib.request.urlopen(req, timeout=60) as r:
                    rows = json.loads(r.read().decode())
                break
            except Exception as e:  # noqa: BLE001  限流时退避重试
                if k == tries - 1:
                    print(f'S2 放弃这一批：{e}', file=sys.stderr)
                    rows = None
                    break
                time.sleep(5 * (k + 1))
        for x, row in zip(chunk, rows or []):
            out[x] = parse_s2(row) if row else None  # S2 没收录也算这一边「没查到发表」
        time.sleep(2)
    return out


def from_arxiv(ids):
    out = {}
    for i in range(0, len(ids), 100):
        chunk = ids[i:i + 100]
        body = get('https://export.arxiv.org/api/query?' + urllib.parse.urlencode({'id_list': ','.join(chunk), 'max_results': len(chunk)}))
        if body:
            try:
                out.update(parse_arxiv(body))
            except ET.ParseError as e:
                print('arXiv 返回解析失败：', e, file=sys.stderr)
        time.sleep(3)  # arXiv API 要求请求间隔 3 秒
    return out


def from_openalex(ids):
    out, key = {}, os.environ.get('OPENALEX_API_KEY')
    for i in range(0, len(ids), 50):
        chunk = ids[i:i + 50]
        q = {'filter': 'doi:' + '|'.join(f'https://doi.org/10.48550/arxiv.{x}' for x in chunk),
             'select': 'locations', 'per_page': 200}
        if key:
            q['api_key'] = key
        body = get('https://api.openalex.org/works?' + urllib.parse.urlencode(q))
        if body:
            got = parse_openalex(body)
            out.update(got)
            for x in chunk:  # 查成功但 OpenAlex 没收录的，也算这一边「没查到发表」
                out.setdefault(x, None)
        time.sleep(1)
    return out


def decide(pid, *sources):
    """几个来源合起来 → (venue, preprint)；没法下结论返回 None。排在前面的来源，发表处名称优先用。"""
    venue = next((s[pid] for s in sources if s.get(pid)), None)
    if venue:
        return venue, False
    if all(pid in s for s in sources):
        return None, True
    return None


def due(row, today, everything):
    if not ARXIV_ID.match(row.get('id') or ''):
        return False
    if row.get('venue_tried') == today.isoformat():
        return False
    if everything or not row.get('venue_checked'):
        return True
    return row.get('preprint') is True and row['venue_checked'] <= (today - timedelta(days=RECHECK_DAYS)).isoformat()


def apply(rows, results, tried, today):
    """results: {编号: [venue, preprint]}；tried: 查了但没结论的编号。返回改了几条。"""
    n = 0
    for r in rows:
        got = results.get(r['id'])
        if got is None:
            if r['id'] in tried:
                r['venue_tried'] = today.isoformat()
                n += 1
            continue
        venue, pre = got
        r['preprint'], r['venue_checked'] = pre, today.isoformat()
        r.pop('venue_tried', None)
        if venue:
            r['venue'] = venue
        else:
            r.pop('venue', None)
        n += 1
    return n


def load():
    return {name: json.loads((DATA / name).read_text(encoding='utf-8')) for name in ('tasks.json', 'papers.json')}


def fetch(today, everything):
    rows = [r for rs in load().values() for r in rs if due(r, today, everything)]
    todo = [r['id'] for r in sorted(rows, key=lambda r: r.get('venue_tried') or '')][:LIMIT]  # 没试过的优先
    if not todo:
        return dict(results={}, tried=[], stats=dict(asked=0))
    ax, oa, s2 = from_arxiv(todo), from_openalex(todo), from_s2(todo)
    results = {pid: list(d) for pid in todo if (d := decide(pid, oa, s2, ax))}
    stats = dict(asked=len(todo), arxiv=len(ax), openalex=len(oa), s2=len(s2),
                 preprint=sum(1 for v in results.values() if v[1]), published=sum(1 for v in results.values() if not v[1]))
    return dict(results=results, tried=[x for x in todo if x not in results], stats=stats)


def write(got, today):
    written = {}
    for name, rows in load().items():
        written[name] = apply(rows, got['results'], set(got['tried']), today)
        if written[name]:
            (DATA / name).write_text(json.dumps(rows, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
    return written


def main(argv):
    today, everything = date.today(), '--all' in argv
    if '--apply' in argv:
        got = json.loads(Path(argv[argv.index('--apply') + 1]).read_text(encoding='utf-8'))
        print(json.dumps(dict(written=write(got, date.fromisoformat(got['date']))), ensure_ascii=False))
        return
    got = dict(fetch(today, everything), date=today.isoformat())
    if '--fetch' in argv:
        Path(argv[argv.index('--fetch') + 1]).write_text(json.dumps(got, ensure_ascii=False), encoding='utf-8')
        print(json.dumps(got['stats'], ensure_ascii=False))
        return
    print(json.dumps(dict(got['stats'], written=write(got, today)), ensure_ascii=False))


if __name__ == '__main__':
    main(sys.argv[1:])
