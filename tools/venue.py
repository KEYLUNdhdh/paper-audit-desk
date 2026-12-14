"""给论文标「是否正式发表」，前端据此标出纯预印本。只发送 arXiv 编号。
  python3 tools/venue.py                  查一批并写回（本地用）
  python3 tools/venue.py --fetch F.json   只联网查，结果存到 F.json（CI 在推送重试循环外跑一次）
  python3 tools/venue.py --apply F.json   只把 F.json 写回最新的 data/，不联网（CI 在推送重试循环里跑）
  加 --all 全部重查。默认查：没查过的、30 天前查过仍是预印本的（之后可能发表）。每次最多 LIMIT 篇，没试过的优先。
写进 data/tasks.json、data/papers.json 的字段：
  venue          发表处（期刊/会议名，或 arXiv 上作者填的 journal_ref）；预印本、或只查到 DOI 时没有这个字段
  doi            正式发表版本的 DOI（不含 https://doi.org/），前端链过去；和 venue 取自同一个来源；查不到时没有这个字段
  accepted       True = arXiv 上作者写的是「To appear / Accepted / Forthcoming / In press」，前端标「已录用」而不是「已发表」
  venue_short    发表处简称（CVPR、AAAI、J. Amer. Math. Soc.），列表里显示；取不到时没有
  venue_year     正式发表的年份。只用可靠来源：DOI 在 Crossref 登记的出版年 > 名称里的年份（「2021 IEEE/CVF …」、journal_ref 的「(2017)」）。
                 不用 OpenAlex / S2 给的年份，它们常是 arXiv 首发年份。取不到时没有
  venue_v        字段格式版本；低于 VENUE_V 的已发表记录会重查一遍，补上新字段
  只查到非预印本 DOI、没有发表处名称时：preprint=False、只有 doi，前端只标「查到 DOI」，不说「已发表」。
  preprint       True = 三个来源都没查到正式发表版本（前端标「未查到发表版本」）；False = 查到了
  venue_checked  查出结论的日期 YYYY-MM-DD
  venue_tried    最近一次没查出结论的日期；当天不再查，免得同一批失败的每轮重试
来源：OpenAlex（合并后的出版位置，source.type 为期刊/会议/丛书）、Semantic Scholar（venue、journal，含 DBLP 的会议信息）、
arXiv API（作者自填的 journal_ref、doi）。OpenAlex 常把会议版存成另一条，所以要 S2 补会议。
任一来源查到发表就算已发表；三边都查成功且都没有，才标纯预印本（宁可漏标，不误标）。取不到的不写，下次再查。只用标准库。"""
import html, json, os, re, sys, time, urllib.parse, urllib.request
import xml.etree.ElementTree as ET
from datetime import date, timedelta
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / 'data'
UA = {'User-Agent': 'paper-audit-desk-venue/1.0'}
RECHECK_DAYS = 30
VENUE_V = 2  # 2：加了 doi、accepted、venue_short、venue_year
LIMIT = 300  # 每次最多查这么多篇（几分钟内查完）；剩下的下次接着查
PUBLISHED_TYPES = {'journal', 'conference', 'book series', 'ebook platform'}
# 这些是预印本库或「还没发表」的说法，不算发表处
NOT_VENUE = re.compile(r'arxiv|ssrn|social science research network|research ?square|researchgate|preprint|zenodo|'
                       r'\bcorr\b|eprint|e-print|colloquium comput|\beccc\b|biorxiv|medrxiv|techrxiv|optimization online', re.I)
NOT_PUBLISHED = re.compile(r'submit|under review|in review|preparation|in progress|draft|preprint', re.I)
ACCEPTED = re.compile(r'to appear|accepted|forthcoming|in press', re.I)
# 预印本库、数据仓储的 DOI：arXiv、Research Square、Zenodo、SSRN、bioRxiv/medRxiv、TechRxiv、Preprints.org、
# OSF 系（PsyArXiv、SocArXiv、EarthArXiv、engrXiv）、ChemRxiv、Authorea、ResearchGate、figshare、Qeios、Jxiv、ESSOAr（Wiley 前缀下）
PREPRINT_DOI = re.compile(r'^10\.(48550|21203|5281|2139|36227|20944|31219|31234|31235|31223|31224|26434|22541|13140|6084|32388|51094)/'
                          r'|^10\.1101/\d|^10\.1002/essoar\.', re.I)  # 10.1101 下只有 bioRxiv/medRxiv 是预印本（斜杠后是日期）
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
    # 查询参数和片段里也可能带有其他论文的链接，只查它们之前的部分。
    path = re.split(r'[?#]', (url or '').strip(), maxsplit=1)[0].rstrip('/')
    m = re.search(r'(?:arxiv\.org/(?:abs|pdf)/|10\.48550/arxiv\.)(\S+?)(?:v\d+)?(?:\.pdf)?$', path, re.I)
    if not m:
        return None
    # 和 desk.arxiv_id、ci.norm_id 同一口径：小写、去旧编号里的子类。
    return re.sub(r'^([a-z-]+)\.[a-z]{2}/', r'\1/', m.group(1).lower())


def clean_doi(doi):
    """去掉 https://doi.org/ 前缀；预印本库的 DOI 不算发表版本，返回 None。"""
    doi = ((doi or '').split() or [''])[0].rstrip('.,;')  # 作者自填的可能一次写了好几个，只取第一个
    doi = re.sub(r'^(https?://(dx\.)?doi\.org/|doi:)', '', doi, flags=re.I)
    return doi if doi.startswith('10.') and not PREPRINT_DOI.match(doi) else None


SHORT = re.compile(r'^[A-Z][A-Za-z0-9&+-]{1,11}$')
PUBLISHERS = {'IEEE', 'ACM', 'SIAM', 'AMS', 'EMS', 'LMS', 'AIP', 'APS', 'IOP', 'MDPI', 'USENIX', 'AAAS'}


def acronym(a):
    """像缩写的名字：至少两个大写字母；全大写的不超过 6 个字母（排除 ALGORITHMICA 这种整词大写）；不是出版商名。"""
    return (bool(SHORT.match(a or '')) and sum(c.isupper() for c in a) >= 2 and a.upper() not in PUBLISHERS
            and not (a.isupper() and len(a) > 6))


def short_name(venue, aliases=()):
    """简称：名称末尾括号里的缩写（「… (CVPR)」），否则别名里最长的缩写式名字（至少两个大写字母，如 AAAI、NeurIPS）。"""
    m = re.search(r'\(([A-Z][A-Za-z0-9&+-]{1,11})\)\s*$', venue or '')
    if m and acronym(m.group(1)):
        return m.group(1)
    codes = sorted((a for a in aliases or () if acronym(a)), key=len, reverse=True)  # 最长的：NeurIPS 不取旧名 NIPS
    return codes[0] if codes else None


def name_year(venue):
    """名称里写明的年份：journal_ref 的「(2017)」，或会议名开头的「2021 IEEE/CVF …」。"""
    m = re.findall(r'\(((?:19|20)\d\d)\)', venue or '') or re.findall(r'^((?:19|20)\d\d)\b', venue or '')
    return int(m[0]) if m else None  # 取第一个：「(2016) …; Erratum (2018)」是 2016


def pub(venue=None, doi=None, accepted=False, aliases=()):
    """一个来源查到的发表版本；两样都没有就是「没查到发表」，返回 None。"""
    doi = clean_doi(doi)
    if not (venue or doi):
        return None
    return dict(venue=venue, doi=doi, accepted=bool(venue and accepted),
                short=short_name(venue, aliases) if venue else None, year=name_year(venue))


def journal_ref_venue(ref):
    """arXiv 的 journal_ref 是作者自填的；「已投稿」不算发表。"""
    ref = ' '.join((ref or '').split())
    if not ref or NOT_PUBLISHED.search(ref):
        return None
    return ref[:160]


def parse_arxiv(xml):
    """arXiv API 返回 → {编号: pub() 或 None}。"""
    out = {}
    for e in ET.fromstring(xml).iter(ATOM + 'entry'):
        pid = arxiv_id((e.findtext(ATOM + 'id') or '').strip())
        if not pid:
            continue
        ref = journal_ref_venue(e.findtext(ARXIV_NS + 'journal_ref'))
        doi = (e.findtext(ARXIV_NS + 'doi') or '').strip()
        out[pid] = pub(ref, doi, accepted=bool(ref and ACCEPTED.search(ref)))
    return out


def parse_openalex(body):
    """OpenAlex works 返回 → {编号: pub() 或 None}（编号从条目里 arXiv 那一处位置的链接认出来）。"""
    out = {}
    for w in json.loads(body).get('results') or []:
        locs = w.get('locations') or []
        ids = {arxiv_id(l.get(k)) for l in locs for k in ('landing_page_url', 'doi')} | {arxiv_id(w.get('doi'))}
        ids -= {None}
        loc = next((l for l in locs for s in [l.get('source') or {}]
                    if s.get('type') in PUBLISHED_TYPES and s.get('display_name') and not NOT_VENUE.search(s['display_name'])), None)
        found = loc and pub(loc['source']['display_name'],
                            clean_doi(loc.get('doi')) or clean_doi(loc.get('landing_page_url')) or w.get('doi'))
        for pid in ids:
            out[pid] = out.get(pid) or found
    return out


def parse_s2(row):
    """Semantic Scholar 一条 → pub() 或 None。只在 arXiv 上的论文 venue 是 arXiv.org、journal.name 是 ArXiv。"""
    pv = row.get('publicationVenue') or {}
    names = [' '.join((n or '').split()) for n in (row.get('venue'), (row.get('journal') or {}).get('name'), pv.get('name'))]
    venue = next((n[:160] for n in names if n and not NOT_VENUE.search(n)), None)
    pv_name = ' '.join((pv.get('name') or '').split())
    aliases = (pv.get('alternate_names') or []) if venue and pv_name[:160] == venue else []  # 别名只配给它自己那个发表处
    return pub(venue, (row.get('externalIds') or {}).get('DOI'), aliases=aliases)


def from_s2(ids, tries=5):
    out = {}
    for i in range(0, len(ids), 400):
        chunk = ids[i:i + 400]
        body = json.dumps({'ids': [f'ARXIV:{x}' for x in chunk]}).encode()
        for k in range(tries):
            try:
                req = urllib.request.Request('https://api.semanticscholar.org/graph/v1/paper/batch?fields=venue,journal,publicationVenue,externalIds',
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
             'select': 'doi,locations', 'per_page': 200}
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
    """几个来源合起来 → dict(venue, preprint, doi, accepted, short, year)；没法下结论返回 None。
    发表处、DOI、简称、年份都取自同一个来源，免得名字是会议版、链接却是期刊版：先找发表处和 DOI 都有的，再找只有发表处的（不带 DOI），
    都没有才用只查到 DOI 的（前端只标「查到 DOI」）。来源按传入顺序优先。"""
    found = [s[pid] for s in sources if s.get(pid)]
    named = [f for f in found if f['venue']]
    if named:
        best = next((f for f in named if f['doi']), named[0])
        return dict(best, preprint=False)
    if found:
        return dict(venue=None, preprint=False, doi=found[0]['doi'], accepted=False, short=None, year=None)
    if all(pid in s for s in sources):
        return dict(venue=None, preprint=True, doi=None, accepted=False, short=None, year=None)
    return None


def crossref_year(w):
    """纸本出版年，没有就取最早登记的出版年；格式不对就当没有。"""
    for k in ('published-print', 'issued'):
        try:
            y = (w.get(k) or {}).get('date-parts')[0][0]
        except (TypeError, IndexError, AttributeError):
            continue
        if isinstance(y, int):
            return y
    return None


def parse_crossref(body):
    """Crossref 返回（批量 works 列表或单条 works/{doi}）→ {doi 小写: dict(year, short)}。"""
    msg = json.loads(body).get('message') or {}
    out = {}
    for w in msg.get('items') if 'items' in msg else [msg]:
        if not isinstance(w, dict) or not w.get('DOI'):
            continue
        short = next((html.unescape(t) for t in w.get('short-container-title') or [] if isinstance(t, str) and t), None)
        out[w['DOI'].lower()] = dict(year=crossref_year(w), short=short)
    return out


def from_crossref(dois):
    """按 DOI 批量查 Crossref（DOI 的登记处），补正式出版年份和期刊简称。取不到的就不补。
    带逗号的 DOI 会把批量 filter 拆坏（整批 400），单独查。"""
    out, plain = {}, [d for d in dois if ',' not in d]
    urls = ['https://api.crossref.org/works?' + urllib.parse.urlencode(
                {'filter': ','.join('doi:' + d for d in plain[i:i + 40]), 'rows': 100,
                 'select': 'DOI,issued,published-print,short-container-title'})
            for i in range(0, len(plain), 40)]
    urls += ['https://api.crossref.org/works/' + urllib.parse.quote(d, safe='') for d in dois if ',' in d]
    for url in urls:
        body = get(url)
        if body:
            try:
                out.update(parse_crossref(body))
            except (ValueError, TypeError, AttributeError) as e:
                print('Crossref 返回解析失败：', e, file=sys.stderr)
        time.sleep(1)
    return out


def enrich(results, cr):
    """用 Crossref 的结果补年份（优先于名称里的年份）和简称（名称里没有缩写时才用）。原地改 results。"""
    for r in results.values():
        got = cr.get((r.get('doi') or '').lower())
        if not got:
            continue
        if got['year']:
            r['year'] = got['year']
        if not r.get('short') and got['short'] and r.get('venue') and len(got['short']) < len(r['venue']):
            r['short'] = got['short']


def due(row, today, everything):
    if not ARXIV_ID.match(row.get('id') or ''):
        return False
    if row.get('venue_tried') == today.isoformat():
        return False
    if everything or not row.get('venue_checked'):
        return True
    if row.get('preprint') is False and (row.get('venue_v') or 1) < VENUE_V:  # 旧格式的已发表记录重查一遍，补新字段
        return True
    return row.get('preprint') is True and row['venue_checked'] <= (today - timedelta(days=RECHECK_DAYS)).isoformat()


FIELDS = (('venue', 'venue'), ('doi', 'doi'), ('accepted', 'accepted'), ('short', 'venue_short'), ('year', 'venue_year'))


def apply(rows, results, tried, today):
    """results: {编号: decide() 的 dict}；tried: 查了但没结论的编号。返回改了几条。"""
    n = 0
    for r in rows:
        got = results.get(r['id'])
        if got is None:
            if r['id'] in tried:
                r['venue_tried'] = today.isoformat()
                n += 1
            continue
        r['preprint'], r['venue_checked'], r['venue_v'] = got['preprint'], today.isoformat(), got.get('v', VENUE_V)
        if r['venue_v'] < VENUE_V:
            r['venue_tried'] = today.isoformat()  # 当天不再查
        else:
            r.pop('venue_tried', None)
        for k, field in FIELDS:
            if got.get(k):
                r[field] = got[k]
            else:
                r.pop(field, None)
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
    results = {pid: d for pid in todo if (d := decide(pid, oa, s2, ax))}
    cr = from_crossref(sorted({r['doi'] for r in results.values() if r.get('doi')}))
    enrich(results, cr)
    for r in results.values():  # 有 DOI 但 Crossref 没答上的，记旧版本号：明天再查一次补年份
        r['v'] = VENUE_V if not r.get('doi') or r['doi'].lower() in cr else 1
    stats = dict(asked=len(todo), arxiv=len(ax), openalex=len(oa), s2=len(s2), crossref=len(cr),
                 preprint=sum(1 for v in results.values() if v['preprint']), published=sum(1 for v in results.values() if not v['preprint']))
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
