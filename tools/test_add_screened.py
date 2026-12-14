"""add_screened.py 的测试：用假的 Mathlib 目录，不联网、不动 git。
  python3 -m unittest tools/test_add_screened.py"""
import json, sys, tempfile, unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import add_screened  # noqa: E402
import ci  # noqa: E402

LEAN = '''namespace SimpleGraph
noncomputable def chromaticNumber (G : SimpleGraph V) : ℕ∞ := sorry
theorem foo : True := trivial
end SimpleGraph
@[simp] protected lemma Nat.bar : True := trivial
example : Nat.Prime 2 := by decide
'''


def row(pid, topic='graph', keep=True, cites=10):
    return dict(arxiv=pid, title=f'paper {pid}', citations=cites,
                screen=dict(keep=keep, reason='通过', primary='math.CO', topic=topic, year=2020, abstract='abs'))


def judge(pid, ok=True, names=('SimpleGraph.chromaticNumber',), spotlight=''):
    d = dict(arxiv=pid, formalisable=ok, mathlib=list(names), claim='主要结论', why='理由')
    if spotlight:
        d['spotlight'] = spotlight
    return d


class AddScreened(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        (root / 'data').mkdir()
        (root / 'ml' / 'Mathlib').mkdir(parents=True)
        (root / 'ml' / 'Mathlib' / 'A.lean').write_text(LEAN, encoding='utf-8')
        mock.patch.object(ci, 'DATA', root / 'data').start()
        ci.save('tasks.json', [dict(id='2001.00001', topic='graph')])
        ci.save('overview.json', dict(open_tasks=1))
        ci.save('directions.json', [dict(id='graph', open=1), dict(id='nt', open=0)])
        self.root = root

    def tearDown(self):
        mock.patch.stopall()
        self.tmp.cleanup()

    def jsonl(self, name, rows, extra=''):
        p = self.root / name
        p.write_text(''.join(json.dumps(r, ensure_ascii=False) + '\n' for r in rows) + extra, encoding='utf-8')
        return str(p)

    def test_mathlib_index(self):
        names = add_screened.mathlib_names(self.root / 'ml' / 'Mathlib')
        for n in ('SimpleGraph.chromaticNumber', 'SimpleGraph.foo', 'Nat.bar', 'Nat.Prime', 'SimpleGraph'):
            self.assertIn(n, names)
        self.assertNotIn('SimpleGraph.LCDCode', names)

    def test_mathlib_index_closes_bare_end_namespaces(self):
        path = self.root / 'ml' / 'Mathlib' / 'bare_end.lean'
        path.write_text('''namespace First\ndef one : True := trivial\nend\nnamespace Second\ndef two : True := trivial\nend\nnamespace Third\nsection Local\ndef three : True := trivial\nend\ndef four : True := trivial\nend\n''', encoding='utf-8')
        names = add_screened.mathlib_names(self.root / 'ml' / 'Mathlib')
        self.assertIn('First.one', names)
        self.assertIn('Second.two', names)
        self.assertIn('Third.three', names)
        self.assertIn('Third.four', names)
        self.assertNotIn('First.Second.two', names)

    def test_add_checks_and_limits(self):
        sc = self.jsonl('screened.jsonl', [row('2101.00001', cites=5), row('2101.00002', cites=50), row('2101.00003'),
                                           row('2101.00004', keep=False), row('2001.00001'), row('2101.00005', topic='nt'),
                                           row('2101.00006'), row('math/0207208')])
        jd = self.jsonl('judgements.jsonl', [
            judge('2101.00001'), judge('2101.00002', spotlight='姚期智'),
            judge('2101.00003', names=['SimpleGraph.chromaticNumber', 'SimpleGraph.LCDCode']),   # 编的名字
            judge('2101.00004'), judge('2001.00001'), judge('2101.00005', ok=False), judge('9999.99999'),
            judge('2101.00001'), judge('math/0207208'), dict(arxiv='2101.00006', formalisable=True, mathlib=[], claim='x', why='y')],
            extra='not json\n')
        add_screened.add(SimpleNamespace(screened=sc, judgements=jd, limit=1, mathlib=str(self.root / 'ml' / 'Mathlib'),
                                         by='scout', pr=False))
        tasks = ci.load('tasks.json', [])
        self.assertEqual([t['id'] for t in tasks], ['2001.00001', '2101.00002'])   # 只取引用最高的 1 篇
        t = tasks[1]
        self.assertEqual((t['source'], t['added_by'], t['field'], t['topic']), ('screened', 'scout', 'math.CO', 'graph'))
        self.assertEqual(t['spotlight'], '姚期智')
        self.assertEqual(t['lean_ready']['mathlib'], ['SimpleGraph.chromaticNumber'])
        self.assertEqual(ci.load('overview.json', {})['open_tasks'], 2)
        self.assertEqual(ci.load('directions.json', [])[0]['open'], 2)
        s = json.loads((self.root / 'add_report.json').read_text(encoding='utf-8'))['summary']
        self.assertEqual((s['passed'], s['added'], s['left_for_next_batch']), (3, 1, 2))   # 旧编号 math/0207208 也收
        r = s['reasons']
        self.assertEqual((r['Mathlib 里查不到'], r['没通过第一道筛选'], r['审计台已有'], r['判断为写不出'],
                          r['不在筛选结果里'], r['重复'], r['mathlib 字段不合格'], r['不是 JSON']), (1, 1, 1, 1, 1, 1, 1, 1))

    def test_todo_priority_and_skips_judged(self):
        sc = self.jsonl('screened.jsonl', [row('2101.00001', topic='nt', cites=999), row('2101.00002', cites=1),
                                           row('2101.00003', cites=9), row('2001.00001'), row('2101.00004', keep=False),
                                           row('math/0207208', cites=10**6), row('2101.00007', topic='econ', cites=2),
                                           row('2101.00008', topic='ai', cites=1)])
        jd = self.jsonl('judgements.jsonl', [judge('2101.00003')])
        out = self.root / 'todo.jsonl'
        add_screened.todo(SimpleNamespace(screened=sc, judged=jd, out=str(out), limit=10))
        got = [json.loads(l) for l in out.read_text(encoding='utf-8').splitlines()]
        self.assertEqual([g['arxiv'] for g in got],
                         ['2101.00008', '2101.00007', 'math/0207208', '2101.00002', '2101.00001'])   # AI/经济优先于图论和数论；判断过的、已有的不再列
        self.assertEqual(set(got[0]), {'arxiv', 'title', 'primary', 'abstract'})


if __name__ == '__main__':
    unittest.main()
