"""screen.py 的测试：不联网。
  python3 -m unittest tools/test_screen.py"""
import sys, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import screen  # noqa: E402

FEED = '''<feed><entry><id>http://arxiv.org/abs/1911.08265v2</id><published>2019-11-19T00:00:00Z</published>
<title>Mastering Atari, Go, chess and shogi
 by planning with a learned model</title><summary> We present MuZero. </summary>
<arxiv:primary_category xmlns:arxiv="http://arxiv.org/schemas/atom" term="cs.CV" scheme="x"/>
<category term="cs.CV" scheme="x"/><category term="cs.AI" scheme="x"/></entry>
<entry><id>http://arxiv.org/abs/1705.00770v1</id><published>2017-05-02T00:00:00Z</published>
<title>LCD codes over finite fields</title><summary>x</summary>
<arxiv:primary_category xmlns:arxiv="http://arxiv.org/schemas/atom" term="cs.IT" scheme="x"/>
<category term="cs.IT" scheme="x"/><category term="math.IT" scheme="x"/></entry></feed>'''


class Screen(unittest.TestCase):
    def test_parse_feed(self):
        m = screen.parse_feed(FEED)
        self.assertEqual(set(m), {'1911.08265', '1705.00770'})
        self.assertEqual(m['1911.08265']['primary'], 'cs.CV')
        self.assertEqual(m['1911.08265']['title'], 'Mastering Atari, Go, chess and shogi by planning with a learned model')
        self.assertEqual(m['1911.08265']['year'], 2019)
        self.assertEqual(m['1705.00770']['cats'], ['cs.IT', 'math.IT'])

    def test_decide(self):
        m = screen.parse_feed(FEED)
        self.assertEqual(screen.decide('1911.08265', m['1911.08265'], set(), set()), (False, '主分类不收：cs.CV'))
        self.assertEqual(screen.decide('1705.00770', m['1705.00770'], set(), set()), (True, '通过'))
        self.assertEqual(screen.decide('1705.00770', m['1705.00770'], {'1705.00770'}, set())[1], '审计台已有')
        self.assertEqual(screen.decide('1705.00770', m['1705.00770'], set(), {'1705.00770'})[1], 'DeepMind 已形式化')
        self.assertEqual(screen.decide('9999.99999', None, set(), set())[1], 'arXiv 查不到')

    def test_topic_by_category_not_title_keywords(self):
        self.assertEqual(screen.topic('math.CO', 'Mastering rings'), 'graph')   # 不再因为 ring 归到数论
        self.assertEqual(screen.topic('cs.IT', 'LCD codes over finite fields'), 'code')
        self.assertEqual(screen.topic('cs.IT', 'Boolean functions with low differential uniformity'), 'seq')
        self.assertEqual(screen.topic('cs.LG', 'On the Convergence of Adam and Beyond'), 'alg')
        self.assertEqual(screen.topic('econ.TH', 'Optimal Auction Design'), 'alg')
        self.assertEqual(screen.topic('quant-ph', 'Quantum error-correcting codes'), 'code')
        self.assertEqual(screen.topic('quant-ph', 'Elementary gates for quantum computation'), 'alg')
        self.assertEqual(screen.topic('eess.SY', 'Lyapunov stability of linear systems'), 'other')
        self.assertIsNone(screen.topic('cs.CV', 'anything'))


if __name__ == '__main__':
    unittest.main()
