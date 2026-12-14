"""新旧两种 arXiv 编号都要认：1807.06376 和 math/0207208（2007 年 4 月以前）。
  python3 -m unittest tools/test_arxiv_ids.py"""
import sys, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import ci  # noqa: E402
import harvest  # noqa: E402
import lean_desk  # noqa: E402
import screen  # noqa: E402


class ArxivIds(unittest.TestCase):
    def test_paper_id(self):
        self.assertEqual(ci.paper_id('claim 1807.06376'), '1807.06376')
        self.assertEqual(ci.paper_id('claim math/0207208'), 'math/0207208')
        self.assertEqual(ci.paper_id('add hep-th/9212084'), 'hep-th/9212084')
        self.assertEqual(ci.paper_id('claim math.CO/0207208'), 'math/0207208')   # 子类不算编号
        self.assertEqual(ci.paper_id('add https://arxiv.org/abs/math/0207208'), 'math/0207208')
        self.assertIsNone(ci.paper_id('claim 这篇'))

    def test_paper_id_accepts_versioned_pdf_links(self):
        self.assertEqual(ci.paper_id('add https://arxiv.org/abs/2501.01234v2?download=1'), '2501.01234')
        self.assertEqual(ci.paper_id('add https://arxiv.org/pdf/math/0207208v3.pdf#page=2'), 'math/0207208')
        self.assertEqual(ci.paper_id('claim https://arxiv.org/pdf/math.nt/0207208v3.PDF'), 'math/0207208')
        self.assertEqual(ci.paper_id('claim HEP-TH/9212084V2'), 'hep-th/9212084')
        self.assertIsNone(ci.paper_id('add 2501.01234v2extra'))
        self.assertIsNone(ci.paper_id('add 2501.012345'))

    def test_norm_id(self):
        self.assertEqual(ci.norm_id('math.CO/0207208v2'), 'math/0207208')
        self.assertEqual(ci.norm_id('1807.06376v3'), '1807.06376')
        self.assertEqual(screen.base('math.CO/0207208v2'), 'math/0207208')

    def test_formalise_title(self):
        self.assertEqual(lean_desk.parse_title('formalise math/0207208'), ('formalise', ('math/0207208',)))
        self.assertEqual(lean_desk.parse_title('formalise math.NT/0207208v1'), ('formalise', ('math/0207208',)))
        self.assertEqual(lean_desk.parse_title('formalise 1807.06376'), ('formalise', ('1807.06376',)))

    def test_deepmind_layout(self):
        self.assertEqual(ci.deepmind_path('math/0612500'), ('2006', 'math-0612500'))
        self.assertEqual(ci.deepmind_path('hep-th/9212084'), ('1990s', 'hep-th-9212084'))
        self.assertEqual(ci.deepmind_path('1807.06376'), ('2018', '1807.06376'))
        self.assertEqual(harvest.dm_id('math-0612500'), 'math/0612500')
        self.assertEqual(harvest.dm_id('hep-th-9212084'), 'hep-th/9212084')
        self.assertEqual(harvest.dm_id('1807.06376'), '1807.06376')


if __name__ == '__main__':
    unittest.main()
