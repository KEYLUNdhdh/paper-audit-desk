import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

import web_data


CLAIM = {
    'id': 'A1.claim_1', 'form': 'A1', 'paper': '2501.00001', 'user': 'u', 'label': 'Thm 1',
    'original': '论文原文很长', 'plain': '白话说明', 'status': 'proved',
    'reviews': [{'user': 'desk-ai', 'verdict': 'ok', 'issue': 3, 'at': 't', 'note': '长意见', 'readback': '复述'}],
    'judge': {'passed': True, 'version': {'corrected_in': 'v2'}, 'recompute': 'print(1)', 'reasons': ['r']},
    'result': {'kind': 'prove', 'user': 'u', 'issue': 4, 'at': 't', 'module': 'Sub.S4', 'agent': {'model': 'x'}},
    'differ': {'at': 't', 'verdicts': ['长']},
    'ai_equiv': [{'at': 't', 'errors': ['e']}],
    'attached': [{'name': 'a.lean.txt', 'agent': {}}],
    'reports': [{'status': 'open', 'issue': 9, 'auto': True}],
}


class SlimTest(unittest.TestCase):
    def test_drops_only_unused_text(self):
        out = web_data.slim_claim(CLAIM)
        self.assertNotIn('original', out)
        self.assertEqual(out['reviews'], [{'user': 'desk-ai', 'verdict': 'ok', 'issue': 3, 'at': 't'}])
        self.assertEqual(out['judge'], {'passed': True, 'version': {'corrected_in': 'v2'}})
        self.assertEqual(out['result'], {'kind': 'prove', 'user': 'u', 'issue': 4, 'at': 't', 'module': 'Sub.S4'})
        self.assertEqual(out['differ'], {'at': 't'})
        self.assertEqual(out['ai_equiv'], [{'at': 't'}])
        self.assertIs(out['attached'], True)
        self.assertEqual(out['reports'], CLAIM['reports'])
        self.assertNotIn('plain', out)   # 拆到 lean_text.json
        for key in ('id', 'form', 'paper', 'user', 'label', 'status'):
            self.assertEqual(out[key], CLAIM[key])

    def test_does_not_touch_source(self):
        before = json.dumps(CLAIM, sort_keys=True)
        web_data.slim_claim(CLAIM)
        self.assertEqual(json.dumps(CLAIM, sort_keys=True), before)

    def test_null_values_stay(self):
        out = web_data.slim_claim({'id': 'x', 'result': None, 'judge': None, 'attached': None})
        self.assertEqual(out, {'id': 'x', 'result': None, 'judge': None})

    def test_list_and_text_split(self):
        form = {'id': 'A1', 'paper': 'p', 'coverage': {'main': 'Thm 1'}, 'skipped': [{'label': 'L', 'why': 'w'}]}
        lean = {'forms': {'A1': form, 'A2': {'id': 'A2', 'paper': 'p', 'skipped': []}},
                'claims': {'A1.claim_1': CLAIM, 'A2.claim_1': {'id': 'A2.claim_1', 'plain': ''}}}
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 'lean.json'
            src.write_text(json.dumps(lean), encoding='utf-8')
            out = {k: json.loads(v) for k, v in web_data.render(src).items()}
            with mock.patch.object(web_data, 'SOURCE', src), redirect_stdout(io.StringIO()):
                self.assertEqual(web_data.main([d]), 0)
            self.assertEqual(sorted(p.name for p in Path(d).iterdir()), ['lean.json', 'lean_list.json', 'lean_text.json'])
        self.assertEqual(out['list']['forms']['A1'], {'id': 'A1', 'paper': 'p', 'coverage': {'main': 'Thm 1'}})
        self.assertEqual(set(out['list']['claims']), {'A1.claim_1', 'A2.claim_1'})
        # 文字只收有内容的；合回去就是 lean.json 里的原样。
        self.assertEqual(out['text'], {'forms': {'A1': form['skipped']}, 'claims': {'A1.claim_1': '白话说明'}})


if __name__ == '__main__':
    unittest.main()
