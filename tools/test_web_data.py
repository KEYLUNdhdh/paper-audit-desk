import json
import tempfile
import unittest
from pathlib import Path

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
        for key in ('id', 'form', 'paper', 'user', 'label', 'plain', 'status'):
            self.assertEqual(out[key], CLAIM[key])

    def test_does_not_touch_source(self):
        before = json.dumps(CLAIM, sort_keys=True)
        web_data.slim_claim(CLAIM)
        self.assertEqual(json.dumps(CLAIM, sort_keys=True), before)

    def test_null_values_stay(self):
        out = web_data.slim_claim({'id': 'x', 'result': None, 'judge': None, 'attached': None})
        self.assertEqual(out, {'id': 'x', 'result': None, 'judge': None})

    def test_forms_kept_and_file_written(self):
        lean = {'forms': {'A1': {'id': 'A1', 'paper': 'p', 'skipped': [{'label': 'L', 'why': 'w'}]}},
                'claims': {'A1.claim_1': CLAIM}}
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 'lean.json'
            src.write_text(json.dumps(lean), encoding='utf-8')
            out = json.loads(web_data.render(src))
        self.assertEqual(out['forms'], lean['forms'])
        self.assertEqual(set(out['claims']), {'A1.claim_1'})


if __name__ == '__main__':
    unittest.main()
