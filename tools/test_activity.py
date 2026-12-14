import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import activity  # noqa: E402


class AggregateTest(unittest.TestCase):
    def test_each_credit_lands_on_the_day_it_was_earned(self):
        issues = [{'number': 9, 'created_at': '2026-12-10T17:00:00Z'}]
        lean = {'claims': {
            'A1.claim_1': {'form': 'A1', 'user': 'a', 'status': 'refuted',
                           'reviews': [{'user': 'b', 'issue': 5, 'verdict': 'ok', 'at': '2026-12-09T17:00:00Z'}],
                           'result': {'user': 'b', 'issue': 6, 'at': '2026-12-10T02:00:00Z'},
                           'equiv': [{'other': 'A2.claim_1', 'user': 'c', 'issue': 9}]},
            'A2.claim_1': {'form': 'A2', 'user': 'c', 'status': 'pending', 'reviews': [],
                           'equiv': [{'other': 'A1.claim_1', 'user': 'c', 'issue': 9}]},
        }}
        credits = [
            {'user': 'a', 'kind': 'formalise', 'ref': 'A1', 'points': 5, 'source': 'desk'},       # 冻结：12-10 北京
            {'user': 'b', 'kind': 'review', 'ref': '#5', 'points': 4, 'source': 'desk'},          # 12-10
            {'user': 'b', 'kind': 'refute', 'ref': 'A1.claim_1', 'points': 20, 'source': 'desk'}, # 证伪通过 12-10
            {'user': 'c', 'kind': 'second', 'ref': 'A1.claim_1', 'points': 10, 'source': 'desk'}, # 等价 issue 12-11
            {'user': 'c', 'kind': 'equiv', 'ref': '#9', 'points': 2, 'source': 'desk'},
            {'user': 'a', 'paper': 'p', 'kind': 'formalise', 'points': 5, 'source': 'AI4math'},
            {'user': 'a', 'paper': 'p', 'kind': 'prove', 'count': 2, 'points': 2, 'source': 'AI4math'},
            {'user': 'a', 'paper': 'q', 'kind': 'formalise', 'points': 5, 'source': 'AI4math'},  # 没记录：录入那天
        ]
        got = activity.aggregate(issues, lean, credits)
        self.assertEqual(got, {
            'a': {'2026-12-10': 5},   # AI4math 导入的三行不进热力图
            'b': {'2026-12-10': 24},
            'c': {'2026-12-11': 12},
        })
        # 全年合计等于按审计台流程得的总分
        self.assertEqual(sum(sum(d.values()) for d in got.values()), sum(c['points'] for c in credits if c['source'] == 'desk'))

    def test_missing_equiv_issues_skips_at_and_cached(self):
        lean = {'claims': {
            'A1.claim_1': {'equiv': [
                {'other': 'A2.claim_1', 'issue': 10, 'at': '2026-12-13 01:00'},
                {'other': 'A3.claim_1', 'issue': 11},
                {'other': 'A4.claim_1', 'issue': 12},
            ]},
        }}
        self.assertEqual(activity.missing_equiv_issues(lean, {'11': '2026-12-11T00:00:00Z'}), [12])
        self.assertEqual(activity.missing_equiv_issues(lean, {'11': '2026-12-11T00:00:00Z', '12': '2026-12-12T00:00:00Z'}), [])

    def test_aggregate_accepts_cached_issue_date_dict(self):
        lean = {'claims': {
            'A1.claim_1': {'form': 'A1', 'user': 'a', 'status': 'refuted',
                           'reviews': [], 'result': {'at': '2026-12-10T02:00:00Z'},
                           'equiv': [{'other': 'A2.claim_1', 'user': 'c', 'issue': 9}]},
            'A2.claim_1': {'form': 'A2', 'user': 'c', 'status': 'pending', 'reviews': [],
                           'equiv': [{'other': 'A1.claim_1', 'user': 'c', 'issue': 9}]},
        }}
        credits = [{'user': 'c', 'kind': 'equiv', 'ref': '#9', 'points': 2, 'source': 'desk'}]
        self.assertEqual(activity.aggregate({'9': '2026-12-10T17:00:00Z'}, lean, credits), {'c': {'2026-12-11': 2}})

    def test_main_uses_cached_issue_dates_without_network_calls(self):
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            (d / 'lean.json').write_text(json.dumps({'claims': {
                'A1.claim_1': {'form': 'A1', 'user': 'a', 'status': 'refuted',
                               'reviews': [], 'result': {'at': '2026-12-10T02:00:00Z'},
                               'equiv': [{'other': 'A2.claim_1', 'user': 'c', 'issue': 9}]},
                'A2.claim_1': {'form': 'A2', 'user': 'c', 'status': 'pending', 'reviews': [],
                               'equiv': [{'other': 'A1.claim_1', 'user': 'c', 'issue': 9}]},
            }}), encoding='utf-8')
            (d / 'lean_credits.json').write_text(json.dumps([
                {'user': 'c', 'kind': 'equiv', 'ref': '#9', 'points': 2, 'source': 'desk'},
            ]), encoding='utf-8')
            (d / 'activity.json').write_text(json.dumps({
                'updated': '2026-12-10 12:00',
                'users': {'c': {'2026-12-11': 2}},
                'issue_dates': {'9': '2026-12-10T17:00:00Z'},
            }), encoding='utf-8')
            with mock.patch.object(activity, 'DATA', d), \
                 mock.patch.object(activity, 'fetch_issue_dates', side_effect=AssertionError('should not fetch')):
                self.assertEqual(activity.main(), 0)


if __name__ == '__main__':
    unittest.main()
