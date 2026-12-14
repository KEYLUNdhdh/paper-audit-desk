import sys
import unittest
import urllib.error
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import trigger_desk_ai  # noqa: E402


class TriggerDeskAiTest(unittest.TestCase):
    def test_skips_when_idle_without_calling_api(self):
        calls = []

        def api(method, path, payload=None):
            calls.append((method, path, payload))
            return {}

        res = trigger_desk_ai.maybe_dispatch(
            'fast', token='tok', api=api,
            planner=lambda lane: {'lane': lane, 'total': 0, 'shards': 0},
        )
        self.assertEqual(res['action'], 'skip')
        self.assertEqual(res['reason'], 'idle')
        self.assertEqual(calls, [])

    def test_dispatches_when_no_other_pending_even_if_self_in_progress(self):
        calls = []

        def api(method, path, payload=None):
            calls.append((method, path, payload))
            if method == 'GET':
                return {'workflow_runs': [
                    {'id': 100, 'status': 'in_progress'},
                    {'id': 99, 'status': 'completed'},
                ]}
            return {}

        res = trigger_desk_ai.maybe_dispatch(
            'slow', repo='o/r', token='tok', ref='main', current_run_id='100',
            api=api, planner=lambda lane: {'lane': lane, 'total': 12, 'shards': 2},
        )
        self.assertEqual(res['action'], 'dispatched')
        self.assertEqual(len(calls), 2)
        self.assertEqual(calls[1][0], 'POST')
        self.assertIn('/actions/workflows/desk-ai-slow.yml/dispatches', calls[1][1])
        self.assertEqual(calls[1][2], {'ref': 'main'})

    def test_skips_when_another_run_is_already_pending(self):
        calls = []

        def api(method, path, payload=None):
            calls.append((method, path, payload))
            return {'workflow_runs': [
                {'id': 101, 'status': 'pending'},
                {'id': 100, 'status': 'in_progress'},
            ]}

        res = trigger_desk_ai.maybe_dispatch(
            'fast', repo='o/r', token='tok', current_run_id='100',
            api=api, planner=lambda lane: {'lane': lane, 'total': 5, 'shards': 2},
        )
        self.assertEqual(res['action'], 'skip')
        self.assertEqual(res['reason'], 'already_pending')
        self.assertEqual(res['pending_id'], 101)
        self.assertEqual(len(calls), 1)

    def test_ignores_current_run_id_and_handles_http_errors_gracefully(self):
        def api(method, path, payload=None):
            if method == 'GET':
                return {'workflow_runs': [{'id': 200, 'status': 'queued'}]}
            raise urllib.error.HTTPError(path, 403, 'Forbidden', {}, None)

        res = trigger_desk_ai.maybe_dispatch(
            'fast', repo='o/r', token='tok', current_run_id='200',
            api=api, planner=lambda lane: {'lane': lane, 'total': 3, 'shards': 1},
        )
        self.assertEqual(res['action'], 'error')
        self.assertEqual(res['reason'], 'http_403')


if __name__ == '__main__':
    unittest.main()
