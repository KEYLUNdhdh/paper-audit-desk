import subprocess, unittest

import issue_notes as N


class Fake:
    """假的 gh：记下调用，issue view 返回给定正文。"""
    def __init__(self, bodies=None, fail_view=()):
        self.bodies, self.fail_view, self.calls = dict(bodies or {}), set(fail_view), []

    def __call__(self, *args, input=None):
        self.calls.append((args, input))
        n = int(args[2])
        if args[:2] == ('issue', 'view'):
            if n in self.fail_view:
                return subprocess.CompletedProcess(args, 1, '', 'boom')
            return subprocess.CompletedProcess(args, 0, self.bodies.get(n, '') + '\n', '')
        if args[:2] == ('issue', 'edit'):
            self.bodies[n] = input
        return subprocess.CompletedProcess(args, 0, '', '')

    def kinds(self):
        return [a[:2] for a, _ in self.calls]


class TestIssueNotes(unittest.TestCase):
    def test_progress_goes_to_body_not_comments(self):
        gh = Fake({7: '原文说明'})
        notes = [dict(issue=7, text='第二版写好了', key='A7.claim_1'),
                 dict(issue=7, text='第二版证出等价', key='A7.claim_2'),
                 dict(issue=8, text='@bob 判 problem')]
        self.assertEqual(N.send(notes, run=gh), (1, 1))
        self.assertEqual(gh.kinds().count(('issue', 'comment')), 1)   # 只有要处理的那条发评论
        self.assertEqual(gh.kinds().count(('issue', 'edit')), 1)      # 同一个 issue 一轮只改一次
        body = gh.bodies[7]
        self.assertTrue(body.startswith('原文说明'))
        self.assertIn('- `A7.claim_1`：第二版写好了', body)
        self.assertIn('- `A7.claim_2`：第二版证出等价', body)

    def test_same_claim_keeps_latest_only(self):
        body = N.merge('正文', [('A1.claim_1', '没写出')])
        body = N.merge(body, [('A1.claim_1', '证出等价'), ('A1.claim_2', '换模型\n再试')])
        self.assertEqual(body.count('A1.claim_1'), 1)
        self.assertIn('- `A1.claim_1`：证出等价', body)
        self.assertIn('- `A1.claim_2`：换模型 再试', body)   # 换行压成一行
        self.assertEqual(body.count(N.START), 1)

    def test_block_sits_before_bot_result(self):
        """进度放在机器人结果段前面：desk.py status 取最后一个分隔之后的段，里面不能混进进度。"""
        orig = '说明' + N.BODY_SEP + '形式化通过 <!-- desk-result {"status": "ok"} -->'
        body = N.merge(orig, [('A1.claim_1', '证出等价')])
        tail = body.rsplit(N.BODY_SEP, 1)[1]
        self.assertNotIn('A1.claim_1', tail)
        self.assertIn('desk-result', tail)
        body = N.merge(body, [('A1.claim_2', 'x')])   # 再更新一次，位置不变
        self.assertNotIn('A1.claim_2', body.rsplit(N.BODY_SEP, 1)[1])

    def test_unreadable_or_too_long_body_is_skipped_not_commented(self):
        gh = Fake({2: 'x' * (N.LIMIT + 1)}, fail_view={1})
        notes = [dict(issue=1, text='a', key='A1.claim_1'), dict(issue=2, text='b', key='A2.claim_1')]
        self.assertEqual(N.send(notes, run=gh), (0, 0))
        self.assertNotIn(('issue', 'comment'), gh.kinds())
        self.assertNotIn(('issue', 'edit'), gh.kinds())


if __name__ == '__main__':
    unittest.main()
