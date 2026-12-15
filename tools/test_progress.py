"""网页「我的进度」(data/progress.json) 的测试：判定和 desk.py mine 同一份，这里只核对翻译和汇总。
  python3 -m unittest tools/test_progress.py"""
import json, sys, unittest
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import ci  # noqa: E402
import desk  # noqa: E402
import lean_desk  # noqa: E402
from test_lean_desk import FORM, OK_REVIEW, FlowBase, review_body  # noqa: E402


def claim(cid, paper, form, user, status, **kw):
    return dict(id=cid, paper=paper, form=form, user=user, status=status, label='Theorem ' + cid[-1], **kw)


class ProgressTest(unittest.TestCase):
    def state(self):
        forms = {'A1': dict(id='A1', paper='2401.00001', user='Alice', issue=1),
                 'A2': dict(id='A2', paper='2401.00002', user='Alice', issue=2),
                 'A3': dict(id='A3', paper='2401.00003', user='desk-ai', issue=3)}
        claims = {
            'A1.claim_1': claim('A1.claim_1', '2401.00001', 'A1', 'Alice', 'pending'),
            'A1.claim_2': claim('A1.claim_2', '2401.00001', 'A1', 'Alice', 'disputed',
                                reviews=[dict(verdict='problem', note='量词顺序反了')]),
            'A1.claim_3': claim('A1.claim_3', '2401.00001', 'A1', 'Alice', 'frozen'),
            'A1.claim_4': claim('A1.claim_4', '2401.00001', 'A1', 'Alice', 'retired'),
            'A2.claim_1': claim('A2.claim_1', '2401.00002', 'A2', 'Alice', 'proved'),
            'A2.claim_2': claim('A2.claim_2', '2401.00002', 'A2', 'Alice', 'frozen', open='缺 Mathlib 定理'),
            'A3.claim_1': claim('A3.claim_1', '2401.00003', 'A3', 'desk-ai', 'frozen'),
        }
        return dict(forms=forms, claims=claims)

    def test_rows_follow_mine_and_are_translated(self):
        leases = {'2401.00009': dict(status='claimed', user='alice', at='2026-12-14T00:00:00Z')}
        d = lean_desk.user_progress(self.state(), leases, {'2401.00001': '第一篇'}, [dict(user='alice', points=12.5)])
        self.assertEqual(d['stages'], lean_desk.PROGRESS_STAGES)
        self.assertEqual(set(d['users']), {'alice'}, 'desk-ai 不算参与者；大小写合并')
        me = d['users']['alice']
        self.assertEqual(me['points'], 12.5)
        rows = {r['id']: r for p in me['papers'] for r in p['rows']}
        self.assertNotIn('A1.claim_4', rows, '作废的不算')
        kinds = {k: r['k'] for k, r in rows.items()}
        self.assertEqual(kinds, {'A1.claim_1': 'pending', 'A1.claim_2': 'disputed', 'A1.claim_3': 'frozen',
                                 'A2.claim_1': 'proved', 'A2.claim_2': 'stuck'})
        claimed = next(p for p in me['papers'] if p['paper'] == '2401.00009')
        self.assertEqual((claimed['rows'], claimed['claimed'], claimed['act']), ([], '2026-12-14T00:00:00Z', True))   # 领了没交按篇算
        self.assertEqual((me['claimed'], me['act_papers']), (1, 2))
        self.assertEqual(rows['A1.claim_2']['why'], '量词顺序反了')
        self.assertNotIn('why', rows['A2.claim_2'], '只给要你处理的带原因')
        # 汇总和 mine 的三组条数一致
        todo, waiting, done = desk.mine_rows(self.state(), leases, 'alice')
        live = lambda rows: [r for r in rows if r['status'] not in lean_desk.PROGRESS_SKIP + ('claimed', 'incomplete')]
        self.assertEqual((me['todo'], me['wait'], me['done']), (len(live(todo)), len(live(waiting)), len(live(done))))
        # 有要处理的论文排前面；每篇各阶段条数加起来等于条数
        self.assertEqual([p['paper'] for p in me['papers']], ['2401.00009', '2401.00001', '2401.00002'])
        for p in me['papers']:
            self.assertEqual(sum(p['stages']), len(p['rows']))
        first = next(p for p in me['papers'] if p['paper'] == '2401.00001')
        self.assertEqual(first['title'], '第一篇')
        self.assertEqual((first['todo'], first['wait'], first['done']), (2, 1, 0))
        self.assertEqual(first['stages'], [0, 2, 1, 0, 0])

    def test_bad_user_is_skipped_not_fatal(self):
        s = self.state()
        s['claims']['A2.claim_9'] = claim('A2.claim_9', '2401.00002', 'A2', 'Carol', 'disputed', reviews=None)
        d = lean_desk.user_progress(s, {}, {}, [])
        self.assertIn('alice', d['users'])
        self.assertNotIn('carol', d['users'])

    def test_superseded_disputes_are_left_out(self):
        s = dict(forms={'A1': dict(id='A1', paper='p', user='bob', issue=1), 'A2': dict(id='A2', paper='p', user='bob', issue=2)},
                 claims={'A1.claim_1': claim('A1.claim_1', 'p', 'A1', 'bob', 'disputed'),
                         'A2.claim_1': claim('A2.claim_1', 'p', 'A2', 'bob', 'pending')})
        me = lean_desk.user_progress(s, {}, {}, [])['users']['bob']
        self.assertEqual([r['id'] for p in me['papers'] for r in p['rows']], ['A2.claim_1'])
        self.assertEqual((me['todo'], me['wait'], me['done']), (0, 1, 0))

    def test_every_kind_is_explained(self):
        for k, (stage, tone, say) in lean_desk.PROGRESS_KINDS.items():
            self.assertIn(tone, ('todo', 'wait', 'good', 'problem', 'minor', 'neutral'), k)
            self.assertTrue(0 <= stage < len(lean_desk.PROGRESS_STAGES) and say, k)
        # mine 实际会给出的 (状态, 分组) 组合都有自己的翻译，不会落进兜底的「已结束」
        combos = {'todo': ['disputed', 'frozen', 'misformal_suspected'],
                  'waiting': ['pending', 'appealing', 'stuck', 'proved', 'refuted', 'confirmed'],
                  'done': ['proved', 'published', 'confirmed']}
        for bucket, sts in combos.items():
            for st in sts:
                k = lean_desk.progress_kind(dict(status=st, severity='实质性'), bucket)
                self.assertTrue(k in lean_desk.PROGRESS_KINDS and k != 'done', (st, bucket, k))
        self.assertEqual(lean_desk.progress_kind(dict(status='published', severity='笔误'), 'done'), 'published_minor')
        self.assertEqual(lean_desk.PROGRESS_KINDS['published_minor'][1], 'minor', '笔误和轻微不计入问题，不能标成 problem')
        for k, (_, tone, say) in lean_desk.PROGRESS_KINDS.items():
            if k.startswith('published'):
                self.assertIn('尚未人工核实', say)   # AUDIT_STANDARD：L2 要注明没经过人工核实
        self.assertEqual(lean_desk.progress_kind(dict(status='refuted'), 'waiting'), 'refuted_wait')
        self.assertEqual(lean_desk.progress_kind(dict(status='confirmed', message='有人提了异议，已撤下公示'), 'waiting'), 'reported')
        self.assertEqual(lean_desk.progress_kind(dict(status='published', severity='实质性'), 'done'), 'published')


class ProgressFlowTest(FlowBase):
    def test_sync_writes_progress(self):
        self.act('formalise 2401.00001', FORM, 'alice', 1)
        d = ci.load('progress.json', {})
        self.assertEqual(d['users']['alice']['papers'][0]['paper'], '2401.00001')
        self.assertTrue(all(r['k'] == 'pending' for r in d['users']['alice']['papers'][0]['rows']))
        self.act('review A1', review_body(claim_1=OK_REVIEW, claim_2=OK_REVIEW), 'desk-ai', 2)
        rows = ci.load('progress.json', {})['users']['alice']['papers'][0]['rows']
        self.assertTrue(rows and all(r['k'] != 'pending' for r in rows), json.dumps(rows, ensure_ascii=False))


if __name__ == '__main__':
    unittest.main()


class DutiesAndOwners(unittest.TestCase):
    """交一份审一份：派给我的复核进「我的进度」，命题列表能看到这条现在等谁。"""

    def setUp(self):
        p = mock.patch.object(lean_desk, 'PEER_CUTOFF', '2000-01-01T00:00:00Z')   # 往前拨的时间不落进清仓批次
        p.start()
        self.addCleanup(p.stop)

    def state(self):
        now = ci.now()
        forms = {'A1': dict(id='A1', paper='2401.00001', user='Alice', issue=1, at=now),
                 'A2': dict(id='A2', paper='2401.00002', user='Carl', issue=2, at=now),
                 'A2s1': dict(id='A2s1', paper='2401.00002', user='Bob', issue=5, second_of='A2.claim_1', at=now)}
        claims = {
            'A1.claim_1': claim('A1.claim_1', '2401.00001', 'A1', 'Alice', 'pending'),
            'A1.claim_2': claim('A1.claim_2', '2401.00001', 'A1', 'Alice', 'pending'),
            'A1.claim_3': claim('A1.claim_3', '2401.00001', 'A1', 'Alice', 'frozen'),
            'A2.claim_1': claim('A2.claim_1', '2401.00002', 'A2', 'Carl', 'pending', equiv=[]),
            'A2s1.claim_1': dict(id='A2s1.claim_1', paper='2401.00002', form='A2s1', user='Bob', status='second', equiv=[]),
        }
        return dict(forms=forms, claims=claims), {'A1.claim_1': dict(user='Bob', at=now, paper='2401.00001', issue=9)}

    def test_duties_listed_for_reviewer_and_owners_say_who(self):
        s, duties = self.state()
        d = lean_desk.user_progress(s, {}, {'2401.00001': '第一篇'}, [], duties)
        bob = d['users']['bob']   # 自己没交过形式化，也要出现：手里有复核
        self.assertEqual([(r['id'], r['k']) for r in bob['duties']], [('A1.claim_1', 'duty'), ('A2s1.claim_1', 'peer_equiv')])
        self.assertEqual(bob['duties'][0]['title'], '第一篇')
        self.assertEqual(bob['duties'][0]['label'], 'Theorem 1')
        self.assertIn('second A1.claim_1', bob['duties'][0]['next'])
        self.assertEqual(bob['papers'], [])
        o = lean_desk.claim_owners(s, duties)['owners']
        self.assertEqual(o['A1.claim_1'], ['Bob', 'duty'])
        self.assertEqual(o['A1.claim_2'], ['', 'review'])       # 还没派出去
        self.assertIn('等派人', lean_desk.OWNER_SAYS['review'])
        self.assertEqual(o['A1.claim_3'], ['Alice', 'solve'])   # 冻结了，等形式化者证明
        self.assertEqual(o['A2.claim_1'], ['Bob', 'equiv'])     # 交了第二版，等他证等价
        self.assertNotIn('A2s1.claim_1', o)
        self.assertEqual(d['users']['alice']['duties'], [])
        s['forms']['A2s1']['at'] = '2026-01-01T00:00:00Z'      # 宽限期过了：轮到审计台 AI 裁判
        self.assertEqual(lean_desk.claim_owners(s, duties)['owners']['A2.claim_1'], ['desk-ai', 'differ'])
        s['claims']['A2.claim_1']['differ'] = dict(outcome='unclear')   # 裁判判完停住：不说 AI 在判
        self.assertNotIn('A2.claim_1', lean_desk.claim_owners(s, duties)['owners'])
        s['forms']['A1']['at'] = '2026-01-01T00:00:00Z'        # 24 小时到了，但 Bob 还在写：整份先不审，不再派人
        o = lean_desk.claim_owners(s, duties)['owners']
        self.assertEqual((o['A1.claim_1'], o['A1.claim_2']), (['Bob', 'duty'], ['desk-ai', 'held']))
        o = lean_desk.claim_owners(s, {})['owners']             # Bob 的租期过了：AI 兜底审核
        self.assertEqual((o['A1.claim_1'], o['A1.claim_2']), (['desk-ai', 'fallback'], ['desk-ai', 'fallback']))

    def test_appeal_on_disputed_claim_is_desk_ai(self):
        s, duties = self.state()
        s['claims']['A1.claim_2'].update(status='disputed', appeal=dict(status='open', issue=7))
        self.assertEqual(lean_desk.claim_owners(s, duties)['owners']['A1.claim_2'], ['desk-ai', 'appeal'])

    def test_proved_claim_not_in_the_duty_pool_has_no_owner(self):
        """排程不会派的（还带 disputed 的旧提交上证明成立的）不能显示「等派人」。"""
        s, duties = self.state()
        s['forms']['A1']['package'] = True
        s['claims']['A1.claim_3']['status'] = 'proved'
        s['claims']['A1.claim_2']['status'] = 'disputed'
        self.assertNotIn('A1.claim_3', lean_desk.claim_owners(s, duties)['owners'])
