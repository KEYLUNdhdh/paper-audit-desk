"""Lean 流程的测试。大部分把 Lean 编译换成假的；最后一个用本机的 Lean 4.36 真跑（没有 lake 时跳过）。
  python3 -m unittest tools/test_lean_desk.py"""
import json, os, re, shutil, subprocess, sys, tempfile, unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import ci  # noqa: E402
import lean_check  # noqa: E402
import lean_desk  # noqa: E402
os.environ['DESK_NO_ARXIV'] = '1'   # 测试不连 arXiv（子进程也继承）

FORM = '''```json
{"version": "v2", "claims": [{"name": "claim_1", "label": "Theorem 1", "original": "Every n > 1 has a prime factor."},
                              {"name": "claim_2", "label": "Lemma 2", "original": "n^2 < 10 for all n."}]}
```
```lean
import Mathlib

def claim_1 : Prop := ∀ n : ℕ, 1 < n → ∃ p, Nat.Prime p ∧ p ∣ n

def claim_2 : Prop := ∀ n : ℕ, n ^ 2 < 10
```'''
OK = {k: True for k in lean_desk.CHECKLIST}
OK_REVIEW = {'verdict': 'ok', 'checklist': OK, 'readback': '我从 Lean 读回：对每个自然数 n 都成立的那句话。'}


def review_body(**verdicts):
    return '```json\n' + json.dumps({'claims': verdicts}) + '\n```'


class FlowBase(unittest.TestCase):
    """临时目录里的空审计台：假的编译，act() 模拟一个 issue 事件。没有测试，给别的测试文件继承。
    PACKAGE=False：按审计包之前的规则交（不附证明也能冻结），测后面的流程；审计包本身见 test_package.py。"""
    PACKAGE = False
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        (root / 'data').mkdir()
        (root / 'lean').mkdir()
        self.patches = [mock.patch.object(ci, 'DATA', root / 'data'), mock.patch.object(ci, 'ROOT', root),
                        mock.patch.object(lean_check, 'LEAN', root / 'lean'),
                        mock.patch.object(lean_desk, 'PACKAGE', self.PACKAGE),
                        # 清仓截止时间挪到很早：测试里往前拨的时间不会碰巧落进清仓批次；测清仓的用例自己改回来
                        mock.patch.object(lean_desk, 'PEER_CUTOFF', '2000-01-01T00:00:00Z')]
        for p in self.patches:
            p.start()
        self.out = root / 'out'
        # 假的编译：形式化总是通过；证明按 self.ok 决定
        self.ok = True
        self.fake_form = mock.patch.object(lean_check, 'check_formalisation',
                                           lambda n, src, claims: dict(ok=True, fault=False, errors=[]))
        self.fake_sol = mock.patch.object(lean_check, 'check_solution',
                                          lambda n, goal, src, mods: dict(ok=self.ok, fault=False, errors=[] if self.ok else ['Type mismatch']))
        self.fake_batch = mock.patch.object(lean_check, 'check_batch_solution',
                                            lambda n, fid, src: dict(ok=self.ok, fault=False, errors=[] if self.ok else ['Type mismatch']))
        self.fake_form.start()
        self.fake_sol.start()
        self.fake_batch.start()

    def tearDown(self):
        mock.patch.stopall()
        self.tmp.cleanup()

    def act(self, title, body, user, number, cmd=None, comment=''):
        env = dict(ISSUE_TITLE=title, ISSUE_BODY=body, ISSUE_USER=user, ISSUE_NUMBER=str(number), COMMENT=comment)
        with mock.patch.dict(os.environ, env):
            kind, groups = lean_desk.parse_title(title)
            if kind == 'review' and not cmd:   # 审核只由审计台 AI 做：测试里直接按 AI 审核记录
                st = lean_desk.state()
                lines, touched, _ = lean_desk.review_claims(st, f'A{groups[0]}', json.loads(body[8:-4])['claims'], lean_desk.AI_USER, number)
                st['forms'][f'A{groups[0]}'].setdefault('coverage', dict(results=['Theorem 1', 'Lemma 2'], missing=[], at=ci.now()))
                ci.save(lean_desk.STATE, st)
                lean_desk.sync(st)
                return '\n'.join(lines)
            if cmd:
                getattr(lean_desk, cmd)()
            elif kind in ('formalise', 'prove', 'refute', 'solve', 'equiv', 'second'):
                lean_desk.check(self.out)
                lean_desk.record(self.out)
            else:
                getattr(lean_desk, kind)()
        return (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8')

    def claim(self, cid):
        return lean_desk.state()['claims'][cid]


class Flow(FlowBase):
    def test_full_flow_to_lean_confirmed(self):
        # Python 时期两人交叉一致的线索，和一条早期结果
        lead = lambda u, i: dict(paper='2501.00001', user=u, issue=i, status='accepted', confirmed=[dict(label='Lemma 2', severity='实质性')])
        ci.save('submissions.json', [lead('p', 1), lead('q', 2)])
        ci.save('findings.json', [dict(paper='2401.00009', title='early', source='ai4math')])
        lean_status = lambda: [x['lean']['status'] for x in ci.load('lean_queue.json', [])]
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.assertEqual(lean_status(), ['in_progress'])
        self.assertTrue((Path(self.tmp.name) / 'lean/Audit/A10.lean').exists())
        self.assertEqual(self.claim('A10.claim_2')['status'], 'pending')
        # 不能在冻结前证伪
        self.assertIn('还没冻结', self.act('refute A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'bob', 11))
        # 清单没勾全不算；勾全了冻结
        msg = self.act('review A10', review_body(claim_1=dict(OK_REVIEW, checklist=dict(OK, satisfiable=False)),
                                                 claim_2=dict(OK_REVIEW)), 'carol', 13)
        self.assertIn('没有全部勾上', msg)
        self.assertEqual((self.claim('A10.claim_1')['status'], self.claim('A10.claim_2')['status']), ('pending', 'frozen'))
        # 证伪失败不记录；成功则 refuted，但没有独立第二版之前不算 Lean 确认
        self.ok = False
        self.assertIn('没有通过 Lean 检查', self.act('refute A10.claim_2', '```lean\nimport Mathlib\n```', 'alice', 14))
        self.ok = True
        msg = self.act('refute A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'alice', 15)
        self.assertIn('不看这份 Lean', msg)
        self.assertIn('已经被证伪', self.act('refute A10.claim_2', '```lean\nimport Mathlib\n```', 'alice', 16))
        s = lean_desk.state()
        self.assertFalse(lean_desk.confirmed(self.claim('A10.claim_2'), s))
        # 全篇已覆盖且无待接力 open 命题：别人不能再形式化；同一份形式化里的两条不能证等价
        self.assertIn('已经由 `alice`', self.act('formalise 2501.00001', FORM, 'erin', 19))
        self.assertIn('同一份形式化', self.act('equiv A10.claim_2 A10.claim_1', '```lean\nimport Mathlib\n```', 'frank', 21))
        # 审计台 AI 盲写第二版并证明等价 → Lean 确认
        s = lean_desk.state()
        s['forms']['A10s2'] = dict(id='A10s2', paper='2501.00001', user=lean_desk.AI_USER, issue=10, version='v1', skipped=[], second_of='A10.claim_2')
        s['claims']['A10s2.claim_1'] = dict(id='A10s2.claim_1', form='A10s2', paper='2501.00001', user=lean_desk.AI_USER, label='Lemma 2',
                                            original='', plain='', status='second', reviews=[], reports=[], result=None,
                                            equiv=[dict(other='A10.claim_2', user=lean_desk.AI_USER, issue=10)])
        s['claims']['A10.claim_2']['equiv'].append(dict(other='A10s2.claim_1', user=lean_desk.AI_USER, issue=10))
        ci.save(lean_desk.STATE, s)
        self.assertTrue(lean_desk.confirmed(self.claim('A10.claim_2'), s))
        self.assertFalse(self.claim('A10.claim_2').get('checked'))
        msg = self.act('refute A10.claim_2', '', 'bob', 15, cmd='maintain', comment='/checked')
        self.assertIn('进入展示厅', msg)
        self.assertTrue(self.claim('A10.claim_2')['checked'])
        # 展示厅和线索状态都由本仓库的 Lean 流程生成，早期结果保留在后面
        self.assertEqual(lean_status(), ['lean_confirmed'])
        f = ci.load('findings.json', [])
        self.assertEqual([(x['paper'], x.get('source'), x.get('ref'), x.get('issue')) for x in f],
                         [('2501.00001', 'desk', 'A10.claim_2', 15), ('2401.00009', 'ai4math', None, None)])
        # 先记基础档：自动关卡还没定性，按笔误那档 5（/checked 之前）；审核、第二版、等价是审计台 AI 做的，不计分
        s = lean_desk.state()
        s['claims']['A10.claim_2'].pop('checked')
        self.assertEqual(sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(s)), [('alice', 'problem_misprint', 5)])
        # 维护者 /checked 过（或自动关卡判实质性且通过）：补到「找到问题」30（另一条没证，不算审完）
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state()))
        self.assertEqual(got, [('alice', 'problem', 30)])
        board = {b['user']: b for b in ci.load('leaderboard.json', [])}
        self.assertEqual(board['alice']['lean_points'], 30)
        # 知名度倍数：这篇论文的所有分都乘，可以是小数，结果四舍五入
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state(), lambda p: 3.3))
        self.assertEqual(got, [('alice', 'problem', 99)])
        # 判为笔误：5
        self.act('refute A10.claim_2', '', 'alice', 15, cmd='maintain', comment='/misprint')
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state()))
        self.assertIn(('alice', 'problem_misprint', 5), got)

    def test_relay_prove_and_refute_split_points_80_20(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('review A10', review_body(claim_1=OK_REVIEW, claim_2=OK_REVIEW), 'carol', 11)
        # bob 接力证明 alice 的主定理，并接力证伪 alice 的 Lemma 2
        self.assertIn('Lean 证明通过', self.act('prove A10.claim_1', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'bob', 12))
        self.assertIn('Lean 证伪通过', self.act('refute A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'bob', 13))
        s = lean_desk.state()
        s['forms']['A10']['coverage'] = dict(results=['Theorem 1', 'Lemma 2'], missing=[], main='Theorem 1', at=ci.now())
        s['forms']['A10s2'] = dict(id='A10s2', paper='2501.00001', user=lean_desk.AI_USER, issue=10, version='v1', skipped=[], second_of='A10.claim_2')
        s['claims']['A10s2.claim_1'] = dict(id='A10s2.claim_1', form='A10s2', paper='2501.00001', user=lean_desk.AI_USER, label='Lemma 2',
                                            original='', plain='', status='second', reviews=[], reports=[], result=None,
                                            equiv=[dict(other='A10.claim_2', user=lean_desk.AI_USER, issue=10)])
        s['claims']['A10.claim_2']['equiv'].append(dict(other='A10s2.claim_1', user=lean_desk.AI_USER, issue=10))
        s['claims']['A10.claim_2']['judge'] = dict(severity='实质性', passed=True, scale=3)   # 自动关卡判实质性并通过
        ci.save(lean_desk.STATE, s)
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state()))
        # 主定理 30 分和抓错 30 分：接力者 bob 拿 80%（24），原形式化者 alice 拿 20%（6）；全篇覆盖 20 分归 alice
        self.assertEqual(got, [('alice', 'audit', 20), ('alice', 'main', 6), ('alice', 'problem', 6),
                               ('bob', 'main', 24), ('bob', 'problem', 24)])
        # 维护者判为轻微：按笔误那档，也是 5
        msg = self.act('refute A10.claim_2', '', 'alice', 15, cmd='maintain', comment='/minor')
        self.assertIn('轻微', msg)
        self.assertEqual(lean_desk.state()['claims']['A10.claim_2']['severity'], '轻微')
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state()))
        self.assertIn(('alice', 'problem_misprint', 5), got)

    def test_relay_prove_and_refute_split_points_80_20(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('review A10', review_body(claim_1=OK_REVIEW, claim_2=OK_REVIEW), 'carol', 11)
        # bob 接力证明 alice 的主定理，并接力证伪 alice 的 Lemma 2
        self.assertIn('Lean 证明通过', self.act('prove A10.claim_1', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'bob', 12))
        self.assertIn('Lean 证伪通过', self.act('refute A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'bob', 13))
        s = lean_desk.state()
        s['forms']['A10']['coverage'] = dict(results=['Theorem 1', 'Lemma 2'], missing=[], main='Theorem 1', at=ci.now())
        s['forms']['A10s2'] = dict(id='A10s2', paper='2501.00001', user=lean_desk.AI_USER, issue=10, version='v1', skipped=[], second_of='A10.claim_2')
        s['claims']['A10s2.claim_1'] = dict(id='A10s2.claim_1', form='A10s2', paper='2501.00001', user=lean_desk.AI_USER, label='Lemma 2',
                                            original='', plain='', status='second', reviews=[], reports=[], result=None,
                                            equiv=[dict(other='A10.claim_2', user=lean_desk.AI_USER, issue=10)])
        s['claims']['A10.claim_2']['equiv'].append(dict(other='A10s2.claim_1', user=lean_desk.AI_USER, issue=10))
        s['claims']['A10.claim_2']['judge'] = dict(severity='实质性', passed=True, scale=3)   # 自动关卡判实质性并通过
        ci.save(lean_desk.STATE, s)
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state()))
        # 主定理 30 分和抓错 30 分：接力者 bob 拿 80%（24），原形式化者 alice 拿 20%（6）；全篇覆盖 20 分归 alice
        self.assertEqual(got, [('alice', 'audit', 20), ('alice', 'main', 6), ('alice', 'problem', 6),
                               ('bob', 'main', 24), ('bob', 'problem', 24)])

    def test_ok_review_needs_own_readback_and_as_printed(self):
        form = FORM.replace('"original": "Every n > 1 has a prime factor."}',
                            '"original": "Every n > 1 has a prime factor.", "plain": "每个大于 1 的自然数都有素因子。"}')
        self.act('formalise 2501.00001', form, 'alice', 10)
        # 没写 readback、照抄 plain、没勾 as_printed：都不算数
        msg = self.act('review A10', review_body(
            claim_1=dict(OK_REVIEW, readback='每个大于 1 的自然数，都有素因子'),
            claim_2={'verdict': 'ok', 'checklist': OK}), 'carol', 11)
        self.assertIn('照抄了形式化者的 plain', msg)
        self.assertIn('readback', msg)
        msg = self.act('review A10', review_body(claim_2=dict(OK_REVIEW, checklist=dict(OK, as_printed=False))), 'dave', 12)
        self.assertIn('as_printed', msg)
        self.assertEqual((self.claim('A10.claim_1')['status'], self.claim('A10.claim_2')['status']), ('pending', 'pending'))
        # problem 不要求 readback；ok 记下 readback
        self.act('review A10', review_body(claim_1={'verdict': 'problem', 'note': '原文只要求 n > 1'}), 'erin', 13)
        self.act('review A10', review_body(claim_2=dict(OK_REVIEW)), 'frank', 14)
        self.assertEqual(self.claim('A10.claim_1')['status'], 'disputed')
        self.assertEqual(self.claim('A10.claim_2')['reviews'][0]['readback'], OK_REVIEW['readback'])

    def test_review_that_passed_a_retired_claim_scores_nothing(self):
        s = dict(forms={'A1': dict(id='A1', user='a', paper='1', coverage=dict(results=['Theorem 1'], missing=[]))}, claims={
            'A1.claim_1': dict(id='A1.claim_1', form='A1', paper='1', user='a', status='retired', equiv=[],
                               reviews=[dict(user='r', issue=5, verdict='ok')], reports=[dict(user='m', issue=6, status='accepted')]),
            'A1.claim_2': dict(id='A1.claim_2', form='A1', paper='1', user='a', status='proved', equiv=[],
                               reviews=[dict(user='r', issue=5, verdict='ok'), dict(user='q', issue=7, verdict='ok')],
                               reports=[], result=dict(user='p', issue=8))})
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(s))
        # r 的审核放过了后来作废的命题，整份不得分；q 是第二份 ok，没有起作用，也不计分
        # 作废的那条不算；剩下一条已证明：a 审完一篇（全覆盖、没有 open），m 的报告被采纳得更正分
        self.assertEqual(got, [('a', 'audit', 20), ('m', 'correct', 15)])            # 没有时间的报告是旧记录，保留旧分
        s['claims']['A1.claim_1']['reports'][0]['at'] = '2026-12-12T15:59:59Z'          # 截止前报告：旧分照算
        self.assertIn('correct', [r['kind'] for r in lean_desk.credits(s)])
        s['claims']['A1.claim_1']['reports'][0]['at'] = ci.CORRECT_UNTIL                # 截止起报告：不再计分
        self.assertNotIn('correct', [r['kind'] for r in lean_desk.credits(s)])
        s['claims']['A1.claim_1']['reports'][0].update(user='a', at='2026-12-01T00:00:00Z')   # 报自己的命题：旧规则也不加分
        self.assertNotIn('correct', [r['kind'] for r in lean_desk.credits(s)])

    def test_paper_audited_together_splits_points_by_coverage(self):
        res = ['Theorem 1', 'Lemma 2', 'Lemma 3', 'Theorem 4']
        claim = lambda f, n, user, label, status='proved': (f'{f}.claim_{n}', dict(
            id=f'{f}.claim_{n}', form=f, paper='1', user=user, label=label, status=status, equiv=[], reviews=[], reports=[],
            result=dict(kind='prove' if status == 'proved' else 'refute', user=user, issue=1)))
        s = dict(forms={
            'A1': dict(id='A1', user='a', paper='1', coverage=dict(results=res, missing=['Lemma 3', 'Theorem 4'])),
            'A2': dict(id='A2', user='b', paper='1', coverage=dict(results=res, missing=['Theorem 1', 'Lemma 2', 'Lemma 3']))},
            claims=dict([claim('A1', 1, 'a', 'Theorem 1'), claim('A1', 2, 'a', 'Lemma 2'), claim('A2', 1, 'b', 'Theorem 4')]))
        self.assertEqual(lean_desk.audited_papers(s), {})                 # Lemma 3 还没人写
        s['forms']['A3'] = dict(id='A3', user='b', paper='1', coverage=dict(results=res, missing=['Theorem 1', 'Lemma 2', 'Theorem 4']))
        s['claims'].update([claim('A3', 1, 'b', 'Lemma 3', 'refuted')])
        got = sorted((r['user'], r['kind'], r['points']) for r in lean_desk.credits(s, lambda p: 10))
        self.assertEqual(got, [('a', 'audit', 100), ('b', 'audit', 100)])   # 合起来审完：200 按 2:2 分
        s['claims']['A1.claim_2']['status'] = 'frozen'
        s['claims']['A1.claim_1']['status'] = 'frozen'
        self.assertEqual(lean_desk.audited_papers(s), {})                 # 没证完的超过三分之一

    def test_uncounted_coverage_scores_nothing(self):
        s = dict(forms={'A1': dict(id='A1', user='a', paper='1')}, claims={
            'A1.claim_1': dict(id='A1.claim_1', form='A1', paper='1', user='a', status='frozen', equiv=[], reviews=[], reports=[])})
        s['claims']['A1.claim_1'].update(status='proved', result=dict(kind='prove', user='a', issue=1))
        self.assertEqual(lean_desk.credits(s), [])          # 审计台 AI 还没清点这篇有几条结论：不算审完
        s['forms']['A1']['coverage'] = dict(results=['Theorem 1', 'Lemma 2'], missing=['Lemma 2'])
        self.assertEqual(lean_desk.credits(s), [])          # 缺一条：不算审完
        s['forms']['A1']['coverage'] = dict(results=['Theorem 1'], missing=[], main='Theorem 1')
        s['claims']['A1.claim_1']['label'] = 'Theorem 1'
        got = sorted((r['kind'], r['points']) for r in lean_desk.credits(s))
        self.assertEqual(got, [('audit', 20), ('main', 30)])   # 全覆盖、证完、证的是主定理
        self.assertEqual(sorted(r['points'] for r in lean_desk.credits(s, lambda p: 10)), [200, 300])

    def all_skip(self, user, number, paper='2501.00001'):
        body = '```json\n' + json.dumps({'version': 'v1', 'claims': [], 'skipped': [
            {'label': 'Theorem 1', 'why': 'Mathlib 没有 LCD 码的定义'}]}) + '\n```'
        return self.act(f'formalise {paper}', body, user, number)   # 没有 Lean 代码块也收

    def pool(self):
        return {t['id']: t for t in ci.load('tasks.json', [])}

    def setup_pool(self):
        ci.save('tasks.json', [dict(id='2501.00001', topic='nt'), dict(id='2501.00002', topic='nt')])
        ci.save('overview.json', dict(open_tasks=2))
        ci.save('directions.json', [dict(id='nt', open=2)])

    def test_all_skipped_needs_two_people_to_leave_pool(self):
        self.setup_pool()
        msg = self.all_skip('alice', 40)
        self.assertIn('还要另一位参与者', msg)
        self.assertIn('"pool": "flagged"', msg)
        f = lean_desk.state()['forms']['A40']
        self.assertTrue(f['all_skipped'])
        self.assertEqual(f['skipped'][0]['why'], 'Mathlib 没有 LCD 码的定义')
        self.assertFalse((Path(self.tmp.name) / 'lean/Audit/A40.lean').exists())
        self.assertEqual([r['user'] for r in self.pool()['2501.00001']['skip_reports']], ['alice'])
        # 同一个人再交一次不算第二人
        self.assertIn('"pool": "flagged"', self.all_skip('Alice', 41))
        self.assertEqual(len(self.pool()['2501.00001']['skip_reports']), 1)
        self.assertEqual(ci.load('overview.json', {})['open_tasks'], 2)
        # 另一个人独立也全部跳过：移出待领池，计数重算
        msg = self.all_skip('bob', 42)
        self.assertIn('"pool": "removed"', msg)
        self.assertEqual(list(self.pool()), ['2501.00002'])
        self.assertEqual(ci.load('overview.json', {})['open_tasks'], 1)
        self.assertEqual(ci.load('directions.json', [])[0]['open'], 1)
        self.assertEqual(lean_desk.credits(lean_desk.state()), [])   # 不计分

    def test_maintainer_can_confirm_all_skipped(self):
        self.setup_pool()
        self.all_skip('alice', 40)
        self.assertIn('只用在', self.act('formalise 2501.00002', '', 'x', 99, cmd='maintain', comment='/unformalisable'))
        msg = self.act('formalise 2501.00001', '', 'alice', 40, cmd='maintain', comment='/unformalisable')
        self.assertIn('已移出待领池', msg)
        self.assertEqual(list(self.pool()), ['2501.00002'])

    def test_formalise_releases_own_claim(self):
        lease = lambda u, at: dict(user=u, status='claimed', at=at, issue=1)
        ci.save('claims.json', {'2501.00001': lease('alice', '2026-01-01T00:00:00Z'),
                                '2501.00002': lease('alice', '2026-01-01T00:00:00Z')})
        self.act('formalise 2501.00001', FORM, 'alice', 50)
        self.assertEqual(sorted(ci.load('claims.json', {})), ['2501.00002'])   # 交了的释放，没交的还在

    def test_expire_releases_claims_already_formalised(self):
        lease = lambda u, at: dict(user=u, status='claimed', at=at, issue=1)
        self.act('formalise 2501.00001', FORM, 'alice', 51)
        at = lean_desk.state()['forms']['A51']['at']
        # 当时没释放的旧领取（交在领取之后）由 expire 兜底释放；领取在交之后的（比如重新领来改）不动，别人的不动
        ci.save('claims.json', {'2501.00001': lease('Alice', at),
                                '2501.00003': lease('bob', ci.now())})
        with mock.patch.dict('sys.modules', citations=None):
            ci.expire()
        self.assertEqual(sorted(ci.load('claims.json', {})), ['2501.00003'])
        ci.save('claims.json', {'2501.00001': lease('alice', '2999-01-01T00:00:00Z')})
        self.assertEqual(ci.release_formalised(ci.load('claims.json', {}), lean_desk.state()), [])
        self.assertLess(at, '2999')

    def test_real_formalisation_clears_skip_flag(self):
        self.setup_pool()
        self.all_skip('alice', 40)
        self.act('formalise 2501.00001', FORM, 'bob', 41)
        self.assertEqual(self.claim('A41.claim_1')['status'], 'pending')
        self.assertNotIn('skip_reports', self.pool()['2501.00001'])

    def test_all_skipped_needs_reasons(self):
        for meta, err in [({'version': 'v1', 'claims': []}, '逐条写明原因'),
                          ({'version': 'v1', 'claims': [], 'skipped': [{'label': 'Theorem 1'}]}, 'why')]:
            msg = self.act('formalise 2501.00001', '```json\n' + json.dumps(meta) + '\n```', 'alice', 42)
            self.assertIn('没有通过', msg)
            self.assertIn(err, msg)
        self.assertEqual(lean_desk.state()['forms'], {})

    def test_misformal_retire_voids_result_and_credits_reporter(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('review A10', review_body(claim_2=dict(OK_REVIEW)), 'carol', 13)
        self.act('refute A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'bob', 15)
        self.act('misformal A10.claim_2', '论文说的是 n < 3 时 n^2 < 10，形式化漏了这个前提，命题变成了全称。', 'gina', 30)
        self.act('misformal A10.claim_2', '', 'maintainer', 30, cmd='maintain', comment='/retire')
        s = lean_desk.state()
        self.assertEqual(self.claim('A10.claim_2')['status'], 'retired')
        with mock.patch.object(ci, 'CORRECT_UNTIL', '9999-01-01T00:00:00Z'):   # 截止前的报告保留旧分
            kinds = sorted((r['user'], r['kind']) for r in lean_desk.credits(s))
        self.assertIn(('gina', 'correct'), kinds)
        with mock.patch.object(ci, 'CORRECT_UNTIL', '2000-01-01T00:00:00Z'):   # 截止后不计分
            self.assertNotIn('correct', [r['kind'] for r in lean_desk.credits(s)])
        self.assertNotIn('refute', [k for _, k in kinds])
        self.assertNotIn(('alice', 'formalise'), kinds)  # 唯一冻结的那条作废了

    def test_equiv_rules(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.assertIn('同一份形式化', self.act('equiv A10.claim_1 A10.claim_2', '```lean\nimport Mathlib\n```', 'b', 11))
        env = dict(ISSUE_TITLE='review A10', ISSUE_BODY='', ISSUE_USER='b', ISSUE_NUMBER='12', COMMENT='')
        with mock.patch.dict(os.environ, env):
            lean_desk.review()
        self.assertIn('审核由审计台 AI 做', (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8'))

    def test_missing_verdict_is_a_fault_not_a_failure(self):
        env = dict(ISSUE_TITLE='formalise 2501.00001', ISSUE_BODY=FORM, ISSUE_USER='a', ISSUE_NUMBER='9')
        with mock.patch.dict(os.environ, env):
            lean_desk.record(self.out)
        self.assertIn('检查出错', (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8'))

    def test_replies_carry_machine_readable_result(self):
        """每条机器人回复末尾都有 desk-result JSON，desk.py status 靠它判断结果。"""
        def res(msg):
            m = re.search(r'<!-- desk-result (\{.*?\}) -->', msg)
            self.assertIsNotNone(m, msg)
            return json.loads(m.group(1))
        r = res(self.act('formalise 2501.00001', FORM, 'alice', 10))
        self.assertEqual((r['kind'], r['status'], r['id'], r['claims']), ('formalise', 'ok', 'A10', ['A10.claim_1', 'A10.claim_2']))
        self.assertEqual(res(self.act('refute A10.claim_2', '```lean\nimport Mathlib\n```', 'bob', 11))['status'], 'rejected')
        self.act('review A10', review_body(claim_2=dict(OK_REVIEW)), 'carol', 12)
        self.assertEqual(self.claim('A10.claim_2')['status'], 'frozen')
        self.ok = False
        r = res(self.act('prove A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'alice', 13))
        self.assertEqual((r['status'], r['errors']), ('fail', ['Type mismatch']))
        self.ok = True
        r = res(self.act('prove A10.claim_2', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```', 'alice', 14))
        self.assertEqual((r['kind'], r['status'], r['module']), ('prove', 'ok', 'Sub.S14'))
        self.assertEqual(res(self.act('misformal A10.claim_1', '论文要求 n ≥ 3，形式化漏掉了这个前提。', 'gina', 15))['status'], 'ok')
        env = dict(ISSUE_TITLE='formalise 2501.00001', ISSUE_BODY=FORM, ISSUE_USER='a', ISSUE_NUMBER='9')
        with mock.patch.dict(os.environ, env):
            lean_desk.record(self.out / 'none')
        self.assertEqual(res((Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8'))['status'], 'fault')

    def test_form_metadata_is_required(self):
        bad = FORM.replace('"version": "v2", ', '')
        self.assertIn('version', self.act('formalise 2501.00001', bad, 'alice', 10))


class ProblemPointsOnlyRise(unittest.TestCase):
    """找到问题的分先记基础档、定性后只升不降：以前没定性就按实质性给 30，定性成笔误又扣回 5，分数会掉。"""

    def points(self, **claim):
        c = dict(id='A1.claim_1', form='A1', paper='2501.00001', user='alice', label='Lemma 2', status='refuted',
                 reports=[], result=dict(user='alice', issue=5), **claim)
        s = dict(forms={'A1': dict(id='A1', paper='2501.00001', user='alice', issue=1)}, claims={'A1.claim_1': c})
        with mock.patch.object(lean_desk, 'confirmed', lambda c, s: True):
            return sorted((r['kind'], r['points']) for r in lean_desk.credits(s, lambda p: 10))

    def test_each_step_never_lowers_points(self):
        steps = [
            ('还没定性', {}),
            ('关卡没过', dict(judge=dict(severity='实质性', passed=False))),
            ('判为笔误', dict(severity='笔误', judge=dict(severity='笔误', passed=True))),
            ('判为轻微', dict(severity='轻微', judge=dict(severity='轻微', passed=True))),
        ]
        for name, claim in steps:
            with self.subTest(name):
                self.assertEqual(self.points(**claim), [('problem_misprint', 50)])
        sub = dict(severity='实质性', judge=dict(severity='实质性', passed=True, scale=3))
        self.assertEqual(self.points(**sub), [('problem', 300)])
        # 两档时代判的实质性还要按三档重判：判完之前不补到 30，免得重判成笔误又扣回
        self.assertEqual(self.points(severity='实质性', judge=dict(severity='实质性', passed=True)), [('problem_misprint', 50)])
        self.assertEqual(self.points(checked=dict(user='m')), [('problem', 300)])           # 维护者 /checked 过
        self.assertEqual(self.points(severity='实质性', severity_by='maintainer'), [('problem', 300)])
        self.assertEqual(self.points(severity='笔误', severity_by='maintainer', checked=dict(user='m')), [('problem_misprint', 50)])


class Overview(unittest.TestCase):
    def test_owned_unreviewed_exclude_skips_second_versions_and_reviewed_papers(self):
        forms = dict(A1=dict(paper='pending', user='alice', issue=1),
                     A2=dict(paper='pending', user='bob', issue=2),
                     A3=dict(paper='skip', user='alice', all_skipped=True),
                     A4=dict(paper='second', user='bob', second_of='A1.claim_1'),
                     A5=dict(paper='ai', user='desk-ai'),
                     A6=dict(paper='reviewed', user='alice'),
                     A7=dict(paper='disputed', user='bob'))
        claims = {p: dict(paper=p, status=s) for p, s in
                  [('pending', 'pending'), ('reviewed', 'frozen'), ('disputed', 'disputed')]}
        ov = lean_desk.overview(dict(forms=forms, claims=claims), {})
        self.assertEqual(ov['audited'], ['reviewed'])
        self.assertEqual(ov['owned_unreviewed'], {'pending': 'alice', 'disputed': 'bob'})
        claims['pending']['status'] = 'frozen'
        self.assertEqual(lean_desk.overview(dict(forms=forms, claims=claims), ov)['owned_unreviewed'],
                         {'disputed': 'bob'})

    """首页读数：口径和 web/src/lib/stats.ts 一致；内容不变就不改 updated。"""
    def test_counts_reviewed_and_published_only(self):
        claims = {
            'a': dict(id='a', paper='p1', user='u', status='frozen'),
            'b': dict(id='b', paper='p1', user='u', status='refuted', equiv=[dict(other='s')],
                      judge=dict(passed=True, publish_at='2000-01-01T00:00:00Z')),
            's': dict(id='s', paper='p1', user='desk-ai', status='second'),
            'c': dict(id='c', paper='p2', user='u', status='pending'),
            'd': dict(id='d', paper='p3', user='u', status='proved'),
        }
        with mock.patch.object(ci, 'lean_confirmed', side_effect=lambda c, cl: c['id'] == 'b'):
            ov = lean_desk.overview(dict(claims=claims), dict(open_tasks=9, papers=111, statements=1581))
            self.assertEqual(ov['audited'], ['p1', 'p3'])
            self.assertEqual(ov['statements'], 3)
            self.assertEqual((ov['confirmed'], ov['confirmed_claims']), (['p1'], 1))
            self.assertEqual(ov['found'], [dict(paper='p1', stage='published')])
            self.assertEqual(ov['misprints'], 0)
            self.assertEqual(ov['open_tasks'], 9)
            self.assertNotIn('papers', ov)   # 旧字段去掉
            again = lean_desk.overview(dict(claims=claims), dict(ov, updated='keep'))
            self.assertEqual(again['updated'], 'keep')

    def test_findings_prefers_substantive_over_newer_misprint(self):
        claims = {
            'a': dict(id='a', paper='p1', user='u', status='refuted', severity='实质性', label='A', result=dict(issue=1),
                      checked=dict(at='2026-01-01T00:00:00Z')),
            'b': dict(id='b', paper='p1', user='u', status='refuted', severity='笔误', label='B', result=dict(issue=2),
                      judge=dict(passed=True, publish_at='2026-06-01T00:00:00Z')),
        }
        for order in (['a', 'b'], ['b', 'a']):
            with mock.patch.object(ci, 'lean_confirmed', return_value=True):
                f = lean_desk.findings(dict(claims={k: claims[k] for k in order}), [])
            self.assertEqual([(x['ref'], x['sev']) for x in f], [('a', '实质性')])

    def test_pending_substantive_keeps_paper_out_of_misprint_section(self):
        """同一篇还有等关卡的实质性问题：首页「复核中」里已经列了，问题页不能再算「只有笔误」（否则两处不一致）。"""
        claims = {
            'm': dict(id='m', paper='p1', user='u', status='refuted', severity='笔误', label='M', result=dict(issue=2),
                      judge=dict(passed=True, publish_at='2026-01-01T00:00:00Z')),
            's': dict(id='s', paper='p1', user='u', status='refuted', severity='实质性', label='S', result=dict(issue=3)),
            't': dict(id='t', paper='p2', user='u', status='refuted', severity='笔误', label='T', result=dict(issue=4),
                      judge=dict(passed=True, publish_at='2026-01-01T00:00:00Z')),
        }
        with mock.patch.object(ci, 'lean_confirmed', return_value=True):
            ov = lean_desk.overview(dict(claims=claims), {})
            f = lean_desk.findings(dict(claims=claims), [])
        self.assertEqual(ov['found'], [dict(paper='p1', stage='pending')])
        self.assertEqual(ov['misprints'], 1)                                   # 只算 p2
        self.assertEqual([(x['paper'], x['sev']) for x in f], [('p2', '笔误')])   # p1 在「复核中」，不在「只有笔误」

    def test_passed_judge_is_published_without_waiting(self):
        # 没有公示期：过了自动关卡就是已公示，旧数据里 publish_at 在未来的也一样；有异议就撤下
        claims = {
            'b': dict(id='b', paper='p1', user='u', status='refuted', equiv=[dict(other='s')],
                      judge=dict(passed=True, publish_at='2999-01-01T00:00:00Z')),
            'e': dict(id='e', paper='p2', user='u', status='refuted', equiv=[dict(other='s')],
                      judge=dict(passed=True), reports=[dict(status='open')]),
            'f': dict(id='f', paper='p3', user='u', status='refuted', equiv=[dict(other='s')]),
        }
        with mock.patch.object(ci, 'lean_confirmed', side_effect=lambda c, cl: c['id'] in 'bef'):
            ov = lean_desk.overview(dict(claims=claims), {})
            self.assertEqual(ov['found'], [dict(paper='p1', stage='published'), dict(paper='p3', stage='pending')])
            self.assertTrue(ci.published(claims['b'], claims))
            self.assertFalse(ci.published(claims['e'], claims))

    def test_equivalent_rejects_disputed_and_pending_partners(self):
        """等价搭档必须是有效状态（second/frozen/proved/refuted），不能用 disputed / pending / retired 凑数。"""
        for bad_status in ('disputed', 'pending', 'retired'):
            claims = {
                'a': dict(id='a', user='alice', status='refuted', equiv=[dict(other='b')]),
                'b': dict(id='b', user='bob', status=bad_status),
            }
            self.assertFalse(ci.equivalent(claims['a'], claims), bad_status)
        for good_status in ('second', 'frozen', 'proved', 'refuted'):
            claims = {
                'a': dict(id='a', user='alice', status='refuted', equiv=[dict(other='b')]),
                'b': dict(id='b', user='bob', status=good_status),
            }
            self.assertTrue(ci.equivalent(claims['a'], claims), good_status)

    def test_findings_clamps_legacy_future_publish_at_to_judge_at(self):
        """取消 7 天公示期后，旧数据残留的未来 publish_at 应回落到 judge.at，避免展示厅显示未来日期。"""
        claims = {
            'a': dict(id='a', paper='p1', user='u', status='refuted', severity='笔误', label='Thm 1',
                      result=dict(issue=1),
                      judge=dict(passed=True, at='2026-12-12T08:00:00Z', publish_at='2026-12-19T08:00:00Z')),
        }
        with mock.patch.object(ci, 'lean_confirmed', return_value=True):
            f = lean_desk.findings(dict(claims=claims), [])
        self.assertEqual(len(f), 1)
        self.assertEqual(f[0]['at'], '2026-12-12T08:00:00Z')


class Guard(unittest.TestCase):
    def test_guard_blocks_cheats_and_allows_plain_math(self):
        ok = 'import Mathlib\n\n@[simp] theorem t (n : ℕ) : n + 0 = n := by\n  set_option maxHeartbeats 400000 in simp\n'
        self.assertEqual(lean_check.guard(ok), [])
        for bad, why in [('axiom x : False', 'axiom'), ('theorem t : 1 = 1 := by native_decide', 'native'),
                         ('#eval 1', '#命令'), ('def s := "x"', '双引号'), ('@[implemented_by f] def g := 1', 'implemented_by'),
                         ('open Lean in def x := 1', 'Lean'), ('namespace Foo', 'namespace'), ('theorem t : True := sorry', 'sorry'),
                         ('set_option pp.all true', 'set_option'), ('@[instance] def i := 1', '属性'), ('elab x : term => 1', 'elab')]:
            self.assertTrue(any(why in p for p in lean_check.guard('import Mathlib\n' + bad)), bad)
        self.assertTrue(lean_check.guard('import Lean\n'))
        self.assertEqual(lean_check.guard('import Mathlib\nimport Audit.A3\n', allowed_audit={'Audit.A3'}), [])

    def test_equiv_guard_blocks_refute_and_prove_claim_leaks_and_injects_meta_check(self):
        """等价目标禁止引用原模块 prove_claim_k / refute_claim_k，且在查询脚本里注入内核级非空洞检查。"""
        leaked = 'import Mathlib\nimport Audit.A1\nimport Audit.A1s1\ntheorem solution : Audit.A1.claim_1 ↔ Audit.A1s1.claim_1 := by\n  exact iff_of_false Audit.A1.refute_claim_1 sorry\n'
        r = lean_check.check_solution('1s1', 'Audit.A1.claim_1 ↔ Audit.A1s1.claim_1', leaked, ['Audit.A1', 'Audit.A1s1'])
        self.assertFalse(r['ok'])
        self.assertTrue(any('refute_claim_1' in e for e in r['errors']))

        leaked_batch = lean_check.check_solutions_batch([
            ('1s1', 'Audit.A1.claim_1 ↔ Audit.A1s1.claim_1',
             'import Mathlib\nimport Audit.A1\nimport Audit.A1s1\ntheorem solution : Audit.A1.claim_1 ↔ Audit.A1s1.claim_1 := by\n  have := Audit.A1.prove_claim_1\n  exact Iff.rfl\n',
             ['Audit.A1', 'Audit.A1s1']),
        ])
        self.assertFalse(leaked_batch['ok'])
        self.assertTrue(any('prove_claim_1' in e for e in leaked_batch['errors']))

        captured = []

        def fake_compile(module, source, queries, build=True):
            captured.append((source, '\n'.join(queries)))
            return True, [], f"'{module}.solution' depends on axioms: [propext]", False

        clean = 'import Mathlib.Data.Int.Basic\nimport Audit.A1\nimport Audit.A1s1\ntheorem solution : Audit.A1.claim_1 ↔ Audit.A1s1.claim_1 := Iff.rfl\n'
        with mock.patch.object(lean_check, '_lsp_enabled', return_value=False), \
             mock.patch.object(lean_check, 'compile_and_query', side_effect=fake_compile):
            ok_r = lean_check.check_solution('1s1', 'Audit.A1.claim_1 ↔ Audit.A1s1.claim_1', clean, ['Audit.A1', 'Audit.A1s1'])
        self.assertTrue(ok_r['ok'])
        self.assertTrue(captured[0][0].startswith('import Lean\n'))
        self.assertIn('_DeskEquivCheck.checkNonVacuousEquiv `Sub.S1s1 `Sub.S1s1.solution', captured[0][1])
        self.assertNotIn('import Lean', ok_r['source'])   # 落盘的 Sub 模块不含 import Lean

    def test_wrap_raises_heartbeats_without_shifting_lines_and_unwraps_clean(self):
        import ai_desk
        src = 'import Mathlib\n\ndef claim_1 : Prop := True\n'
        imports, body = lean_check.split_imports(src)
        wrapped = lean_check.wrap('Audit.A9', imports, body)
        self.assertIn(f'set_option maxHeartbeats {lean_check.MAX_HEARTBEATS}\n', wrapped)
        self.assertGreater(lean_check.MAX_HEARTBEATS, 200000)
        # 报错行号和加这一行之前一样：claim_1 在第 7 行
        self.assertEqual(wrapped.split('\n').index('def claim_1 : Prop := True'), 6)
        # 还原出来的源码不带包装加的行，能原样重新提交
        raw = ai_desk._unwrap_audit_source(wrapped)
        self.assertNotIn('set_option', raw)
        self.assertEqual(lean_check.guard(raw), [])

    def test_check_solution_uses_single_lean_pass_and_batch_formalisation_checks_once(self):
        cmds = []

        def fake_run(args, seconds):
            cmds.append(args)
            if args[:3] == ['lake', 'env', 'lean']:
                src = (lean_check.LEAN / args[3]).read_text(encoding='utf-8')
                axioms = []
                for m in re.finditer(r'#print axioms (\S+)', src):
                    axioms.append(f"'{m.group(1)}' depends on axioms: [propext, Classical.choice, Quot.sound]")
                return 0, '\n'.join(axioms), False
            return 0, '', False

        # 批量校验会把模块写进 LEAN/Audit/ 给 lake build 用：指到临时目录，别往仓库的 lean/Audit/ 留文件
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(lean_check, '_run', fake_run), \
                mock.patch.object(lean_check, 'LEAN', Path(tmp)):
            sol = lean_check.check_solution('10s1', 'True', 'import Mathlib\ntheorem solution : True := trivial\n', ['Audit.A10'])
            self.assertTrue(sol['ok'])
            # check_solution 是叶子模块，只跑 1 次 lake env lean，不再先跑 lake build
            self.assertEqual(len(cmds), 1)
            self.assertEqual(cmds[0][:3], ['lake', 'env', 'lean'])

            cmds.clear()
            b = lean_check.check_formalisations_batch([
                ('10s1', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1']),
                ('10s2', 'import Mathlib\ndef claim_1 : Prop := 1 = 1\n', ['claim_1']),
            ])
            self.assertTrue(b['ok'])
            self.assertEqual(sorted(b['items']), ['10s1', '10s2'])
            # 批量校验：1 次合并 lake env lean + 1 次并行 lake build，而不是 4 次独立冷启动
            self.assertEqual(len(cmds), 2)
            self.assertEqual(cmds[0][:3], ['lake', 'env', 'lean'])
            self.assertEqual(cmds[1], ['lake', 'build', 'Audit.A10s1', 'Audit.A10s2'])
            # guard 拦住作弊项时直接拒绝，不启动 Lean
            cmds.clear()
            bad = lean_check.check_formalisations_batch([
                ('10s1', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1']),
                ('10s2', 'import Mathlib\naxiom bad : False\ndef claim_1 : Prop := bad\n', ['claim_1']),
            ])
            self.assertFalse(bad['ok'])
            self.assertEqual(cmds, [])

            # 批量等价证明校验：2 条叶子证明只跑 1 次合并 lake env lean
            cmds.clear()
            sb = lean_check.check_solutions_batch([
                ('10s1', 'True', 'import Mathlib\ntheorem solution : True := trivial\n', ['Audit.A10']),
                ('10s2', '1 = 1', 'import Mathlib\ntheorem solution : 1 = 1 := rfl\n', ['Audit.A10']),
            ])
            self.assertTrue(sb['ok'])
            self.assertEqual(sorted(sb['items']), ['10s1', '10s2'])
            self.assertEqual(len(cmds), 1)
            self.assertEqual(cmds[0][:3], ['lake', 'env', 'lean'])
            cmds.clear()
            bad_sb = lean_check.check_solutions_batch([
                ('10s1', 'True', 'import Mathlib\ntheorem solution : True := sorry\n', ['Audit.A10']),
            ])
            self.assertFalse(bad_sb['ok'])
            self.assertEqual(cmds, [])

    def test_lsp_fast_path_and_private_fallback(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean_dir = Path(tmp) / 'lean'
            lean_dir.mkdir()
            cmds, lsp_calls = [], []

            def fake_run(args, seconds):
                cmds.append(args)
                if args[:2] == ['lake', 'build']:
                    for m in args[2:]:
                        p = lean_dir / '.lake/build/lib/lean' / (m.replace('.', '/') + '.olean')
                        p.parent.mkdir(parents=True, exist_ok=True)
                        p.write_bytes(b'o')
                    return 0, '', False
                return 0, "'Sub.S70s1.solution' depends on axioms: [propext]\n", False

            def fake_lsp(body, min_err_line=0):
                lsp_calls.append((body, min_err_line))
                out = '\n'.join(f"'{m}' depends on axioms: [propext]"
                                for m in re.findall(r'#print axioms (\S+)', body))
                return True, [], out, False

            with mock.patch.object(lean_check, 'LEAN', lean_dir), \
                    mock.patch.object(lean_check, '_run', fake_run), \
                    mock.patch.object(lean_check, '_lsp_check_body', fake_lsp), \
                    mock.patch.dict(os.environ, {'LEAN_LSP': '1'}):
                # 1) 单条和批量形式化全走 LSP，0 次子进程 lake，且落盘 Audit.A*.lean 供后续内联
                r1 = lean_check.check_formalisation('70', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1'])
                self.assertTrue(r1['ok'])
                self.assertTrue((lean_dir / 'Audit/A70.lean').exists())
                rb = lean_check.check_formalisations_batch([
                    ('70s1', 'import Mathlib\ndef claim_1 : Prop := True\n', ['claim_1']),
                    ('70s2', 'import Mathlib\ndef claim_1 : Prop := 1 = 1\n', ['claim_1']),
                ])
                self.assertTrue(rb['ok'])
                self.assertTrue((lean_dir / 'Audit/A70s1.lean').exists())
                self.assertEqual(cmds, [])

                # 2) 单条和批量 equiv 直接内联 Audit 模块进 LSP（带 min_err_line > 0），0 次子进程 lake
                rs = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                               'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := Iff.rfl\n',
                                               ['Audit.A70', 'Audit.A70s1'])
                self.assertTrue(rs['ok'])
                self.assertGreater(lsp_calls[-1][1], 3)
                rsb = lean_check.check_solutions_batch([
                    ('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                     'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := Iff.rfl\n',
                     ['Audit.A70', 'Audit.A70s1']),
                    ('70s2', 'Audit.A70.claim_1 ↔ Audit.A70s2.claim_1',
                     'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s2.claim_1 := by simp [Audit.A70.claim_1, Audit.A70s2.claim_1]\n',
                     ['Audit.A70', 'Audit.A70s2']),
                ])
                self.assertTrue(rsb['ok'])
                self.assertEqual(cmds, [])

                # 3) private 只在无关证明体里：裁剪后不含 private，仍走 0.28s LSP 内联、0 次 lake build
                (lean_dir / 'Audit/A70.lean').write_text(
                    'import Mathlib\nset_option autoImplicit false\nnamespace Audit.A70\ndef claim_1 : Prop := True\nprivate lemma helper_p : True := trivial\ntheorem prove_claim_1 : claim_1 := helper_p\nend Audit.A70\n',
                    encoding='utf-8',
                )
                r_pruned = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                                     'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := Iff.rfl\n',
                                                     ['Audit.A70', 'Audit.A70s1'])
                self.assertTrue(r_pruned['ok'])
                self.assertEqual(cmds, [])

                # 4) Audit 目标命题依赖 private def / private instance：
                #    - 证明体未引用任何 private 标识符时：安全脱去 private（instance → local instance）直接走 0.28s LSP，0 次 lake build
                #    - 证明体直接引用 private 标识符 h 时：lsp_only=True 跳过，正常模式回退多文件 lake build 严格检查可见性
                (lean_dir / 'Audit/A70.lean').write_text(
                    'import Mathlib\nset_option autoImplicit false\nnamespace Audit.A70\nprivate def h : Nat := 1\nprivate instance : Inhabited Unit := ⟨()⟩\ndef claim_1 : Prop := h = 1\nend Audit.A70\n',
                    encoding='utf-8',
                )
                r_safe_priv = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                                        'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := Iff.rfl\n',
                                                        ['Audit.A70', 'Audit.A70s1'])
                self.assertTrue(r_safe_priv['ok'])
                self.assertEqual(cmds, [])
                self.assertIn('local instance', lsp_calls[-1][0])
                self.assertNotIn('private', lsp_calls[-1][0])

                cheat_sol = 'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := by simp [Audit.A70.h]\n'
                r_skip = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                                   cheat_sol, ['Audit.A70', 'Audit.A70s1'], lsp_only=True)
                self.assertFalse(r_skip['ok'])
                self.assertEqual(cmds, [])
                r_priv = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                                   cheat_sol, ['Audit.A70', 'Audit.A70s1'])
                self.assertTrue(r_priv['ok'])
                self.assertEqual(cmds[0][0:2], ['lake', 'build'])
                self.assertEqual(cmds[1][0:3], ['lake', 'env', 'lean'])

                # 4) LSP 返回 None（例如前缀冲突或进程异常）同样干净回退子进程
                cmds.clear()
                (lean_dir / 'Audit/A70.lean').write_text(r1['source'], encoding='utf-8')
                with mock.patch.object(lean_check, '_lsp_check_body', lambda body, min_err_line=0: None):
                    r_fb = lean_check.check_solution('70s1', 'Audit.A70.claim_1 ↔ Audit.A70s1.claim_1',
                                                     'import Mathlib\ntheorem solution : Audit.A70.claim_1 ↔ Audit.A70s1.claim_1 := Iff.rfl\n',
                                                     ['Audit.A70', 'Audit.A70s1'])
                self.assertTrue(r_fb['ok'])
                self.assertEqual(cmds[0][0:3], ['lake', 'env', 'lean'])

    def test_strip_unused_proofs_keeps_def_deps_and_drops_attached_theorems(self):
        src = (
            'namespace Audit.A80\n'
            'lemma helper_for_def : 1 + 1 = 2 := rfl\n'
            'def myVal : {n : ℕ // n = 2} := ⟨1 + 1, helper_for_def⟩\n'
            'def claim_1 : Prop := myVal.1 = 2\n'
            'def claim_2 : Prop := True\n'
            'lemma unused_proof_helper : 2 = 2 := rfl\n'
            'theorem prove_claim_1 : claim_1 := by\n'
            '  have := unused_proof_helper\n'
            '  exact rfl\n'
            'end Audit.A80\n'
        )
        pruned = lean_check.strip_unused_proofs(src)
        self.assertIn('lemma helper_for_def', pruned)
        self.assertIn('def claim_1', pruned)
        self.assertIn('def claim_2', pruned)
        self.assertNotIn('lemma unused_proof_helper', pruned)
        self.assertNotIn('theorem prove_claim_1', pruned)
        # 指定 target_claims={'claim_1'} 时顺带滤掉无关的 claim_2
        only1 = lean_check.strip_unused_proofs(src, target_claims={'claim_1'})
        self.assertIn('def claim_1', only1)
        self.assertNotIn('def claim_2', only1)
        # extra_refs 引用了 unused_proof_helper 时自动保留它
        with_ref = lean_check.strip_unused_proofs(src, extra_refs='exact Audit.A80.unused_proof_helper')
        self.assertIn('lemma unused_proof_helper', with_ref)
        # prune_defs=True 时仅保留目标命题的传递依赖锥，无关的辅助 def 也会一并裁掉
        src_multi = (
            'namespace Audit.A81\n'
            'def usedHelper : ℕ := 7\n'
            'def claim_1 : Prop := usedHelper = 7\n'
            'def unrelatedHeavyHelper : ℕ := 999\n'
            'def claim_2 : Prop := unrelatedHeavyHelper = 999\n'
            'end Audit.A81\n'
        )
        cone = lean_check.strip_unused_proofs(src_multi, target_claims={'claim_1'}, prune_defs=True)
        self.assertIn('def usedHelper', cone)
        self.assertIn('def claim_1', cone)
        self.assertNotIn('def unrelatedHeavyHelper', cone)
        self.assertNotIn('def claim_2', cone)


@unittest.skipUnless(shutil.which('lake') and (lean_check.LEAN / '.lake' / 'packages' / 'mathlib').exists(), '本机没有 Lean/Mathlib')
class RealLean(unittest.TestCase):
    """用真 Lean：形式化 → 证伪 / 证明 / 类型不对 / 作弊。"""

    def tearDown(self):
        for p in ('Audit/A990001.lean', 'Sub/S990002.lean', 'Sub/S990003.lean', 'Sub/S990004.lean'):
            (lean_check.LEAN / p).unlink(missing_ok=True)

    def test_kernel_checks_goal_and_axioms(self):
        src = FORM.split('```lean\n')[1].split('\n```')[0]
        r = lean_check.check_formalisation(990001, src, ['claim_1', 'claim_2'])
        self.assertTrue(r['ok'], r)
        lean_check.module_path('Audit.A990001').write_text(r['source'], encoding='utf-8')
        refute = 'import Mathlib\n\ntheorem solution : ¬ Audit.A990001.claim_2 := by\n  intro h\n  have := h 4\n  norm_num at this\n'
        self.assertTrue(lean_check.check_solution(990002, '¬ Audit.A990001.claim_2', refute, ['Audit.A990001'])['ok'])
        wrong = 'import Mathlib\n\ntheorem solution : Audit.A990001.claim_1 ∨ True := Or.inr trivial\n'
        r = lean_check.check_solution(990003, 'Audit.A990001.claim_1', wrong, ['Audit.A990001'])
        self.assertFalse(r['ok'])
        self.assertFalse(r['fault'])
        cheat = 'import Mathlib\n\ntheorem solution : Audit.A990001.claim_2 := by\n  sorry\n'
        self.assertFalse(lean_check.check_solution(990004, 'Audit.A990001.claim_2', cheat, ['Audit.A990001'])['ok'])


    def test_equiv_checker_blocks_vacuous_and_keeps_structural(self):
        """等价证明的非空洞检查：结构性等价放行；各自证假 / 各自证真 / 借原反例 / simp 化成 True 都拦下。"""
        audit = ('namespace Audit.A1\ndef claim_1 : Prop := ∀ n : ℕ, n < 10\ndef claim_2 : Prop := ∃ n : ℕ, n = 3\n'
                 'def claim_4 : Prop := ∀ x : ℝ, 0 ≤ x → x ≤ x ^ 2 + 1\n'
                 'theorem refute_claim_1 : ¬ claim_1 := fun h => absurd (h 10) (by norm_num)\nend Audit.A1\n')
        f1 = '∀ m : ℕ, m < 10 ∧ True'
        cases = [
            ('OkManual', 'claim_1', f1, '⟨fun h m => ⟨h m, trivial⟩, fun h n => (h n).1⟩', True),
            ('OkSimpRewrite', 'claim_1', f1, 'by simp [Audit.A1.claim_1, B]', True),
            ('OkLinarith', 'claim_4', '∀ y : ℝ, y ≥ 0 → y ≤ 1 + y ^ 2',
             'by\n  unfold Audit.A1.claim_4 B\n  constructor\n  · intro h y hy; have := h y hy; linarith\n'
             '  · intro h x hx; have := h x hx; linarith', True),
            ('BadIffOfFalse', 'claim_1', f1, 'iff_of_false (fun h => absurd (h 10) (by norm_num)) (fun h => absurd (h 10).1 (by norm_num))', False),
            ('BadLeak', 'claim_1', f1, 'iff_of_false Audit.A1.refute_claim_1 (fun h => absurd (h 10).1 (by norm_num))', False),
            ('BadUnfold', 'claim_1', f1, 'by\n  unfold Audit.A1.claim_1 B\n  exact ⟨fun h => absurd (h 10) (by norm_num), fun h => absurd (h 10).1 (by norm_num)⟩', False),
            ('BadSimpTrue', 'claim_2', '∃ m : ℕ, m = 4', 'by simp [Audit.A1.claim_2, B]', False),
            ('BadBothTrue', 'claim_2', '∃ m : ℕ, m = 4', '⟨fun _ => ⟨4, rfl⟩, fun _ => ⟨3, rfl⟩⟩', False),
        ]
        src = 'import Mathlib\n\n' + lean_check._EQUIV_META_PRELUDE + '\n\n' + audit
        marks = {}
        for k, cl, b, pf, _ in cases:
            src += f'\nnamespace Sub.{k}\ndef B : Prop := {b}\ntheorem solution : Audit.A1.{cl} ↔ B :=\n  {pf}\nend Sub.{k}\n'
            marks[k] = src.count('\n') + 1
            src += f'run_meta _DeskEquivCheck.checkNonVacuousEquiv `Sub.{k} `Sub.{k}.solution\n'
        probe = lean_check.LEAN / 'EquivProbeTest.lean'
        probe.write_text(src, encoding='utf-8')
        try:
            out = subprocess.run(['lake', 'env', 'lean', probe.name], cwd=lean_check.LEAN, capture_output=True,
                                 text=True, timeout=1800).stdout
        finally:
            probe.unlink(missing_ok=True)
        bad = {int(m.group(1)) for m in re.finditer(r':(\d+):\d+: error', out)}
        self.assertFalse(bad - set(marks.values()), out[:2000])        # 证明本身都编译通过，只有检查行报错
        for k, _, _, _, ok in cases:
            self.assertEqual(marks[k] not in bad, ok, (k, out[:2000]))


class VacuousEquiv(unittest.TestCase):
    """旧等价证明按非空洞规则补查：借原反例的记录时立刻作废，Lean 查出空洞的作废，查过没问题的记 nv；作废后回到等价队列。"""

    def setUp(self):
        self.td = tempfile.TemporaryDirectory()
        self.root = Path(self.td.name)
        (self.root / 'Sub').mkdir()
        self.p = mock.patch.object(lean_check, 'LEAN', self.root)
        self.p.start()
        e = lambda other, m: dict(other=other, user='desk-ai', issue=10, module=m, at='2026-12-01T00:00:00Z')
        self.s = dict(
            forms={'A10': dict(id='A10', user='alice', issue=10), 'A10s1': dict(id='A10s1', user='desk-ai', issue=10, second_of='A10.claim_1'),
                   'A10s2': dict(id='A10s2', user='desk-ai', issue=10, second_of='A10.claim_2')},
            claims={'A10.claim_1': dict(id='A10.claim_1', form='A10', user='alice', status='refuted', result=dict(issue=11),
                                        equiv=[e('A10s1.claim_1', 'Sub.S10s1')], ai_equiv=dict(tries=1), ai_differ=dict(tries=0)),
                    'A10s1.claim_1': dict(id='A10s1.claim_1', form='A10s1', user='desk-ai', status='second', equiv=[e('A10.claim_1', 'Sub.S10s1')]),
                    'A10.claim_2': dict(id='A10.claim_2', form='A10', user='alice', status='refuted', result=dict(issue=12),
                                        equiv=[e('A10s2.claim_1', 'Sub.S10s2')]),
                    'A10s2.claim_1': dict(id='A10s2.claim_1', form='A10s2', user='desk-ai', status='second', equiv=[e('A10.claim_2', 'Sub.S10s2')])})

    def tearDown(self):
        self.p.stop()
        self.td.cleanup()

    def test_static_leak_is_revoked_on_record_and_requeued(self):
        (self.root / 'Sub/S10s1.lean').write_text('theorem solution : A ↔ B := iff_of_false Audit.A10.refute_claim_1 h\n', encoding='utf-8')
        (self.root / 'Sub/S10s2.lean').write_text('theorem solution : A ↔ B := ⟨fun h => h, fun h => h⟩\n', encoding='utf-8')
        self.assertEqual(lean_desk.unvetted_equivs(self.s), ['Sub.S10s1', 'Sub.S10s2'])
        notes = lean_desk.vet_equivs_static(self.s)
        c, b = self.s['claims']['A10.claim_1'], self.s['claims']['A10s1.claim_1']
        self.assertEqual((c['equiv'], b['equiv']), ([], []))
        self.assertEqual(c['vacuous_equiv'][0]['module'], 'Sub.S10s1')
        self.assertNotIn('ai_equiv', c)                                  # 重新排进等价队列
        self.assertEqual([n[0] for n in notes], [11])                    # 只给原形式化写进度，第二版不写
        self.assertIn('空洞', notes[0][1])
        self.assertFalse(ci.equivalent(c, self.s['claims']))
        self.assertTrue(ci.equivalent(self.s['claims']['A10.claim_2'], self.s['claims']))   # 没借反例的不动
        self.assertEqual(lean_desk.unvetted_equivs(self.s), ['Sub.S10s2'])

    def test_participant_equiv_without_module_is_audited_and_its_author_told(self):
        # 参与者用 equiv 交的等价以前没记 module（证明在 Sub.S<issue>）：照样补查、作废，第二版作者收到通知
        e = lambda other: dict(other=other, user='bob', issue=77, at='2026-12-15T09:00:00Z')
        self.s['forms']['A10s3'] = dict(id='A10s3', user='bob', issue=70, second_of='A10.claim_3', at='2026-12-15T08:00:00Z')
        self.s['forms']['A10']['at'] = '2026-12-15T07:00:00Z'   # 交一份审一份之后交的，不在清仓批次里
        self.s['claims']['A10.claim_3'] = dict(id='A10.claim_3', form='A10', user='alice', status='refuted', result=dict(issue=13),
                                               equiv=[e('A10s3.claim_1')])
        self.s['claims']['A10s3.claim_1'] = dict(id='A10s3.claim_1', form='A10s3', user='bob', status='second', equiv=[e('A10.claim_3')])
        (self.root / 'Sub/S77.lean').write_text('theorem solution : A ↔ B := iff_of_false Audit.A10.refute_claim_3 h\n', encoding='utf-8')
        self.assertIn('Sub.S77', lean_desk.unvetted_equivs(self.s))
        notes = {n[0]: n[1] for n in lean_desk.vet_equivs_static(self.s)}
        c = self.s['claims']['A10.claim_3']
        self.assertEqual((c['equiv'], self.s['claims']['A10s3.claim_1']['equiv']), ([], []))
        self.assertTrue(c['vacuous_equiv'][0]['revoked_at'])
        self.assertIn('之前有人给', notes[13])              # 原形式化：不是审计台 AI 证的
        self.assertIn('重新交 `equiv`', notes[13])          # 不在清仓批次：等参与者重交，不说 AI 会重证
        self.assertIn('复核分暂时撤回', notes[70])          # 第二版作者也知道
        self.assertIn('equiv A10.claim_3 A10s3.claim_1', notes[70])
        self.assertIn('A10s3', self.s['forms'])             # 第二版本身不删
        self.assertNotIn('Sub.S77', lean_desk.unvetted_equivs(self.s))

    def test_revoked_equiv_on_a_frozen_claim_keeps_it_frozen_and_says_so(self):
        c = self.s['claims']['A10.claim_1']
        c['status'] = 'frozen'
        notes = lean_desk.revoke_equiv(self.s, 'Sub.S10s1', '空洞等价：iff_of_false')
        self.assertEqual(c['status'], 'frozen')
        self.assertIn('冻结不变', notes[0][1])
        self.assertNotIn('裁判', notes[0][1])

    def test_helper_named_like_attached_proof_is_not_a_leak(self):
        self.assertEqual(lean_check.equiv_guard_problems('theorem prove_claim_1 : True := trivial\n'), [])
        self.assertTrue(lean_check.equiv_guard_problems('exact Audit.A10.prove_claim_1'))

    def test_lean_audit_result_revokes_or_marks_vetted(self):
        notes = lean_desk.apply_ai(self.s, dict(kind='equiv_audit', results={'Sub.S10s1': '空洞等价：iff_of_false', 'Sub.S10s2': None}))
        self.assertEqual(self.s['claims']['A10.claim_1']['equiv'], [])
        self.assertTrue(all(e['nv'] for k in ('A10.claim_2', 'A10s2.claim_1') for e in self.s['claims'][k]['equiv']))
        self.assertEqual(lean_desk.unvetted_equivs(self.s), [])
        self.assertEqual(len(notes), 1)

    def test_audit_equivs_maps_errors_to_modules_and_skips_when_inconclusive(self):
        for m in ('S10s1', 'S10s2', 'S10s3'):
            (self.root / f'Sub/{m}.lean').write_text('theorem solution : A ↔ B := x\n', encoding='utf-8')
            olean = self.root / '.lake/build/lib/lean/Sub' / f'{m}.olean'
            olean.parent.mkdir(parents=True, exist_ok=True)
            olean.write_text('')
        mods = ['Sub.S10s1', 'Sub.S10s2', 'Sub.S10s3']

        def fake(errors, done=True):
            def run(args, seconds):
                if args[:2] == ['lake', 'build']:
                    return 0, '', False
                text = (self.root / args[-1]).read_text(encoding='utf-8').splitlines()
                at = lambda m: next(i for i, l in enumerate(text, 1) if f'`{m} ' in l)
                log = ''.join(f'.check/equiv_audit.lean:{at(m)}:0: error: {e}\n' for m, e in errors.items())
                return (1 if errors else 0), log + ('DESK_EQUIV_AUDIT_DONE\n' if done else ''), False
            return run
        with mock.patch.object(lean_check, '_run', fake({'Sub.S10s1': '空洞等价（正向未用到前提）',
                                                          'Sub.S10s3': '(deterministic) timeout at whnf, maximum number of heartbeats'})):
            r = lean_check.audit_equivs(mods)
        self.assertEqual(r, ({'Sub.S10s1': '空洞等价（正向未用到前提）', 'Sub.S10s2': None}, ['Sub.S10s3']))   # 心跳超时不算空洞
        with mock.patch.object(lean_check, '_run', fake({}, done=False)):          # 中途崩了：一个都不当成没问题
            self.assertEqual(lean_check.audit_equivs(mods), ({}, mods))
        with mock.patch.object(lean_check, '_run', lambda a, t: (1, 'x.lean:1:0: error: unknown module\nDESK_EQUIV_AUDIT_DONE\n', False)):
            self.assertEqual(lean_check.audit_equivs(mods), ({}, mods))           # 导入失败：不下结论

    def test_unsure_modules_move_back_then_get_reproved(self):
        lean_desk.apply_ai(self.s, dict(kind='equiv_audit', results={}, unsure=['Sub.S10s1']))
        self.assertEqual(lean_desk.unvetted_equivs(self.s), ['Sub.S10s2', 'Sub.S10s1'])     # 查不成的往后排
        for _ in range(lean_desk.EQUIV_AUDIT_TRIES - 1):
            notes = lean_desk.apply_ai(self.s, dict(kind='equiv_audit', results={}, unsure=['Sub.S10s1']))
        c = self.s['claims']['A10.claim_1']
        self.assertFalse(ci.equivalent(c, self.s['claims']))                                # 一直没过检查器：不算确认
        self.assertNotIn('ai_equiv', c)                                                     # 回到等价队列重新证
        self.assertIn('没能按现在的规则查完', notes[0][1])

    def test_old_equivalences_are_audited_before_new_ones(self):
        self.s['claims']['A10.claim_1']['equiv'][0]['at'] = '2026-12-15T00:00:00Z'
        self.s['claims']['A10s1.claim_1']['equiv'][0]['at'] = '2026-12-15T00:00:00Z'
        for k in ('A10.claim_2', 'A10s2.claim_1'):
            self.s['claims'][k]['equiv'][0].pop('at')
        self.assertEqual(lean_desk.unvetted_equivs(self.s), ['Sub.S10s2', 'Sub.S10s1'])


class JudgeChecked(unittest.TestCase):
    def test_judge_on_checked_claim_backfills_without_unpublishing_or_overriding(self):
        s = dict(forms={'A1': dict(id='A1', user='a', issue=1), 'A1s1': dict(id='A1s1', user='desk-ai', issue=1, second_of='A1.claim_1')},
                 claims={'A1.claim_1': dict(id='A1.claim_1', form='A1', user='a', status='refuted', result=dict(issue=2),
                                            equiv=[dict(other='A1s1.claim_1', user='desk-ai')], checked=dict(user='m', at='2026-12-01T00:00:00Z'),
                                            severity='实质性'),
                         'A1s1.claim_1': dict(id='A1s1.claim_1', form='A1s1', user='desk-ai', status='second', equiv=[])})
        v = dict(kind='judge', claim='A1.claim_1', severity='笔误', agree=True, recompute=dict(ok=False), version=dict(ok=True))
        with mock.patch.object(lean_desk, 'confirmed', lambda c, s: True):
            notes = lean_desk.apply_ai(s, v)
        c = s['claims']['A1.claim_1']
        self.assertEqual(c['severity'], '实质性')
        self.assertEqual(c['judge']['severity'], '笔误')
        self.assertNotIn('不进问题页', notes[0][1])
        self.assertIn('公示状态不变', notes[0][1])
        self.assertTrue(ci.published(c, s['claims']))


if __name__ == '__main__':
    unittest.main()


class LeanAttachment(unittest.TestCase):
    """GitHub 不收 .lean 附件：认 .lean.txt / .lean.json，附件优先于示例代码块，不把 JSON 附件当 Lean。"""
    def test_picks_lean_attachment(self):
        body = ('[m.json](https://github.com/user-attachments/files/8/m.json)\n'
                '[c.lean.txt](https://github.com/user-attachments/files/9/c.lean.txt)\n'
                '```lean\nimport Mathlib\n```\n')
        self.assertEqual(lean_desk.lean_text(body, 'u', lambda u: u), 'https://github.com/user-attachments/files/9/c.lean.txt')
        body2 = body.replace('c.lean.txt', 'c.lean.json')
        self.assertTrue(lean_desk.lean_text(body2, 'u', lambda u: u).endswith('c.lean.json'))
        self.assertEqual(lean_desk.lean_text('[m.json](https://github.com/user-attachments/files/8/m.json)\n```lean\nX\n```', 'u', lambda u: 'no'), 'X')


class Notify(unittest.TestCase):
    def test_human_problem_notifies_formaliser_once(self):
        s = dict(forms={'A1': dict(id='A1', user='wang', issue=10, paper='p')},
                 claims={'A1.claim_1': dict(id='A1.claim_1', form='A1', status='disputed',
                                            reviews=[dict(user='geng', issue=20, verdict='problem', note='只查了有限范围', at='t1')]),
                         'A1.claim_2': dict(id='A1.claim_2', form='A1', status='disputed',
                                            reviews=[dict(user='desk-ai', issue=10, verdict='problem', note='x', at='t1')]),
                         'A1.claim_3': dict(id='A1.claim_3', form='A1', status='frozen', reviews=[])})
        notes = lean_desk.notify(s)
        self.assertEqual(len(notes), 1)
        issue, text = notes[0]
        self.assertEqual(issue, 10)
        self.assertNotIn('@', text)   # 不 @ 人：@ 会发邮件，参与者靠 mine 看待办
        self.assertIn('A1.claim_1', text)
        self.assertNotIn('A1.claim_2', text)          # 审计台 AI 的审核已经评论过
        self.assertEqual(lean_desk.notify(s), [])     # 同一次判定只通知一次
        s['claims']['A1.claim_1']['reviews'].append(dict(user='zhang', issue=30, verdict='problem', note='y', at='t2'))
        self.assertEqual(len(lean_desk.notify(s)), 1)  # 新的判定再通知


SECOND = '```lean\nimport Mathlib\n\ndef claim_1 : Prop := ∀ m : ℕ, m * m < 10\n```'
COPIED = '```lean\nimport Mathlib\n\n-- 照抄\ndef claim_1 : Prop :=\n  ∀ n : ℕ, n ^ 2 < 10\n```'
PROOF = '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```'


class PeerSecond(FlowBase):
    """交一份审一份：第二版派给别的参与者盲写，等价由参与者证，审计台 AI 不再写第二版。"""

    def refuted(self):
        """alice 交形式化，AI 审核冻结，alice 证伪 claim_2：这条要第二版。"""
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('review A10', review_body(claim_1=dict(OK_REVIEW), claim_2=dict(OK_REVIEW)), 'x', 11)
        self.act('refute A10.claim_2', PROOF, 'alice', 12)
        self.assertEqual(self.claim('A10.claim_2')['status'], 'refuted')

    def test_duty_second_equiv_and_peer_credit(self):
        self.refuted()
        # 自己的论文不派给自己
        self.assertIn('没有能派给你的复核', self.act('duty', '', 'alice', 20, cmd='duty'))
        msg = self.act('duty', '', 'bob', 21, cmd='duty')
        self.assertIn('A10.claim_2', msg)
        self.assertNotIn('∀ n', msg)   # 只给原文和编号，不给原版 Lean
        self.assertEqual(ci.load(lean_desk.DUTIES, {})['A10.claim_2']['user'], 'bob')
        # 只收派给你的
        self.assertIn('没有派给你', self.act('second A10.claim_2', SECOND, 'carol', 22))
        self.assertIn('def claim_1', self.act('second A10.claim_2', '```lean\nimport Mathlib\n```', 'bob', 23))
        self.assertIn('一模一样', self.act('second A10.claim_2', COPIED, 'bob', 23))
        msg = self.act('second A10.claim_2', SECOND, 'bob', 24)
        self.assertIn('A10s2.claim_1', msg)
        self.assertIn('equiv A10.claim_2 A10s2.claim_1', msg)
        s = lean_desk.state()
        self.assertEqual((s['forms']['A10s2']['user'], s['forms']['A10s2']['second_of']), ('bob', 'A10.claim_2'))
        self.assertTrue((Path(self.tmp.name) / 'lean/Audit/A10s2.lean').exists())
        self.assertEqual(ci.load(lean_desk.DUTIES, {}), {})
        self.assertIn('已经有第二版', self.act('second A10.claim_2', SECOND, 'bob', 25))
        # 还没证等价：不确认，没有复核分
        self.assertFalse(lean_desk.confirmed(self.claim('A10.claim_2'), lean_desk.state()))
        self.assertFalse([r for r in lean_desk.credits(lean_desk.state()) if r['kind'] == 'peer'])
        # bob 证出等价：Lean 确认，bob 拿复核分（每篇一次），alice 拿找到问题的基础分
        self.assertIn('算独立的双人形式化', self.act('equiv A10.claim_2 A10s2.claim_1', PROOF, 'bob', 26))
        s = lean_desk.state()
        self.assertTrue(lean_desk.confirmed(self.claim('A10.claim_2'), s))
        rows = {(r['user'], r['kind']): r['points'] for r in lean_desk.credits(s)}
        self.assertEqual(rows[('bob', 'peer')], ci.LEAN_POINTS['peer'])
        self.assertEqual(rows[('alice', 'problem_misprint')], ci.LEAN_POINTS['problem_misprint'])

    def test_people_who_saw_the_lean_cannot_review(self):
        self.refuted()
        self.act('prove A10.claim_1', PROOF, 'dave', 13)    # 非审计包规则下证明不要第二版；dave 看过这篇的 Lean
        self.assertIn('没有能派给你的复核', self.act('duty', '', 'dave', 20, cmd='duty'))
        # 派给 dave 也不收（手工塞的派活）
        ci.save(lean_desk.DUTIES, {'A10.claim_2': dict(user='dave', at=ci.now(), issue=1, paper='2501.00001')})
        self.assertIn('不能当它的复核人', self.act('second A10.claim_2', SECOND, 'dave', 21))

    def test_duty_expires_and_goes_to_someone_else(self):
        self.refuted()
        ci.save(lean_desk.DUTIES, {'A10.claim_2': dict(user='bob', at='2026-01-01T00:00:00Z', issue=1, paper='2501.00001')})
        self.assertIn('没有派给你', self.act('second A10.claim_2', SECOND, 'bob', 20))
        self.assertIn('A10.claim_2', self.act('duty', '', 'carol', 21, cmd='duty'))

    def test_claim_also_assigns_a_duty(self):
        self.refuted()
        ci.save('tasks.json', [dict(id='2501.00009')])
        with mock.patch.dict(os.environ, dict(ISSUE_TITLE='claim 2501.00009', ISSUE_BODY='', ISSUE_USER='bob', ISSUE_NUMBER='30')):
            ci.claim()
        msg = (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8')
        self.assertIn('已领取', msg)
        self.assertIn('交一份审一份', msg)
        self.assertIn('"duties": ["A10.claim_2"]', msg)

    def test_desk_ai_only_auto_equivs_peer_seconds_and_waits_before_judging(self):
        import ai_desk
        self.refuted()
        s = lean_desk.state()
        _, seconds, _, hunts, _, differs = ai_desk.todo(s)
        self.assertEqual((seconds, hunts), ([], []))   # 不再用大模型写第二版、找反例
        self.act('duty', '', 'bob', 20, cmd='duty')
        self.act('second A10.claim_2', SECOND, 'bob', 21)
        s = lean_desk.state()
        self.assertEqual([c['id'] for c in ai_desk.todo(s)[1]], ['A10.claim_2'])   # 自动等价可以试
        e = ai_desk._run_equiv(s, 'A10.claim_2', 'A10s2', [lambda *a, **k: self.fail('不该调模型')], '',
                               lambda *a: dict(ok=False, errors=['x']))
        self.assertFalse(e['ok'])
        s['claims']['A10.claim_2']['ai_equiv'] = dict(tries=3)
        self.assertEqual(ai_desk.todo(s)[5], [])   # 宽限期内不裁判
        s['forms']['A10s2']['at'] = '2026-01-01T00:00:00Z'
        self.assertEqual([c['id'] for c in ai_desk.todo(s)[5]], ['A10.claim_2'])

    def test_equiv_between_same_persons_versions_is_refused_and_does_not_block(self):
        self.refuted()
        self.act('formalise 2501.00001', FORM, 'alice', 20)   # alice 重交一份新版
        self.assertIn('同一个人', self.act('equiv A20.claim_2 A10.claim_2', PROOF, 'mallory', 21))
        self.assertIn('A10.claim_2', self.act('duty', '', 'bob', 22, cmd='duty'))

    def test_misformal_reporter_and_lease_holder_cannot_review(self):
        self.refuted()
        s = lean_desk.state()
        s['claims']['A10.claim_1']['reports'].append(dict(user='rita', status='rejected'))
        ci.save(lean_desk.STATE, s)
        ci.save('claims.json', {'2501.00001': dict(status='claimed', user='lena', at=ci.now(), issue=3)})
        self.assertIn('没有能派给你的复核', self.act('duty', '', 'rita', 20, cmd='duty'))
        self.assertIn('没有能派给你的复核', self.act('duty', '', 'lena', 21, cmd='duty'))

    def test_unclear_ai_second_is_reassigned_and_overwritten(self):
        self.refuted()
        s = lean_desk.state()
        s['forms']['A10s2'] = dict(id='A10s2', paper='2501.00001', user=lean_desk.AI_USER, issue=10, version='v2', skipped=[],
                                   second_of='A10.claim_2', at='2026-01-01T00:00:00Z')
        s['claims']['A10s2.claim_1'] = dict(id='A10s2.claim_1', form='A10s2', paper='2501.00001', user=lean_desk.AI_USER,
                                            label='Lemma 2', original='', plain='', status='second', reviews=[], equiv=[],
                                            reports=[], result=None)
        s['claims']['A10.claim_2'].update(differ=dict(outcome='unclear'), second_redone='2026-01-02T00:00:00Z')
        ci.save(lean_desk.STATE, s)
        self.assertIn('A10.claim_2', self.act('duty', '', 'bob', 20, cmd='duty'))
        self.assertIn('A10s2.claim_1', self.act('second A10.claim_2', SECOND, 'bob', 21))
        s = lean_desk.state()
        self.assertEqual(s['forms']['A10s2']['user'], 'bob')
        self.assertNotIn('differ', s['claims']['A10.claim_2'])
        self.assertNotIn('second_redone', s['claims']['A10.claim_2'])   # 参与者的版本判不出时还能再派一次

    def test_copy_check_stops_before_set_option(self):
        orig = 'import Mathlib\n\ndef claim_1 : Prop := ∀ n : ℕ, n < n + 1\n\nset_option maxHeartbeats 400000 in\ntheorem x : True := trivial\n'
        self.assertEqual(lean_desk._claim_def(orig, 'claim_1'), ': Prop := ∀ n : ℕ, n < n + 1')

    def test_third_party_equiv_on_a_second_counts_as_seeing_the_original(self):
        self.refuted()
        self.act('duty', '', 'bob', 20, cmd='duty')
        self.act('second A10.claim_2', SECOND, 'bob', 21)
        self.act('equiv A10.claim_2 A10s2.claim_1', PROOF, 'eve', 22)   # eve 替 bob 证：她看过原版
        s = lean_desk.state()
        self.assertFalse(lean_desk.peer_eligible(s, s['claims']['A10.claim_1'], 'eve', {}))
        self.assertTrue(lean_desk.peer_eligible(s, s['claims']['A10.claim_1'], 'bob', {}))


ONE_SHOT_FORM = FORM.replace('def claim_2 : Prop := ∀ n : ℕ, n ^ 2 < 10',
                             'def claim_2 : Prop := ∀ n : ℕ, n ^ 2 < 10\n\n'
                             'theorem refute_claim_2 : ¬ claim_2 := fun h => absurd (h 4) (by norm_num)')
SECOND_1 = '```lean\nimport Mathlib\n\ndef claim_1 : Prop := ∀ m : ℕ, 2 ≤ m → ∃ q, q.Prime ∧ q ∣ m\n```'


class PeerFreeze(FlowBase):
    """PR2：陈述交上来整篇派给别人盲写，两版 Lean 证出等价就冻结；AI 只兜底（24 小时）和公示前复核证伪的命题。"""

    def test_whole_paper_duty_then_equiv_freezes_and_refutation_gets_a_gate_review(self):
        import ai_desk
        self.act('formalise 2501.00001', ONE_SHOT_FORM, 'alice', 10)
        self.assertIn('整篇派给另一位参与者', (Path(self.tmp.name) / 'comment.md').read_text(encoding='utf-8'))
        s = lean_desk.state()
        self.assertEqual(ai_desk.todo(s)[0], [])   # 刚交的不排 AI 审核
        msg = self.act('duty', '', 'bob', 11, cmd='duty')
        self.assertIn('A10.claim_1', msg)
        self.assertIn('A10.claim_2', msg)          # 整篇派
        self.act('second A10.claim_1', SECOND_1, 'bob', 12)
        self.act('second A10.claim_2', SECOND, 'bob', 13)
        self.assertEqual(self.claim('A10.claim_1')['status'], 'pending')
        self.assertIn('现在冻结了', self.act('equiv A10.claim_1 A10s1.claim_1', PROOF, 'bob', 14))
        self.assertEqual(self.claim('A10.claim_1')['status'], 'frozen')
        self.act('equiv A10.claim_2 A10s2.claim_1', PROOF, 'bob', 15)
        c = self.claim('A10.claim_2')
        self.assertEqual(c['status'], 'refuted')     # 附带的证伪随冻结生效
        s = lean_desk.state()
        self.assertTrue(lean_desk.confirmed(c, s))
        self.assertEqual([(r['user'], r['status'], r.get('auto')) for r in c['reports']], [(lean_desk.AI_USER, 'open', True)])
        self.assertEqual([x['id'] for x in ai_desk.misformal_todo(s)], ['A10.claim_2'])
        # 两家都判一致：报告关掉，记一条 AI ok 审核，不发评论
        ok = dict(verdict='ok', checklist=OK, readback='对所有自然数 n，n 的平方小于 10。', note='一致')
        notes = lean_desk.apply_misformal(s, s['claims']['A10.claim_2'], dict(reviews=[ok, ok]))
        self.assertEqual(notes, [])
        self.assertTrue(lean_desk.ai_reviewed_ok(s['claims']['A10.claim_2']))
        self.assertEqual(lean_desk.open_gate_reviews(s), [])   # 不重复开
        self.assertEqual(sum(1 for r in s['claims']['A10.claim_2']['reports'] if r.get('auto')), 1)
        rows = {(r['user'], r['kind']) for r in lean_desk.credits(s)}
        self.assertIn(('bob', 'peer'), rows)

    def test_gate_review_retires_when_both_models_say_misformalised(self):
        self.act('formalise 2501.00001', ONE_SHOT_FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        self.act('second A10.claim_2', SECOND, 'bob', 13)
        self.act('equiv A10.claim_2 A10s2.claim_1', PROOF, 'bob', 15)
        s = lean_desk.state()
        bad = dict(verdict='problem', checklist=dict(OK, as_printed=False), readback='x', note='原文是 n^2 < 100')
        notes = lean_desk.apply_misformal(s, s['claims']['A10.claim_2'], dict(reviews=[bad, bad]))
        self.assertEqual(s['claims']['A10.claim_2']['status'], 'retired')
        self.assertTrue(any('公示前' in n[1] for n in notes))

    def test_ai_review_only_after_24h_without_a_second(self):
        import ai_desk
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        s = lean_desk.state()
        s['forms']['A10']['at'] = '2026-01-01T00:00:00Z'
        self.assertEqual([f['id'] for f in ai_desk.todo(s)[0]], ['A10'])
        s['forms']['A10s1'] = dict(id='A10s1', paper='2501.00001', user='bob', second_of='A10.claim_1', at=ci.now())
        s['forms']['A10s2'] = dict(id='A10s2', paper='2501.00001', user='bob', second_of='A10.claim_2', at=ci.now())
        self.assertEqual(ai_desk.todo(s)[0], [])   # 有人在复核就不兜底

    def test_open_duty_holds_off_the_fallback_and_due_forms_are_not_assigned(self):
        """派出去、还在租期里的复核不被 AI 兜底抢先；租期过了才兜底。已经到兜底时间的形式化不再派人。"""
        import datetime as dt
        ago = lambda h: (dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=h)).strftime('%Y-%m-%dT%H:%M:%SZ')
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        duties = ci.load(lean_desk.DUTIES, {})
        self.assertTrue(duties)
        s = lean_desk.state()
        s['forms']['A10']['at'] = ago(30)
        self.assertNotIn('A10', lean_desk.review_due_forms(s))           # bob 还在写
        for d in duties.values():
            d['at'] = ago(lean_desk.DUTY_HOURS + 1)
        ci.save(lean_desk.DUTIES, duties)
        self.assertIn('A10', lean_desk.review_due_forms(s))              # 租期过了：AI 兜底
        self.assertFalse([c for c in lean_desk.duty_pool(s, {}) if c['form'] == 'A10'])   # 到期的不再派人

    def test_backlog_before_cutoff_goes_to_desk_ai(self):
        """一次性清仓：截止前交的形式化，待审的立刻 AI 审核，证伪的由 AI 写第二版、调模型证等价，不派人；
        已经派出去的复核照旧、AI 不抢。截止后交的照旧交一份审一份。"""
        import ai_desk
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        s = lean_desk.state()
        s['claims']['A10.claim_2'].update(status='refuted', result=dict(kind='refute', user='alice', issue=10, at=ci.now(),
                                                                          module='Sub.S10', name='refute_claim_2'))
        self.assertNotIn('A10', lean_desk.review_due_forms(s, {}))          # 截止后交的：等 24 小时
        self.assertFalse(ai_desk.llm_equiv(s, 'A10.claim_2'))
        with mock.patch.object(lean_desk, 'PEER_CUTOFF', '2999-01-01T00:00:00Z'):
            c1, c2 = s['claims']['A10.claim_1'], s['claims']['A10.claim_2']
            self.assertTrue(lean_desk.legacy(s, c1))
            self.assertIn('A10', lean_desk.review_due_forms(s, {}))         # 立刻审，不等 24 小时
            self.assertFalse(lean_desk.needs_second(c1, s))                 # 待审的照老办法由 AI 审核冻结
            self.assertEqual(lean_desk.duty_pool(s, {}), [])                # 不派人
            self.assertTrue(ai_desk.llm_equiv(s, 'A10.claim_2'))
            with mock.patch.object(lean_desk, 'load_duties', lambda s=None: {}):
                forms, seconds = ai_desk.todo(s)[:2]
            self.assertEqual([f['id'] for f in forms], ['A10'])
            self.assertEqual([c['id'] for c in seconds], ['A10.claim_2'])  # AI 盲写第二版
            duty = {'A10.claim_2': dict(user='bob', at=ci.now(), issue=11, paper='2501.00001')}
            with mock.patch.object(lean_desk, 'load_duties', lambda s=None: duty):
                self.assertEqual(ai_desk.todo(s)[1], [])                    # 派出去还在租期里：AI 不抢
            o = lean_desk.claim_owners(s, {})['owners']
            self.assertEqual(o['A10.claim_1'], ['desk-ai', 'clear_review'])
            self.assertEqual(o['A10.claim_2'], ['desk-ai', 'clear_second'])
            self.assertEqual(lean_desk.claim_owners(s, duty)['owners']['A10.claim_2'], ['bob', 'duty'])

    def test_duty_on_backlog_pending_claim_stays_valid(self):
        """清仓前已经派出去的复核（待审命题）照旧有效：AI 不抢审，复核人交的第二版照收。不 mock load_duties。"""
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')                 # 截止前（清仓前）派出去的
        with mock.patch.object(lean_desk, 'PEER_CUTOFF', '2999-01-01T00:00:00Z'):
            s = lean_desk.state()
            duties = lean_desk.load_duties(s)
            self.assertIn('A10.claim_1', duties)                     # 没被收回
            self.assertNotIn('A10', lean_desk.review_due_forms(s))   # 有人在写：AI 不抢
            self.assertEqual(lean_desk.claim_owners(s, duties)['owners']['A10.claim_1'], ['bob', 'duty'])
            self.act('second A10.claim_1', SECOND_1, 'bob', 12)
            self.assertIn('A10s1', lean_desk.state()['forms'])      # 第二版照收

    def test_backlog_form_waits_while_a_reviewer_is_still_writing(self):
        """清仓批次：复核人交了 claim_1 的第二版、claim_2 还在他手里：AI 不审整份（会把 claim_2 一起冻结）；
        claim_1 照旧试等价。租期过了才清仓审核。"""
        import ai_desk
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        with mock.patch.object(lean_desk, 'PEER_CUTOFF', '2999-01-01T00:00:00Z'):
            self.act('second A10.claim_1', SECOND_1, 'bob', 12)
            s = lean_desk.state()
            duties = lean_desk.load_duties(s)
            self.assertEqual(sorted(duties), ['A10.claim_2'])
            self.assertNotIn('A10', lean_desk.review_due_forms(s))
            self.assertIn('A10.claim_1', [c['id'] for c in ai_desk.todo(s)[1]])   # 交上来的第二版照旧试等价
            self.assertIn('A10', lean_desk.review_due_forms(s, {}, hold=False))
            self.assertNotIn('A10', lean_desk.review_due_forms(s, {}))         # 租期过了，但第二版刚交、等证等价
            s['forms']['A10s1']['at'] = '2026-01-01T00:00:00Z'
            self.assertIn('A10', lean_desk.review_due_forms(s, {}))            # 租期过了、第二版也放了 24 小时：清仓审核

    def test_cutoff_mirrors_agree(self):
        import desk
        here = Path(__file__).resolve().parent   # FlowBase 把 lean_desk.PEER_CUTOFF 挪走了：对源文件里写的值
        self.assertIn(f"PEER_CUTOFF = '{desk.PEER_CUTOFF}'", (here / 'lean_desk.py').read_text(encoding='utf-8'))
        self.assertIn(f"export const PEER_CUTOFF = '{desk.PEER_CUTOFF}'", (here.parent / 'web/src/lib/aiTodo.ts').read_text(encoding='utf-8'))

    def test_fallback_boundary_is_24_hours(self):
        import datetime as dt
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        s = lean_desk.state()
        ago = lambda h: (dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=h)).strftime('%Y-%m-%dT%H:%M:%SZ')
        s['forms']['A10']['at'] = ago(23)
        self.assertNotIn('A10', lean_desk.review_due_forms(s))
        s['forms']['A10']['at'] = ago(25)
        self.assertIn('A10', lean_desk.review_due_forms(s))

    def test_differ_on_pending_claim_sends_it_back_to_the_formaliser(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        self.act('second A10.claim_1', SECOND_1, 'bob', 12)
        s = lean_desk.state()
        c = s['claims']['A10.claim_1']
        v = dict(verdicts=[dict(equivalent=False, matches='second', difference='原文要求 n > 1'),
                           dict(equivalent=False, matches='second', difference='漏了 n > 1')])
        notes = lean_desk.apply_differ(s, c, v, 1, write=False)
        self.assertEqual(c['status'], 'disputed')
        self.assertTrue(any('disputed' in n[1] for n in notes))

    def _peer_refuted(self):
        self.act('formalise 2501.00001', ONE_SHOT_FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        self.act('second A10.claim_2', SECOND, 'bob', 13)
        self.act('equiv A10.claim_2 A10s2.claim_1', PROOF, 'bob', 15)

    def test_gate_without_verdict_escalates_once_then_maintainer_passes_it(self):
        self._peer_refuted()
        s = lean_desk.state()
        c = s['claims']['A10.claim_2']
        self.assertFalse(any(r['kind'].startswith('problem') for r in lean_desk.credits(s)))   # 复核过了再给分
        split = [dict(verdict='problem', checklist=dict(OK, as_printed=False), readback='x', note='a'), dict(verdict='unclear')]
        for _ in range(3):
            lean_desk.apply_misformal(s, c, dict(reviews=split))
        notes = lean_desk.open_gate_reviews(s)
        self.assertEqual(len(notes), 1)
        self.assertIn('/faithful A10.claim_2', notes[0][1])
        self.assertEqual(lean_desk.open_gate_reviews(s), [])   # 只请一次
        ci.save(lean_desk.STATE, s)
        self.act('formalise 2501.00001', '', 'boss', 10, cmd='maintain', comment='/faithful A10.claim_2')
        s = lean_desk.state()
        c = s['claims']['A10.claim_2']
        self.assertTrue(lean_desk.ai_reviewed_ok(c))
        self.assertFalse(any(r['status'] == 'open' for r in c['reports']))
        self.assertTrue(any(r['kind'].startswith('problem') for r in lean_desk.credits(s)))

    def test_human_report_is_accepted_before_the_auto_one(self):
        self._peer_refuted()
        s = lean_desk.state()
        c = s['claims']['A10.claim_2']
        c['reports'].append(dict(user='carol', issue=99, at=ci.now(), status='open'))
        bad = dict(verdict='problem', checklist=dict(OK, as_printed=False), readback='x', note='原文是 n^2 < 100')
        lean_desk.apply_misformal(s, c, dict(reviews=[bad, bad]))
        self.assertEqual({r['user']: r['status'] for r in c['reports']}, {'carol': 'accepted', lean_desk.AI_USER: 'duplicate'})

    def test_equiv_with_another_submission_does_not_freeze(self):
        """只认派来的盲写第二版：小号原样抄一份交 formalise 再证等价，不能绕过复核冻结。"""
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        s = lean_desk.state()   # 小号的接力形式化：直接造一份同篇的提交，原样抄 claim_1
        s['forms']['A11'] = dict(s['forms']['A10'], id='A11', user='mallory', issue=11)
        s['claims']['A11.claim_1'] = dict(s['claims']['A10.claim_1'], id='A11.claim_1', form='A11', user='mallory', equiv=[], reviews=[])
        ci.save(lean_desk.STATE, s)
        self.act('equiv A10.claim_1 A11.claim_1', PROOF, 'mallory', 12)
        self.assertEqual(len(self.claim('A10.claim_1')['equiv']), 1)   # 等价本身记下了
        self.assertEqual(self.claim('A10.claim_1')['status'], 'pending')
        self.assertEqual(self.claim('A11.claim_1')['status'], 'pending')
        s = lean_desk.state()   # 也挤不出复核：还在派活池里
        self.assertIn('A10.claim_1', {c['id'] for c in lean_desk.duty_pool(s, {})})

    def test_pending_with_second_is_auto_equived_refereed_and_eventually_reviewed(self):
        import ai_desk
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('duty', '', 'bob', 11, cmd='duty')
        self.act('second A10.claim_1', SECOND_1, 'bob', 12)
        s = lean_desk.state()
        _, seconds, _, _, _, differs = ai_desk.todo(s)
        self.assertIn('A10.claim_1', [c['id'] for c in seconds])          # 自动等价会试
        s['claims']['A10.claim_1']['ai_equiv'] = dict(tries=9)
        s['forms']['A10s1']['at'] = '2026-01-01T00:00:00Z'
        _, _, _, _, _, differs = ai_desk.todo(s)
        self.assertIn('A10.claim_1', [c['id'] for c in differs])           # 宽限期过了交裁判
        s['forms']['A10']['at'] = '2026-01-01T00:00:00Z'
        self.assertNotIn('A10', lean_desk.review_due_forms(s))              # bob 手里还有 claim_2：整份先不审
        self.assertIn('A10', lean_desk.review_due_forms(s, {}))             # 租期过了：第二版也超过 24 小时，AI 兜底审核
        self.assertIn('A10', lean_desk.review_due_forms(s, hold=False))     # 到时间了：不再派人
        self.assertEqual(lean_desk.duty_pool(s, {}), [])

    def test_superseded_pending_form_is_not_handed_out(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.act('formalise 2501.00001', FORM, 'alice', 11)
        s = lean_desk.state()
        self.assertEqual({c['form'] for c in lean_desk.duty_pool(s, {})}, {'A11'})

    def test_mine_shows_gate_review_not_dispute(self):
        """公示前的自动复核报告：mine 不崩、不说「有人提了异议」。有真人报告时照旧说异议。"""
        import desk
        self._peer_refuted()
        s = lean_desk.state()
        def msg():
            rows = desk.mine_rows(s, {}, 'alice')
            rows = [r for part in (rows if isinstance(rows, tuple) else (rows,)) for r in (part if isinstance(part, list) else [])]
            return ' '.join(r.get('message', '') for r in rows if r.get('claim') == 'A10.claim_2')
        self.assertIn('公示前', msg())
        s['claims']['A10.claim_2']['reports'].append(dict(user='carol', issue=99, at=ci.now(), status='open'))
        self.assertIn('异议', msg())
