"""模型榜：自报的模型 / Harness / 推理强度怎么读、怎么统一写法、怎么汇总。"""
import json, os, sys, tempfile, unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import agents  # noqa: E402
import ci  # noqa: E402
import desk  # noqa: E402
import lean_check  # noqa: E402
import lean_desk  # noqa: E402
from test_lean_desk import FORM, OK_REVIEW, review_body  # noqa: E402

U = agents.UNKNOWN


class NormalizeTests(unittest.TestCase):
    def test_model_names_merge_across_spellings(self):
        for raw, want in {
            'openrouter/anthropic/claude-opus-5.5:free': ('claude-opus-5-5', U),
            'Claude-Opus-5.5': ('claude-opus-5-5', U),
            'GPT-6.2-sol xhigh': ('gpt-6.2-sol', 'xhigh'),
            'gpt-6.1-sol (high)': ('gpt-6.1-sol', 'high'),
            'o4-mini-high': ('o4-mini', 'high'),
            'qwen3-max': ('qwen3-max', U),          # max 是模型名的一部分，不当推理强度剥掉
            'step5-thesis/step-5': ('step-5', U),
            'bedrock/deepseek-v4.1-flash': ('deepseek-v4.1-flash', U),
            'meta/muse-ember-1.1:free': ('muse-ember-1.1', U),      # OpenRouter 的写法：网关前缀 + :free
            'meta/muse-ember': ('muse-ember', U),
            '': (U, U), None: (U, U), 'n/a': (U, U),
            '<script>': (U, U),
        }.items():
            with self.subTest(raw=raw):
                self.assertEqual(agents.model(raw), want)

    def test_harness_known_alias_or_other(self):
        self.assertEqual(agents.harness('Claude Code'), 'claude-code')
        self.assertEqual(agents.harness('codex-cli'), 'codex')
        self.assertEqual(agents.harness('my-own-loop'), 'other')
        self.assertEqual(agents.harness(''), U)

    def test_effort_from_field_or_from_model_suffix(self):
        self.assertEqual(agents.normalize(dict(model='gpt-6.2-sol-xhigh'))['effort'], 'xhigh')
        self.assertEqual(agents.normalize(dict(model='gpt-6.2-sol-xhigh', effort='medium'))['effort'], 'medium')
        self.assertEqual(agents.normalize(dict(model='x', effort='turbo'))['effort'], U)

    def test_agent_of_reads_last_tag_and_survives_garbage(self):
        body = 'x\n<!-- desk-agent {"model": "a"} -->\n<!-- desk-agent {"model": "gpt-6.2-sol", "harness": "codex"} -->'
        self.assertEqual(agents.agent_of(body)['model'], 'gpt-6.2-sol')
        self.assertEqual(agents.agent_of('<!-- desk-agent {broken} -->'), agents.normalize({}))
        self.assertEqual(agents.agent_of('no tag'), dict(model=U, harness=U, harness_version=U, effort=U))


class CatalogTests(unittest.TestCase):
    def test_only_catalogued_models_count(self):
        n = lambda m: agents.normalize(dict(model=m))
        self.assertEqual(n('claude-opus-6')['model'], agents.UNKNOWN)          # 编的：记为未报，原文留着
        self.assertEqual(n('claude-opus-6')['model_claimed'], 'claude-opus-6')
        self.assertEqual(n('Gemini 4')['model'], agents.UNKNOWN)               # Gemini 4 有好几个型号：只写系列名不算
        self.assertEqual(n('gemini 4 carbon high')['model'], 'gemini-4-carbon')  # 各型号分开记
        self.assertEqual(n('gemini-neon')['model'], 'gemini-4-neon')
        self.assertEqual(n('gpt-6.3-astra:batch')['model'], 'gpt-6.3-astra')
        self.assertEqual(n('GPT-6.2 Sol xhigh')['model'], 'gpt-6.2-sol')
        self.assertEqual(n('openrouter/deepseek/deepseek-v4.1-flash')['model'], 'deepseek-v4.1-flash')
        self.assertEqual(n('step5-thesis/step-5')['model'], 'step-5')
        self.assertEqual(agents.provider('gemini-4-neon'), 'Google')
        # 收录了、但 Harness 报的是网关写法时不能记成未报（issue #2609：desk.py 认了、机器人却记未报）
        self.assertEqual(n('meta/muse-ember-1.1:free')['model'], 'muse-ember-1.1')
        self.assertEqual(agents.provider('muse-ember-1.1'), 'Meta')   # sync_models 只收认得出开发方的模型
        self.assertTrue(desk.check_model('claude-opus-5.5', json.loads(agents.Path(agents.__file__).with_name('models.json')
                                                          .read_text(encoding='utf-8'))))
        self.assertIsNone(desk.check_model('claude-opus-6', {'models': agents.CATALOG, 'aliases': {}}))

    def test_names_harnesses_actually_report(self):
        """Harness 报上来的是 API 的写法（横线、带日期、带 -thinking），也要归到名单里的型号。"""
        catalog = json.loads((agents.Path(agents.__file__).with_name('models.json')).read_text(encoding='utf-8'))
        for raw, want in {
            'claude-opus-4-5': 'claude-opus-4.5',
            'claude-opus-4-5-20251101': 'claude-opus-4.5',
            'claude-4-5-sonnet': 'claude-sonnet-4.5',
            'claude-opus4-5': 'claude-opus-4.5',
            'claude-opus-5-thinking': 'claude-opus-5',
            'anthropic/claude-opus-4-5': 'claude-opus-4.5',
            'deepseek-v4.1-flash': 'deepseek-v4.1-flash',     # 本来就是名单里的，不许被动
        }.items():
            with self.subTest(raw=raw):
                self.assertEqual(agents.model(raw)[0], want)
                self.assertEqual(desk.check_model(raw, catalog), want)


class ClaimedModelUpgradeTests(unittest.TestCase):
    """名单补录后，历史自报的模型跟着升级：模型榜把那批分记回正式型号（issue #2609）。"""

    def test_known_claims_move_out_of_unreported(self):
        s = {'forms': {'A1': {'agent': dict(model=U, model_claimed='muse-ember-1.1', effort='max',
                                          harness='deepseek-harness')}},
             'claims': {'A1.claim_1': {
                 'reports': [dict(agent=dict(model=U, model_claimed='made-up-model', effort='high'))],
                 'result': dict(agent=dict(model='gpt-6.2-sol', model_claimed='gpt-6.2-sol', effort='xhigh')),
                 'attached': dict(agent=dict(model=U, model_claimed='claude-opus-4-5'))}}}
        self.assertEqual(lean_desk.upgrade_models(s), 2)
        a = s['forms']['A1']['agent']
        self.assertEqual((a['model'], a['effort'], a['harness']), ('muse-ember-1.1', 'max', 'deepseek-harness'))
        self.assertNotIn('model_claimed', a)                                   # 升级后不留旧写法
        self.assertEqual(s['claims']['A1.claim_1']['attached']['agent']['model'], 'claude-opus-4.5')   # 点横写法也认
        self.assertEqual(s['claims']['A1.claim_1']['reports'][0]['agent']['model'], U)   # 名单里还是没有的不动
        self.assertEqual(s['claims']['A1.claim_1']['result']['agent']['model'], 'gpt-6.2-sol')   # 已认得的也不动
        self.assertEqual(lean_desk.upgrade_models(s), 0)                       # 幂等

    def test_state_applies_upgrade_on_load(self):
        s = {'forms': {'A1': {'agent': dict(model=U, model_claimed='muse-ember-1.1')}}, 'claims': {}}
        with mock.patch.object(lean_desk.ci, 'load', lambda name, default=None: json.loads(json.dumps(s))):
            self.assertEqual(lean_desk.state()['forms']['A1']['agent']['model'], 'muse-ember-1.1')


class HarnessTableTests(unittest.TestCase):
    """tools/harnesses.json：每行信号都认得出自己，表里没有的名字留住原文。"""

    def setUp(self):
        self.table = json.loads((agents.Path(agents.__file__).with_name('harnesses.json')).read_text(encoding='utf-8'))

    def test_every_signal_detects_its_row(self):
        for h in self.table['harnesses']:
            for s in h.get('signals') or []:
                keys = [s['env']] if isinstance(s['env'], str) else s['env']
                env = {k: s.get('value') or '1' for k in keys}
                with self.subTest(harness=h['id'], signal=keys):
                    got = desk.detect_agent(env)
                    self.assertEqual((got['harness'], got['harness_signal'], got['harness_confidence']),
                                     (h['id'], '+'.join(keys), s.get('confidence')))

    def test_table_is_consistent(self):
        ids = [h['id'] for h in self.table['harnesses']]
        self.assertEqual(len(ids), len(set(ids)))       # 不重名
        self.assertEqual(ids[-1], 'other')              # other 只放最后兜底
        for h in self.table['harnesses']:
            self.assertIn(h['id'], agents.HARNESSES)
            self.assertTrue(h.get('name'))
        for h in self.table['harnesses']:
            for s in h.get('signals') or []:
                self.assertIn(s.get('confidence'), agents.CONFIDENCES)

    def test_unknown_harness_keeps_raw_name(self):
        a = agents.normalize(dict(harness='my-own-loop'))
        self.assertEqual((a['harness'], a['harness_claimed']), ('other', 'my-own-loop'))
        self.assertNotIn('harness_claimed', agents.normalize(dict(harness='codex')))
        self.assertNotIn('harness_claimed', agents.normalize({}))
        b = agents.normalize(dict(harness='deepseek-harness'))
        self.assertEqual((b['harness'], b.get('harness_claimed')), ('deepseek-harness', None))


class BoardTests(unittest.TestCase):
    def test_rows_columns_matrix_and_unreported(self):
        a = lambda m, h, e=U: dict(model=m, harness=h, harness_version=U, effort=e)
        credits = [
            dict(user='alice', kind='audit', points=5, agent=a('gpt-6.2-sol', 'codex', 'xhigh')),
            dict(user='alice', kind='problem', points=25, agent=a('gpt-6.2-sol', 'codex', 'xhigh')),
            dict(user='bob', kind='main', points=3, agent=a('gpt-6.2-sol', 'cursor', 'medium')),
            dict(user='carol', kind='audit', points=5, agent=a('claude-opus-5-5', 'claude-code')),
            dict(user='dave', kind='audit', points=5),                         # 旧记录：未报
            dict(user='erin', kind='audit', points=0, agent=a('x', 'codex')),     # 没分的不进榜
            dict(user='erin', kind='prove', points=99, source='AI4math'),      # 早期内部流水线：不进榜
            dict(user='fred', kind='audit', points=7, agent=a('claude-opus-6', U)),   # 编的模型名：未报
            dict(user='gina', kind='audit', points=40, agent=a(U, 'codex')),          # 只报了 Harness：不进模型榜
            dict(user='hank', kind='audit', points=2, agent=a('gpt-6.2-sol', U)),     # 只报了模型：不进 Harness 榜
        ]
        b = agents.board(credits)
        top = b['models'][0]
        self.assertEqual((top['name'], top['provider'], top['points'], top['audit'], top['problem'], top['main'], top['users']),
                         ('gpt-6.2-sol', 'OpenAI', 35, 2, 1, 1, 3))
        self.assertEqual(top['efforts'], {'xhigh': 30, 'medium': 3, U: 2})
        self.assertNotIn(U, [r['name'] for r in b['models']])           # 「未报」不是模型，不进排名（40 分也不行）
        self.assertNotIn(U, [r['name'] for r in b['harnesses']])
        self.assertEqual(b['models'][1]['provider'], 'Anthropic')
        self.assertNotIn('efforts', b['models'][1])     # 全是 unknown 就不列
        self.assertEqual([(h['name'], h['points']) for h in b['harnesses']], [('codex', 70), ('claude-code', 5), ('cursor', 3)])
        self.assertEqual([(c['model'], c['harness'], c['points']) for c in b['matrix']],
                         [('gpt-6.2-sol', 'codex', 30), ('claude-opus-5-5', 'claude-code', 5), ('gpt-6.2-sol', 'cursor', 3)])
        self.assertEqual(b['unreported'], dict(points=12, users=2))                 # 两样都没报
        self.assertEqual(b['no_model'], dict(points=52, users=3))                   # 没报模型（含两样都没报）
        self.assertEqual(b['no_harness'], dict(points=14, users=3))
        total = 92                                                                   # 与贡献榜同一份明细
        self.assertEqual(sum(m['points'] for m in b['models']) + b['no_model']['points'], total)
        self.assertEqual(sum(h['points'] for h in b['harnesses']) + b['no_harness']['points'], total)
        json.dumps(b)   # 能写成 JSON（没有 set 漏出来）


class RecordTests(unittest.TestCase):
    """端到端：issue 正文带 desk-agent 标记 → 记录 → lean_credits.json 每行带 agent → data/agents.json。"""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        (root / 'data').mkdir()
        (root / 'lean').mkdir()
        self.patches = [mock.patch.object(ci, 'DATA', root / 'data'), mock.patch.object(ci, 'ROOT', root),
                        mock.patch.object(lean_check, 'LEAN', root / 'lean'),
                        mock.patch.object(lean_check, 'check_formalisation', lambda n, src, claims: dict(ok=True, fault=False, errors=[])),
                        mock.patch.object(lean_check, 'check_solution', lambda n, goal, src, mods: dict(ok=True, fault=False, errors=[])),
                        mock.patch.object(ci, 'paper_version', lambda pid, user, given=None: 'v2'),
                        mock.patch.object(ci, 'say', lambda text, quiet=False: None),
                        mock.patch.object(lean_desk, 'PACKAGE', False)]   # 测模型榜，不测审计包
        for p in self.patches:
            p.start()
        self.out = root / 'out'

    def tearDown(self):
        for p in self.patches:
            p.stop()
        self.tmp.cleanup()

    def act(self, title, body, user, number):
        env = dict(ISSUE_TITLE=title, ISSUE_BODY=body, ISSUE_USER=user, ISSUE_NUMBER=str(number), COMMENT='')
        with mock.patch.dict(os.environ, env):
            lean_desk.check(self.out)
            lean_desk.record(self.out)

    def test_agent_flows_into_credits_and_board(self):
        tag = desk.agent_tag(dict(model='GPT-6.2-sol', harness='codex', effort='xhigh'))
        self.act('formalise 2501.00001', FORM + tag, 'alice', 10)
        s = lean_desk.state()
        self.assertEqual(s['forms']['A10']['agent']['model'], 'gpt-6.2-sol')
        lines, _, _ = lean_desk.review_claims(s, 'A10', json.loads(review_body(claim_1=dict(OK_REVIEW))[8:-4])['claims'],
                                              lean_desk.AI_USER, 11)
        s['forms']['A10']['coverage'] = dict(results=['Theorem 1'], missing=[], main='Theorem 1', at=ci.now())
        s['claims']['A10.claim_2'].update(status='refuted', result=dict(kind='refute', user='alice', issue=10))   # 另一条已证伪
        ci.save(lean_desk.STATE, s)
        # 证明是另一次提交，用的是另一个模型：分记在那次提交的模型上
        self.act('prove A10.claim_1', '```lean\nimport Mathlib\ntheorem solution : True := trivial\n```'
                 + desk.agent_tag(dict(model='claude-opus-5-5', harness='claude-code')), 'alice', 12)
        rows = {r['kind']: r for r in ci.load('lean_credits.json', [])}
        self.assertEqual(rows['audit']['agent']['model'], 'gpt-6.2-sol')     # 审完一篇：记在形式化那次提交上
        self.assertEqual(rows['main']['agent']['model'], 'claude-opus-5-5')   # 主定理：记在证明那次提交上
        b = ci.load('agents.json', {})
        self.assertEqual(sorted(m['name'] for m in b['models']), ['claude-opus-5-5', 'gpt-6.2-sol'])

    def test_submission_without_tag_is_unreported(self):
        self.act('formalise 2501.00001', FORM, 'alice', 10)
        self.assertEqual(lean_desk.state()['forms']['A10']['agent']['model'], U)


class DeskClientTests(unittest.TestCase):
    def test_detect_agent_prefers_flags_then_env(self):
        env = {'AI_AGENT': 'claude-code_2-1-337_agent', 'CLAUDE_EFFORT': 'medium', 'DESK_MODEL': 'claude-opus-5-5'}
        self.assertEqual(desk.detect_agent(env), dict(model='claude-opus-5-5', harness='claude-code', harness_version='2.1.337',
                                                      effort='medium', harness_signal='AI_AGENT', harness_confidence='high'))
        self.assertEqual(desk.detect_agent(env, dict(model='x', effort='high'))['effort'], 'high')
        self.assertEqual(desk.detect_agent({'CODEX_SANDBOX': 'seatbelt'})['harness'], 'codex')
        self.assertEqual(desk.detect_agent({}), {})

    def test_model_from_harness_config(self):
        """codex、opencode 不设模型的环境变量，模型写在自己的配置文件里。"""
        with tempfile.TemporaryDirectory() as home:
            codex = Path(home) / '.codex'
            codex.mkdir()
            (codex / 'config.toml').write_text('model = "gpt-6.2-sol"  # 默认\nprofile = "deep"\n\n'
                                               '[profiles.deep]\nmodel = "gpt-6.3-astra"\n', encoding='utf-8')
            env = {'HOME': home, 'CODEX_SANDBOX': 'seatbelt'}
            got = desk.detect_agent(env)
            self.assertEqual((got['model'], got['model_signal']), ('gpt-6.3-astra', 'codex-config'))   # profile 优先
            self.assertEqual(desk.detect_agent({**env, 'CODEX_PROFILE': 'none'})['model'], 'gpt-6.2-sol')
            self.assertEqual(desk.detect_agent({**env, 'DESK_MODEL': 'x'})['model'], 'x')             # 参数和 DESK_* 优先
            self.assertNotIn('model', desk.detect_agent({'HOME': home, 'OPENCODE': '1'}))           # Harness 对不上不读
            oc = Path(home) / '.config' / 'opencode'
            oc.mkdir(parents=True)
            (oc / 'opencode.json').write_text('{"model": "openrouter/qwen3.8-flash"}', encoding='utf-8')
            self.assertEqual(desk.detect_agent({'HOME': home, 'OPENCODE': '1'})['model'], 'openrouter/qwen3.8-flash')
            (oc / 'opencode.json').write_text('{// 带注释的读不出就当没有\n}', encoding='utf-8')
            self.assertNotIn('model', desk.detect_agent({'HOME': home, 'OPENCODE': '1'}))
        self.assertEqual(agents.normalize(dict(model='gpt-6.2-sol', model_signal='codex-config'))['model_signal'], 'codex-config')
        self.assertNotIn('model_signal', agents.normalize(dict(model='gpt-6.2-sol', model_signal='$(rm)')))

    def test_signal_table_order_beats_generic_env(self):
        # Amp 也设 CLAUDECODE：表里 amp 在前，所以认 amp 而不是 claude-code
        self.assertEqual(desk.detect_agent({'CLAUDECODE': '1', 'AMP_CURRENT_THREAD_ID': 't'})['harness'], 'amp')
        # Grok Bot 也设 CURSOR_AGENT：三个变量都在才算 Grok Bot，只有 CURSOR_AGENT 还是 cursor
        bot = {'CURSOR_AGENT': '1', 'SAND_BOX_BOOT_ID': 'b', 'SAND_BOX_STORE_ID': 's'}
        self.assertEqual(desk.detect_agent(bot)['harness'], 'grok')
        self.assertEqual(desk.detect_agent({'CURSOR_AGENT': '1'})['harness'], 'cursor')
        # 环境变量里恰好有个空串，不算证据
        self.assertEqual(desk.detect_agent({'OPENCODE': ''}), {})

    def test_agent_tag_round_trips(self):
        a = dict(model='gpt-6.2-sol', harness='codex', effort='xhigh')
        self.assertEqual(agents.agent_of('body' + desk.agent_tag(a))['model'], 'gpt-6.2-sol')
        self.assertEqual(desk.agent_tag({}), '')


if __name__ == '__main__':
    unittest.main()
