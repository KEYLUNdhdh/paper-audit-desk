import json, unittest
from datetime import date

import venue

ARXIV = '''<feed xmlns="http://www.w3.org/2005/Atom" xmlns:arxiv="http://arxiv.org/schemas/atom">
<entry><id>http://arxiv.org/abs/1312.6260v1</id><arxiv:doi>10.1016/j.ic.2017.06.001</arxiv:doi>
 <arxiv:journal_ref>Information and Computation 255(1) (2017):126-146</arxiv:journal_ref></entry>
<entry><id>http://arxiv.org/abs/2210.12249v1</id></entry>
<entry><id>http://arxiv.org/abs/2001.00001v2</id><arxiv:journal_ref>Submitted to JAMS</arxiv:journal_ref></entry>
<entry><id>http://arxiv.org/abs/2001.00002v1</id><arxiv:journal_ref>Under review at ICLR 2026</arxiv:journal_ref></entry>
<entry><id>http://arxiv.org/abs/math/0601001v3</id><arxiv:doi>10.1000/xyz</arxiv:doi></entry>
<entry><id>http://arxiv.org/abs/2001.00004v1</id><arxiv:journal_ref>To appear in Annals of Math.</arxiv:journal_ref><arxiv:doi>10.4007/a 10.4007/b</arxiv:doi></entry>
<entry><id>http://arxiv.org/abs/2001.00003v1</id><arxiv:doi>10.21203/rs.3.rs-1/v1</arxiv:doi></entry>
</feed>'''

OPENALEX = json.dumps({'results': [
    {'doi': 'https://doi.org/10.1090/x', 'locations': [{'source': {'display_name': 'Journal of the AMS', 'type': 'journal'}, 'landing_page_url': 'https://doi.org/10.1090/x'},
                   {'source': {'display_name': 'arXiv (Cornell University)', 'type': 'repository'}, 'landing_page_url': 'http://arxiv.org/abs/1101.5851'}]},
    {'doi': 'https://doi.org/10.1137/y', 'locations': [{'source': {'display_name': 'SIAM J. Discrete Math.', 'type': 'journal'}, 'doi': 'https://doi.org/10.1137/y2'},
                   {'source': {'display_name': 'arXiv', 'type': 'repository'}, 'landing_page_url': 'https://www.semanticscholar.org/x',
                    'doi': 'https://doi.org/10.48550/arxiv.1905.00001'}]},
    {'locations': [{'source': {'display_name': 'Research Square', 'type': 'repository'}, 'landing_page_url': 'https://doi.org/10.21203/rs'},
                   {'source': {'display_name': 'arXiv', 'type': 'repository'}, 'landing_page_url': 'https://arxiv.org/abs/2210.12249v1'}]},
]})


class VenueTest(unittest.TestCase):
    def test_arxiv_id_accepts_versioned_links_with_suffixes(self):
        self.assertEqual(venue.arxiv_id('https://arxiv.org/abs/2501.01234v2?download=1'), '2501.01234')
        self.assertEqual(venue.arxiv_id('https://ARXIV.ORG/pdf/math/0207208v3.PDF#page=2'), 'math/0207208')
        self.assertEqual(venue.arxiv_id('https://doi.org/10.48550/arXiv.2501.01234v2?ref=abc'), '2501.01234')
        self.assertIsNone(venue.arxiv_id('https://example.org/?ref=https://arxiv.org/abs/2501.01234'))
        self.assertEqual(venue.arxiv_id('https://arxiv.org/abs/math.NT/0207208v1'), 'math/0207208')

    def test_parse_arxiv(self):
        got = venue.parse_arxiv(ARXIV)
        self.assertEqual(got['1312.6260'], {'venue': 'Information and Computation 255(1) (2017):126-146', 'doi': '10.1016/j.ic.2017.06.001', 'accepted': False, 'short': None, 'year': 2017})
        self.assertIsNone(got['2210.12249'])
        self.assertIsNone(got['2001.00001'])  # 「已投稿」不算发表
        self.assertIsNone(got['2001.00002'])
        self.assertEqual(got['math/0601001'], {'venue': None, 'doi': '10.1000/xyz', 'accepted': False, 'short': None, 'year': None})  # 只有 DOI：查到 DOI
        self.assertEqual(got['2001.00004'], {'venue': 'To appear in Annals of Math.', 'doi': '10.4007/a', 'accepted': True, 'short': None, 'year': None})
        self.assertIsNone(got['2001.00003'])  # Research Square 的 DOI 是预印本

    def test_parse_openalex_maps_back_to_arxiv_id(self):
        got = venue.parse_openalex(OPENALEX)
        linked = OPENALEX.replace('abs/1101.5851', 'pdf/1101.5851v2.PDF?download=1#page=2')
        self.assertEqual(venue.parse_openalex(linked), got)
        self.assertEqual(got, {'1101.5851': {'venue': 'Journal of the AMS', 'doi': '10.1090/x', 'accepted': False, 'short': None, 'year': None},
                               '1905.00001': {'venue': 'SIAM J. Discrete Math.', 'doi': '10.1137/y2', 'accepted': False, 'short': None, 'year': None},  # 发表处那一处的 DOI 优先
                               '2210.12249': None})

    def test_clean_doi(self):
        self.assertEqual(venue.clean_doi('https://doi.org/10.1007/x'), '10.1007/x')
        self.assertEqual(venue.clean_doi('10.1103/A, 10.1103/B'), '10.1103/A')
        self.assertIsNone(venue.clean_doi('10.1002/essoar.123'))
        self.assertIsNone(venue.clean_doi('10.31219/osf.io/x'))
        self.assertIsNone(venue.clean_doi('10.1101/2020.01.01.123456'))  # bioRxiv
        self.assertEqual(venue.clean_doi('10.1101/gr.123.111'), '10.1101/gr.123.111')  # Genome Research 是期刊
        self.assertEqual(venue.clean_doi('10.1002/(SICI)1097-0118(199601)21:1<1::AID-JGT1>3.0.CO;2-#'),
                         '10.1002/(SICI)1097-0118(199601)21:1<1::AID-JGT1>3.0.CO;2-#')

    def test_parse_s2_ignores_arxiv_venue(self):
        self.assertIsNone(venue.parse_s2({'venue': 'arXiv.org', 'journal': {'name': 'ArXiv', 'volume': 'abs/2210.12249'}}))
        self.assertIsNone(venue.parse_s2({'venue': '', 'journal': None, 'publicationVenue': None}))
        self.assertIsNone(venue.parse_s2({'venue': 'IACR Cryptol. ePrint Arch.', 'journal': {'name': 'arXiv: Classical Analysis and ODEs'}}))
        self.assertIsNone(venue.parse_s2({'venue': 'Electron. Colloquium Comput. Complex.'}))
        self.assertIsNone(venue.parse_s2({'venue': 'CoRR'}))
        self.assertEqual(venue.parse_s2({'venue': 'International Conference on Machine Learning', 'journal': {'name': 'ArXiv'}}),
                         {'venue': 'International Conference on Machine Learning', 'doi': None, 'accepted': False, 'short': None, 'year': None})
        self.assertEqual(venue.parse_s2({'venue': 'AAAI Conference on Artificial Intelligence',
                                         'publicationVenue': {'name': 'AAAI Conference on Artificial Intelligence', 'alternate_names': ['National Conference on Artificial Intelligence', 'AAAI', 'Natl Conf Artif Intell']}})['short'], 'AAAI')
        self.assertEqual(venue.parse_s2({'venue': 'arXiv.org', 'externalIds': {'DOI': '10.1007/abc', 'ArXiv': '2001.1'}}),
                         {'venue': None, 'doi': '10.1007/abc', 'accepted': False, 'short': None, 'year': None})
        self.assertIsNone(venue.parse_s2({'venue': 'arXiv.org', 'externalIds': {'DOI': '10.48550/arXiv.2001.1'}}))

    def test_decide_needs_every_source_for_preprint(self):
        P = lambda v, d, a=False: venue.pub(v, d, a)  # noqa: E731
        oa = {'a': None, 'b': None, 'c': None, 'd': P(None, '10.1/d'), 'e': None, 'f': None}
        s2 = {'a': None, 'b': P('ICML', None), 'd': P('JAMS', '10.2/d'), 'e': P('STOC', None), 'f': P(None, '10.3/f')}
        ax = {'a': None, 'b': None, 'c': None, 'd': None, 'e': P('SICOMP 40 (2011)', '10.1137/e'), 'f': None}
        pick = lambda pid: (lambda r: r and (r['venue'], r['preprint'], r['doi'], r['year']))(venue.decide(pid, oa, s2, ax))  # noqa: E731
        self.assertEqual(pick('a'), (None, True, None, None))
        self.assertEqual(pick('b'), ('ICML', False, None, None))
        self.assertEqual(pick('d'), ('JAMS', False, '10.2/d', None))  # 发表处和 DOI 取同一个来源
        self.assertEqual(pick('e'), ('SICOMP 40 (2011)', False, '10.1137/e', 2011))  # 不拼成「STOC」配 SICOMP 的链接
        self.assertEqual(pick('f'), (None, False, '10.3/f', None))  # 只有 DOI
        self.assertIsNone(venue.decide('c', oa, s2, ax))

    def test_short_name_and_year(self):
        cvpr = '2021 IEEE/CVF Conference on Computer Vision and Pattern Recognition (CVPR)'
        self.assertEqual((venue.short_name(cvpr), venue.name_year(cvpr)), ('CVPR', 2021))
        self.assertEqual(venue.name_year('Algebra Number Theory 9 (2015) 2167-2196'), 2015)
        self.assertIsNone(venue.name_year('Journal of Number Theory'))  # 不猜年份
        self.assertIsNone(venue.short_name('Journal of Number Theory (2)'))
        self.assertEqual(venue.short_name('Neural Information Processing Systems', ['NeurIPS', 'Neural Inf Process Syst', 'NIPS']), 'NeurIPS')
        self.assertIsNone(venue.short_name('Algorithmica', ['ALGORITHMICA']))
        self.assertIsNone(venue.short_name('Some Proceedings (IEEE)'))
        self.assertEqual(venue.name_year('Adv. Math. 300 (2016) 1-30; Erratum (2018)'), 2016)
        # 别名只配给它自己那个发表处
        self.assertIsNone(venue.parse_s2({'venue': '', 'journal': {'name': 'SIAM J. Comput.'},
                                          'publicationVenue': {'name': 'Symposium on Theory of Computing', 'alternate_names': ['STOC']}})['short'])

    def test_crossref_year_and_short(self):
        body = json.dumps({'message': {'items': [
            {'DOI': '10.1090/X', 'issued': {'date-parts': [[2011, 11, 29]]}, 'published-print': {'date-parts': [[2012, 4]]},
             'short-container-title': ['J. Amer. Math. Soc.']},
            {'DOI': '10.2140/ant', 'issued': {'date-parts': [[2015, 11]]}, 'short-container-title': ['Algebra &amp; Number Theory']}]}})
        cr = venue.parse_crossref(body)
        self.assertEqual(venue.parse_crossref(json.dumps({'message': {'items': [{'DOI': '10.1/z', 'issued': {'date-parts': [[]]}}]}})),
                         {'10.1/z': {'year': None, 'short': None}})  # 日期格式不对不崩
        self.assertEqual(venue.parse_crossref(json.dumps({'message': {'DOI': '10.1/a,b', 'issued': {'date-parts': [[1999]]}}})),
                         {'10.1/a,b': {'year': 1999, 'short': None}})  # 单条 works/{doi}
        self.assertEqual(cr['10.1090/x'], {'year': 2012, 'short': 'J. Amer. Math. Soc.'})  # 纸本年份优先
        self.assertEqual(cr['10.2140/ant']['short'], 'Algebra & Number Theory')
        results = {'p': venue.decide('p', {'p': venue.pub('Journal of the American Mathematical Society (2010)', '10.1090/X')}),
                   'q': venue.decide('q', {'q': venue.pub('2021 IEEE/CVF Conference on X (CVPR)', '10.2140/ant')})}
        venue.enrich(results, cr)
        self.assertEqual((results['p']['short'], results['p']['year']), ('J. Amer. Math. Soc.', 2012))  # Crossref 年份压过名称里的
        self.assertEqual(results['q']['short'], 'CVPR')  # 名称里有缩写就不换成 Crossref 的

    def test_due_rechecks_old_preprints_only(self):
        today = date(2026, 12, 14)
        self.assertTrue(venue.due({'id': '2210.12249'}, today, False))
        self.assertTrue(venue.due({'id': 'math/0601001'}, today, False))
        self.assertFalse(venue.due({'id': 'c60c9c32'}, today, True))  # 不是 arXiv 编号：不查，免得整批 400
        self.assertFalse(venue.due({'id': '2210.12249', 'venue_tried': '2026-12-14'}, today, True))  # 今天没查出结论，明天再查
        self.assertTrue(venue.due({'id': '2210.12249', 'venue_tried': '2026-12-13'}, today, False))
        p = {'id': '2210.12249'}
        self.assertTrue(venue.due(dict(p, preprint=True, venue_checked='2026-11-01'), today, False))
        self.assertFalse(venue.due(dict(p, preprint=True, venue_checked='2026-12-01'), today, False))
        self.assertFalse(venue.due(dict(p, preprint=False, venue_v=venue.VENUE_V, venue_checked='2025-01-01'), today, False))
        self.assertTrue(venue.due(dict(p, preprint=False, venue='DOI 10.1/x', venue_checked='2026-12-14'), today, False))  # 旧格式重查
        self.assertFalse(venue.due(dict(p, preprint=False, venue_v=venue.VENUE_V, venue_checked='2026-12-14'), today, False))
        self.assertTrue(venue.due(dict(p, preprint=False, venue_checked='2026-12-01'), today, True))

    def test_apply_sets_and_clears_venue(self):
        rows = [{'id': 'a', 'venue': 'old', 'doi': '10.1/old', 'venue_short': 'O', 'venue_tried': '2026-12-13'}, {'id': 'b'}, {'id': 'c'}, {'id': 'd'}]
        res = {'a': dict(venue=None, preprint=True, doi=None, accepted=False, short=None, year=None),
               'b': dict(venue='Journal of the AMS', preprint=False, doi='10.1090/x', accepted=True, short='J. AMS', year=2012)}
        n = venue.apply(rows, res, {'c'}, date(2026, 12, 14))
        self.assertEqual(n, 3)
        self.assertEqual(rows[0], {'id': 'a', 'preprint': True, 'venue_checked': '2026-12-14', 'venue_v': venue.VENUE_V})
        self.assertEqual(rows[1], {'id': 'b', 'preprint': False, 'venue_checked': '2026-12-14', 'venue_v': venue.VENUE_V, 'venue': 'Journal of the AMS',
                                   'doi': '10.1090/x', 'accepted': True, 'venue_short': 'J. AMS', 'venue_year': 2012})
        self.assertEqual(rows[2], {'id': 'c', 'venue_tried': '2026-12-14'})
        self.assertEqual(rows[3], {'id': 'd'})

    def test_crossref_failure_retried_next_day(self):
        rows = [{'id': '2101.00001'}, {'id': '2101.00002'}]
        res = {'2101.00001': dict(venue='J', preprint=False, doi='10.1/a', v=1), '2101.00002': dict(venue='J', preprint=False, doi=None, v=venue.VENUE_V)}
        venue.apply(rows, res, set(), date(2026, 12, 14))
        self.assertEqual((rows[0]['venue_v'], rows[0]['venue_tried']), (1, '2026-12-14'))
        self.assertNotIn('venue_tried', rows[1])
        self.assertFalse(venue.due(rows[0], date(2026, 12, 14), False))  # 当天不再查
        self.assertTrue(venue.due(rows[0], date(2026, 12, 15), False))   # 第二天补
        self.assertFalse(venue.due(rows[1], date(2026, 12, 15), False))

    def test_from_crossref_sends_comma_dois_alone(self):
        from unittest import mock
        with mock.patch.object(venue, 'get', return_value=None) as g, mock.patch.object(venue.time, 'sleep'):
            venue.from_crossref(['10.1/a', '10.1/b,c'])
        urls = [c.args[0] for c in g.call_args_list]
        self.assertEqual(len(urls), 2)
        self.assertIn('doi%3A10.1%2Fa', urls[0])
        self.assertNotIn('10.1%2Fb%2Cc', urls[0])
        self.assertTrue(urls[1].endswith('/works/10.1%2Fb%2Cc'))

    def test_fetch_then_apply_round_trip(self):
        import tempfile
        from pathlib import Path
        from unittest import mock
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / 'tasks.json').write_text(json.dumps([{'id': '2210.12249'}, {'id': '1312.6260'}, {'id': 'c60c9c32'}]))
            (Path(d) / 'papers.json').write_text('[]')
            out = Path(d) / 'v.json'
            with mock.patch.object(venue, 'DATA', Path(d)), \
                 mock.patch.object(venue, 'from_arxiv', return_value={'2210.12249': None, '1312.6260': venue.pub('Inf. Comput.', '10.1016/j.ic')}), \
                 mock.patch.object(venue, 'from_crossref', return_value={'10.1016/j.ic': {'year': 2017, 'short': 'Inf. Comput.'}}), \
                 mock.patch.object(venue, 'from_openalex', return_value={'2210.12249': None, '1312.6260': None}), \
                 mock.patch.object(venue, 'from_s2', return_value={'2210.12249': None}) as s2:
                venue.main(['--fetch', str(out)])
                self.assertEqual(s2.call_args[0][0], ['2210.12249', '1312.6260'])  # 非 arXiv 编号没送出去
                self.assertEqual(json.loads((Path(d) / 'tasks.json').read_text())[0], {'id': '2210.12249'})  # --fetch 不写 data
                venue.main(['--apply', str(out)])
            rows = json.loads((Path(d) / 'tasks.json').read_text())
            self.assertIs(rows[0]['preprint'], True)
            self.assertEqual((rows[1]['preprint'], rows[1]['venue'], rows[1]['doi'], rows[1]['venue_year']), (False, 'Inf. Comput.', '10.1016/j.ic', 2017))
            self.assertEqual(rows[2], {'id': 'c60c9c32'})


if __name__ == '__main__':
    unittest.main()
