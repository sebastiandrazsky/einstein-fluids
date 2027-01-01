"""compare_records.py A.json B.json (also .json.gz): two records of the same data, source, driver and numbers: every job present and proved in both, equal numbers of boxes and evaluations, equal slack."""
import gzip, json, sys
a, b = [json.load((gzip.open if f.endswith('.gz') else open)(f)) for f in sys.argv[1:3]]
k = ('data_sha256', 'source_sha256', 'driver_sha256', 'wrapper_sha256', 'constants', 'N', 'taylor_degree', 'slabs_M9_spread', 'signal_step', 'signal_strips', 'slab_at_tau_b')
same = {x: a[x] == b[x] for x in k}
A, B = [{(r['part'], r['i']): r for r in z['results']} for z in (a, b)]
keys = set(A) | set(B)
bad = [q for q in keys if q not in A or q not in B or A[q]['code'] or B[q]['code']]
d = [q for q in keys if q in A and q in B and any((A[q][x] != B[q][x] for x in ('boxes', 'evaluations', 'slack', 'call')))]
print('same', same)
print('jobs', len(keys), 'missing or not proved in one', len(bad), 'different numbers', len(d), d[:5])
print(a['compiler'], '|', a['machine'])
print(b['compiler'], '|', b['machine'])
sys.exit(0 if all(same.values()) and (not bad) else 1)
