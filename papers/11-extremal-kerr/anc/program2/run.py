#!/usr/bin/env python3
"""run.py FILE [--jobs 2] [--parts 32] [--notests] [--horizon]
Program 2: one command for everything.  FILE is a data file of ../data.
Builds the program (clang++, or $CXX), exports the data exactly, runs the tests, the global conditions M6 to M16 and the main inequalities M1 to M5 in independent parts.
--horizon: also the bound of horizon_bound.py for the distance of the event horizon from r=2m (not one of the conditions; made for the files m030a, m030b, m010).
Results are kept in out/NAME/ with a hash of sources, compiler, flags and data; a second call computes only what is missing.  Exit code 0 only if everything is certified and every test is passed."""
import sys, os, subprocess, hashlib, time, platform, re
from concurrent.futures import ThreadPoolExecutor

start = os.getcwd()
H = os.path.dirname(os.path.abspath(__file__))
os.chdir(H)
import export

A = sys.argv[1:]
opt = lambda n, d: int(A[A.index(n) + 1]) if n in A else d
jobs = max(1, opt('--jobs', 2))
parts = opt('--parts', 32)
assert parts & (parts - 1) == 0
files = [a for i, a in enumerate(A) if not a.startswith('--') and not (i and A[i - 1] in ('--jobs', '--parts'))]
assert len(files) == 1, 'give exactly one data file'
rd = lambda f: open(f, 'rb').read()
sha = lambda b: hashlib.sha256(b).hexdigest()
pk = os.path.normpath(os.path.join(start, files[0]))
n = os.path.splitext(os.path.basename(pk))[0]
d = f'out/{n}'
os.makedirs(d, exist_ok=True)
data = os.path.join(H, d, 'data.txt')
with_tests = '--notests' not in A
os.environ.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', VECLIB_MAXIMUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')

# ---- the program
CXX = os.environ.get('CXX', 'clang++')
ver = subprocess.run([CXX, '--version'], capture_output=True, text=True, check=True).stdout.split('\n')[0]
FLAGS = '-std=c++17 -O2 -ffp-contract=off -fno-fast-math -Wall -Wno-unused-local-typedef -Wno-misleading-indentation'.split()
FLAGS += ['-fconstexpr-steps=300000000'] if 'clang' in ver else ['-Wno-unused-local-typedefs', '-fconstexpr-ops-limit=3000000000', '-fconstexpr-loop-limit=10000000']
srcs = ('ball.h', 'geom.h', 'global.h', 'cert.cpp')
src = sha(b''.join(rd(f) for f in srcs) + ' '.join(FLAGS + [ver, platform.machine()]).encode())
exe = os.path.join(H, 'out', 'cert_' + src[:12])
if not os.path.exists(exe):
    print('compiling with', ver, flush=True)
    subprocess.run([CXX, *FLAGS, '-o', exe, 'cert.cpp'], check=True)
inner = [os.path.join(H, 'out', f'inner_{w}' + sha((src + rd('innertest.cpp').decode()).encode())[:12]) for w in ('', 'bug_')]
if with_tests and not all(map(os.path.exists, inner)):  # test of the inner halving: cert.cpp itself, and a falsified copy in which the second half of an inner box is left out
    s = open('cert.cpp').read()
    hits = list(re.finditer(r'for\s*\(\s*int s\s*=\s*-1;\s*s\s*<=\s*1;\s*s\s*\+=\s*2\)(?=\s*\{\s*Bundle<n,\s*K,\s*T>\s*q;)', s))
    assert len(hits) == 1
    open('out/cert_bug.cpp', 'w').write(s[:hits[0].start()] + 'for (int s = -1; s <= -1; s += 2)' + s[hits[0].end():])
    for x, f in zip(inner, ('cert.cpp', 'out/cert_bug.cpp')):
        subprocess.run([CXX, *FLAGS, '-Wno-unused-function', '-I.', f'-DCERTFILE="{f}"', '-o', x, 'innertest.cpp'], check=True)
print('machine', platform.system(), platform.machine(), '| compiler', ver, '| sources', src[:16], flush=True)
bad = []
T0 = time.time()


def call(cmd):
    return subprocess.run(cmd, capture_output=True, text=True)


def stored(f, key, cmd, good):
    """run cmd unless f holds a finished result for this key; the result counts only if the exit code is 0 and good(text)"""
    if os.path.exists(f):
        t = open(f).read()
        if t.startswith(f'key {key} rc 0\n') and good(t):
            return True, t, True
    t0 = time.time()
    r = call(cmd)
    t = f'key {key} rc {r.returncode}\n' + r.stdout + r.stderr[-2000:] + f'\nseconds {time.time()-t0:.1f}\n'
    open(f + '.tmp', 'w').write(t)
    os.replace(f + '.tmp', f)
    return r.returncode == 0 and good(t), t, False


def report(what, ok, old):
    print(f'[{time.time()-T0:6.0f}s] {n} {what}: {"OK" if ok else "FAILED"}{" (stored)" if old else ""}', flush=True)
    if not ok:
        bad.append(what)


body = lambda t: '\n'.join('    ' + l for l in t.split('\n')[1:] if l and not l.startswith('seconds'))

# ---- the data
print('constants', export.consts(pk), flush=True)
r = call([sys.executable, 'export.py', pk, data])
assert r.returncode == 0, r.stderr
print(f'== {n}: {r.stdout.strip()}\n   sha256 of the data file {sha(rd(pk))}\n   sha256 of the exported data {sha(rd(data))}', flush=True)
key = sha((src + sha(rd(data))).encode())[:24]
cells = export.cells(pk)

# ---- what has to be run: (name, command, test of the output)
py = [sys.executable, '-W', 'ignore']
GLOBAL = [('boundary', [exe, 'boundary', data], lambda t: 'boundary OK' in t and 'FAIL' not in t and t.count(': OK') == 19),
          ('expansion', [exe, 'expansion', data, '0'], lambda t: 'expansion OK' in t and 'FAIL' not in t and t.count(': OK boxes') == 6),
          ('signal', [exe, 'signal', data, *cells, 'm13'], lambda t: 'signal OK' in t and 'FAIL' not in t),
          ('times', [exe, 'times', data], lambda t: 'times OK' in t and 'FAIL' not in t)]
TESTS = [('symcheck', [*py, 'symcheck.py'], lambda t: t.count('identical') == 10 and 'DIFFERENT' not in t),
         ('selftest', [exe, 'selftest', '11'], lambda t: ' 0 violations' in t or 'violations 0' in t),
         ('fuzz_0.02', [exe, 'fuzz', data, '300', '1', '0.02'], lambda t: ' violations 0 ' in t),
         ('fuzz_0.005', [exe, 'fuzz', data, '300', '2', '0.005'], lambda t: ' violations 0 ' in t),
         ('fuzzg', [exe, 'fuzzg', data, '6000', '3'], lambda t: ' violations 0' in t),
         ('innertest', [*py, 'innertest.py', inner[0], '3000', '7'], lambda t: 'innertest PASSED' in t),
         ('innertest_bug', [*py, 'innertest.py', inner[1], '300', '8', 'bug'], lambda t: 'innertest PASSED' in t),
         ('validate', [*py, 'validate.py', exe, data, pk, '60', '4'], lambda t: 'validate PASSED' in t),
         ('check_extra', [*py, 'check_extra.py', exe, data, pk, '60', '5'], lambda t: 'check_extra PASSED' in t),
         ('negative', [*py, 'negative.py', exe, pk, os.path.join(H, d, 'neg')], lambda t: 'negative PASSED 27 of 27' in t and 'NOT REJECTED' not in t),
         ('negative_more', [*py, 'negative_more.py', exe, pk, os.path.join(H, d, 'negm')], lambda t: 'negative_more PASSED 4 of 4' in t and 'NOT REJECTED' not in t)]
HORIZON = [('horizon_bound', [*py, 'horizon_bound.py', exe, pk, os.path.join(H, d, 'hb')], lambda t: 'horizon bound OK' in t)]
scripts = sha(b''.join(rd(f) for f in ('symcheck.py', 'validate.py', 'check_extra.py', 'negative.py', 'negative_more.py', 'innertest.py', 'horizon_bound.py', 'export.py', '../reference/verify_mp.py')))


def small(x):
    w, cmd, good = x
    k = key if cmd[0] == exe else sha((key + scripts).encode())[:24]  # the key of a test with a script contains the scripts
    ok, t, old = stored(f'{d}/{w}.txt', k, cmd, good)
    report(w, ok, old)
    print(body(t)[-6000:], flush=True)


def one(kp):
    k, p = kp
    names = ('interior0', 'interior1') if k == 'interior' else ('outer0', 'outer1', 'inner0', 'inner1')
    ok, t, old = stored(f'{d}/{k}_{p:02d}of{parts}.txt', key, [exe, k, data, str(p), str(parts), '8', '0', '1'], lambda t: 'FAIL' not in t and all(f'{nm} {p}/{parts} OK' in t for nm in names))
    report(f'{k} {p}/{parts}', ok, old)
    return k, ok, t


if with_tests:
    for m in ('negradius', 'neghull'):  # a ball with negative radius and an empty hull must stop the program
        r = call([exe, m, data])
        report(f'test {m} aborts', r.returncode < 0 or r.returncode == 134, False)
with ThreadPoolExecutor(jobs) as ex:
    list(ex.map(small, GLOBAL + (TESTS if with_tests else []) + (HORIZON if '--horizon' in A else [])))
with ThreadPoolExecutor(jobs) as ex:
    res = list(ex.map(one, [(k, p) for p in range(parts) for k in ('interior', 'surface')]))

# ---- summary
NM = {'interior': '|J|^2-n^2(scaled) -det(g) nu g_ll minor -g^tautau n(scaled) -g_tautau', 'outer': '|j|^2-n^2(scaled) -S.K+(scaled) -det(h) nuS |N-|^2 |N+|^2 Y Z jac h22 minor -h_tautau n(scaled) r'}
NM['inner'] = NM['outer']
for nm in ('interior', 'outer', 'inner'):
    ls = [l for kk, ok, t in res for l in t.split('\n') if l.startswith(nm) and ' lower ' in l]
    lo = [list(map(float, l.split(' lower ')[1].split())) for l in ls]
    g = lambda w: [float(re.search(w + r' ([\d.e+-]+)', l).group(1)) for l in ls]
    print(f'{n} {nm}: {sum(" OK " in l for l in ls)} of {2*parts} pieces OK, boxes {int(sum(g("leaves")))}, evaluations {int(sum(g("evals")))}, smallest half width {min(g("hmin"))}, CPU seconds {sum(g("time")):.0f}')
    print(f'   smallest certified lower bounds ({NM[nm]}):', ' '.join(f'{min(c):.4g}' for c in zip(*lo)), flush=True)
print(f'data file sha256 {sha(rd(pk))}; tests {"run" if with_tests else "NOT run"}; wall time {time.time()-T0:.0f} s')
print('ALL CERTIFIED: ' + n if not bad else 'NOT CERTIFIED, failed: ' + '; '.join(bad))
sys.exit(1 if bad else 0)
