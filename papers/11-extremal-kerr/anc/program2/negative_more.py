"""negative_more.py cert_binary FILE workdir: falsified inputs for M8, M9 and M16, as in negative.py.  M8, M9: the part of the advanced time that depends on the angle is multiplied by a factor
for which the inequality is false at one point (50 digits); M9 is falsified through the gradient and, in a second case, through the oscillation.  M16: taub at which R_i<2m at a point."""
import sys, os, subprocess, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'reference'))
import export as E, verify_mp as V
import mpmath as mp
binf, sol, wd = sys.argv[1:4]
os.makedirs(wd, exist_ok=True)
d0 = E.read(sol)
K = E.consts(sol)
n = {k: int(d0[k]) for k in ('nt', 'nqo', 'nqi', 'nte', 'ntw', 'nqs')}
X0 = np.array(d0['X'], float)
nb = (len(X0) - 4 * (n['nqo'] + n['nqi']) * n['nte'] - 2 * n['nqs'] * (1 + n['ntw'])) // (10 * n['nt'] + 1 + n['ntw'])
e0 = 10 * nb * n['nt']
e1 = e0 + 4 * n['nqo'] * n['nte']
F = mp.mpf
h = F(10) ** (-15)

def sc(sd, f):
    o0, nq = (e0, n['nqo']) if sd == 'o' else (e1, n['nqi'])
    X = X0.copy()
    w = nq * n['nte']
    X[o0 + w + n['nte']:o0 + 2 * w] *= float(f)
    return X

def new(X):
    d = dict(d0)
    d['X'] = X
    return V.Sol(d)

def what(s, sd, t, q):
    r, v = s.emb(sd, t, q)[:2]
    return v - r + (1 / r if sd == 'o' else s.m ** 2 / (2 * (r - s.m)))
# right side minus left side of M8 (outer) or of the gradient part of M9 (inner), derivative with respect to the Kerr angle

def slack(s, sd, t, q):
    th = mp.acos(mp.sqrt(q))
    X = lambda a: s.X4(sd, t, a)
    C = X(th)[2]
    g = (what(s, sd, t, mp.cos(th + h) ** 2) - what(s, sd, t, mp.cos(th - h) ** 2)) / (mp.acos(X(th + h)[2]) - mp.acos(X(th - h)[2]))
    return (8 - (1 - C * C) if sd == 'o' else s.m ** 2) - g * g

def osc(s, t):
    w = [what(s, 'i', t, F(j) / 16) for j in range(17)]
    return max(w) - min(w)
cases = []
pts = [(F(i) / 8, F(j) / 8) for i in range(1, 8) for j in range(1, 8)]
s = V.Sol(d0)
for sd, nm, c in (('o', 'outer', 'M8'), ('i', 'inner', 'M9 gradient')):
    f = 1.0
    # smallest factor on a grid of ratio 1.05
    while True:
        f *= 1.05
        Y = sc(sd, f)
        N = new(Y)
        w = min(((slack(N, sd, t, q), t, q) for t, q in pts))
        if w[0] < 0:
            break
        assert f < 10000.0
    cases.append((f'{c}: angular part of the advanced time of the {nm} surface times {f:.3f}, right minus left side {float(w[0]):.3g} at a point', Y, {}, f'M6 to M10 {nm}'))
f = 1.0
while True:
    f *= 1.05
    Y = sc('i', f)
    N = new(Y)
    w = max((osc(N, F(i) / 8) for i in range(9)))
    if w > N.m:
        break
cases.append((f'M9 oscillation: the same times {f:.3f}, oscillation {float(w / N.m):.4f}m', Y, {}, 'M6 to M10 inner'))
i = next((i for i in range(1, 33) if min((s.emb('i', F(i) / 32, F(j) / 16)[0] for j in range(17))) < 2 * s.m))
cases.append((f'M16 taub={i}/32: R_i<2m at a point', X0, {'taub': f'{i}/32'}, 'M16')) if i < 32 else print('M16: R_i>2m at all taub=i/32<1, taub=255/256 is used') or cases.append(('M16 taub=255/256: R_i<2m at a point', X0, {'taub': '255/256'}, 'M16'))
if i == 32:
    assert min((s.emb('i', F(255) / 256, F(j) / 16)[0] for j in range(17))) < 2 * s.m
bad = 0
for i, (name, X, over, label) in enumerate(cases):
    f = os.path.join(wd, f'nem{i}')
    d = dict(d0)
    d['X'] = X
    E.dump(d, f + '.json')
    E.write(E.Sol(f + '.json'), f + '.txt', over)
    r = subprocess.run([binf, 'boundary', f + '.txt'], capture_output=True, text=True)
    w = [l for l in r.stdout.split('\n') if 'FAIL' in l and label in l]
    ok = r.returncode == 1 and bool(w)
    bad += not ok
    print('rejected' if ok else 'NOT REJECTED', name, '|', (w or [r.stderr[-200:]])[0][:90], flush=True)
    os.remove(f + '.json')
    os.remove(f + '.txt')
print('negative_more', 'PASSED' if not bad else 'FAILED', f'{len(cases) - bad} of {len(cases)} rejected')
sys.exit(bad > 0)
