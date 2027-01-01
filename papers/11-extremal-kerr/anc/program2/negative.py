"""negative.py cert_binary FILE workdir: falsified inputs which the program must reject.
Each case changes one thing in the valid data of the file (a current, a part of the embedding, a part of the metric, one constant).  The size of the change is found with 50 digits (../reference/verify_mp.py), and the script
evaluates the changed statement at one point and checks that it is false there, before the program is asked.  The case counts as rejected only if the program reports FAIL in the named condition.
One case ("latest start") is false by floating point computations only, it is marked."""
import sys, os, subprocess, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'reference'))
import export as E, verify_mp as V
import mpmath as mp
from fractions import Fraction as Fr
binf, sol, wd = sys.argv[1:4]
os.makedirs(wd, exist_ok=True)
d0 = E.read(sol)
K = E.consts(sol)
cells = E.cells(sol)
n = {k: int(d0[k]) for k in ('nt', 'nqo', 'nqi', 'nte', 'ntw', 'nqs')}
X0 = np.array(d0['X'], float)
nb = (len(X0) - 4 * (n['nqo'] + n['nqi']) * n['nte'] - 2 * n['nqs'] * (1 + n['ntw'])) // (10 * n['nt'] + 1 + n['ntw'])
e0 = 10 * nb * n['nt']
e1 = e0 + 4 * n['nqo'] * n['nte']
a = e1 + 4 * n['nqi'] * n['nte']
b = a + nb * (1 + n['ntw'])
c = b + n['nqs'] * (1 + n['ntw'])
assert c + n['nqs'] * (1 + n['ntw']) == len(X0)
# inside the slab 16/32
s = V.Sol(d0)
F = mp.mpf
m = s.m
t0 = F(33) / 64

def new(X):
    d = dict(d0)
    d['X'] = X
    return V.Sol(d)

def sc(i, j, f):
    X = X0.copy()
    X[i:j] *= float(f)
    return X
# name, X, changed constants, command, label of the condition that must fail
cases = []
# --- currents: (|J|/n)^2 and J_a J_a/(n T_aa) at some points

def point(o, kind, k):
    if kind == 'T':
        ro, th = (o.rb + (1 - o.rb) * F(2 * k + 1) / 12, F(3 * k + 4) / 14)
        X = [t0, ro * mp.sin(th), F(0), ro * mp.cos(th)]
        g, gi, T = V.einstein(o.metric, X)
        J = o.J(X)
    else:
        th = F(3 * k + 4) / 14
        hm, Km, g, Kp = V.layer(o, kind, t0, th)
        gi = g ** (-1)
        L = Kp - Km
        T = -(L - g * sum((gi[p, q] * L[p, q] for p in range(3) for q in range(3))))
        J = o.jS(kind, t0, th, g)
    N = len(J)
    lo = [sum((g[p, q] * J[q] for q in range(N))) for p in range(N)]
    nn = -sum((gi[p, q] * T[p, q] for p in range(N) for q in range(N)))
    return (-sum((x * y for x, y in zip(J, lo))) / nn ** 2, max((lo[p] ** 2 / (nn * T[p, p]) for p in range(N) if T[p, p] > 0)))
P = ['16', '32', '8']
for kind, i, j, nm, md in (('T', a, b, 'shell', 'interior'), ('o', b, c, 'outer layer', 'surface'), ('i', c, len(X0), 'inner layer', 'surface')):
    R = [point(s, kind, k) for k in range(6)]
    k1 = min(range(6), key=lambda k: R[k][0])
    k2 = max(range(6), key=lambda k: R[k][1])
    f1, f2 = (mp.sqrt(F('.97') / R[k1][0]), mp.sqrt(F('1.03') / R[k2][1]))
    Y1, Y2 = (sc(i, j, f1), sc(i, j, f2))
    assert point(new(Y1), kind, k1)[0] < 1 and point(new(Y2), kind, k2)[1] > 1
    lb = {'T': 'interior', 'o': 'outer', 'i': 'inner'}[kind]
    cases += [(f"M{'T o i'.split().index(kind) + 1} current of the {nm} times {float(f1):.4f}: |J|<n at a point", Y1, {}, [md] + P, lb), (f"M{'T o i'.split().index(kind) + 1} current of the {nm} times {float(f2):.4f}: T-JJ/n not positive at a point", Y2, {}, [md] + P, lb), (f'M4 current of the {nm} reversed', sc(i, j, -1), {}, [md] + P, lb)]
# --- M5: bubble of k_A scaled until d_tau is not timelike at a point

def gtt(o, ro, th):
    return o.metric([t0, ro * mp.sin(th), F(0), ro * mp.cos(th)])[0, 0]
Zr = new(sc(0, nb * n['nt'], 0))
best = None
for k in range(1, 8):
    for th in (F(1) / 2, F(1), F(3) / 2):
        ro = s.rb + (1 - s.rb) * F(k) / 8
        g1, g0 = (gtt(s, ro, th), gtt(Zr, ro, th))
        q = g1 - g0
        f = -g0 / q * F('1.02') if q != 0 else None
        if f is not None and (best is None or abs(f - 1) < abs(best[0] - 1)):
            best = (f, ro, th)
Y = sc(0, nb * n['nt'], best[0])
assert gtt(new(Y), best[1], best[2]) > 0
cases.append((f'M5 bubble of g_tautau times {float(best[0]):.4f}: d_tau spacelike at a point', Y, {}, ['interior'] + P, 'interior'))
# --- embeddings: M6 (Z), M7 (D V), M10 (D R)
h = F(10) ** (-15)
pts = [(F(i) / 16, F(j) / 8) for i in range(1, 16) for j in range(1, 8)]
dv = lambda f: (f(h) - f(-h)) / (2 * h)
mu = lambda o, sd, t, q: (o.emb(sd, t, q)[2] - 1) / (1 - q)

def Zs(o, sd, t, q):
    u = mu(o, sd, t, q)
    return 1 + (1 - q) * u - 2 * q * u + 2 * q * (1 - q) * dv(lambda e: mu(o, sd, t, q + e))

def Dm(o, sd, t, q, k):
    return Zs(o, sd, t, q) * dv(lambda e: o.emb(sd, t + e, q)[k]) - 2 * q * (1 - q) * dv(lambda e: mu(o, sd, t + e, q)) * dv(lambda e: o.emb(sd, t, q + e)[k])
for sd, o0, nq, nm in (('o', e0, n['nqo'], 'outer'), ('i', e1, n['nqi'], 'inner')):
    w = nq * n['nte']
    z = [(Zs(s, sd, t, q) - 1, t, q) for t, q in pts]
    x = min(z)
    y = max(z)
    f, t, q = (-F('1.02') / x[0], x[1], x[2]) if x[0] < 0 and -x[0] >= y[0] else (-F('1.02') / y[0], y[1], y[2])
    Y = sc(o0 + 2 * w, o0 + 3 * w, f)
    assert Zs(new(Y), sd, t, q) < 0
    cases.append((f'M6 angle map of the {nm} surface times {float(f):.4f}: Z<0 at a point', Y, {}, ['boundary'], f'M6 to M10 {nm}'))
    Y = sc(o0 + w, o0 + 2 * w, -1)
    assert Dm(new(Y), sd, F(1) / 2, F(1) / 2, 1) < 0
    cases.append((f'M7 advanced time of the {nm} surface reversed', Y, {}, ['boundary'], f'M6 to M10 {nm}'))
    O = new(sc(o0, o0 + w, 0))
    z = []
    for t, q in pts:
        r0, r1 = (Dm(O, sd, t, q, 0), Dm(s, sd, t, q, 0))
        g = r1 - r0
        if g != 0:
            f = -r0 / g * F('1.02')
            r = O.emb(sd, t, q)[0] + f * (s.emb(sd, t, q)[0] - O.emb(sd, t, q)[0])
            z += [(abs(f - 1), f, t, q)] if r > (1 if sd == 'o' else m) else []
    _, f, t, q = min(z)
    Y = sc(o0, o0 + w, f)
    N = new(Y)
    assert Dm(N, sd, t, q, 0) > 0 and N.emb(sd, t, q)[0] > (1 if sd == 'o' else m)
    cases.append((f"M10 radius of the {nm} surface, variable part times {float(f):.4f}: D R>0 at a point with r>{('M' if sd == 'o' else 'm')}", Y, {}, ['boundary'], f'M6 to M10 {nm}'))
# --- constants
fr = lambda x: Fr(x.split()[0])
k = {x: fr(K[x]) for x in K}
f_ = lambda x: F(x.numerator) / x.denominator
vs, ra, rc, vc = [f_(k[x]) * m for x in ('vs', 'ra', 'rc', 'vc')]
tb = f_(k['taub'])
cs = [F(j) / 16 for j in range(17)]
G = lambda x: x ** 3 / 3 - x * x / 2 + x - mp.log(1 + x)
vst = lambda r, v0: v0 - 4 * m * (G(mp.sqrt(r / (2 * m))) - G(F(1)))
U = lambda v, r: v - 2 * r - 4 * m * mp.log(r / (2 * m) - 1)
RV = lambda t, q: s.emb('i', t, q)[:2]
rat = lambda x: Fr(int(mp.nint(x / m * 10 ** 12)), 10 ** 12)
st = lambda x: f'{x} m'
Ua = U(vst(ra, vs), ra)
B0 = [RV(F(0), q) for q in cs]
Bb = [RV(tb, q) for q in cs]
gap = min((v - vst(r, vs) for r, v in (RV(F(i) / 32, q) for i in range(33) for q in cs[::4])))
x = rat(vs + gap * F('1.01'))
assert min((v - vst(r, f_(x) * m) for r, v in (RV(F(i) / 32, q) for i in range(33) for q in cs[::4]))) < 0
cases.append((f'M11 vs={float(x):.4f}m: star surface outside the inner surface at a point', X0, {'vs': st(x)}, ['boundary'], 'M11'))
x = rat(vs - F('1.01') * (Ua - max((U(v, r) for r, v in B0))))
assert min((U(vst(ra, f_(x) * m), ra) - U(v, r) for r, v in B0)) < 0
cases.append((f'M14 vs={float(x):.4f}m: U(va,ra)<U on the inner surface at tau=0', X0, {'vs': st(x)}, ['boundary'], 'M14 U(va,ra)-U(V_i,R_i)(0,c)'))
x = rat(vs + F('1.01') * (min((U(v, r) for r, v in Bb)) - Ua))
assert min((U(v, r) - U(vst(ra, f_(x) * m), ra) for r, v in Bb)) < 0
cases.append((f'M14 vs={float(x):.4f}m: U(va,ra)>U on the inner surface at taub', X0, {'vs': st(x)}, ['boundary'], 'M14 U(V_i,R_i)(taub,c)-U(va,ra)'))
x = rat(s.r0 * F('1.001'))
cases.append((f'M14 ra={float(x):.4f}m>r0', X0, {'ra': st(x)}, ['boundary'], 'M14 R_i(0,c)-ra'))
assert f_(x) * m > s.r0
x = rat(min((v for r, v in Bb)) + F('.01') * m)
assert f_(x) * m > min((v for r, v in Bb))
cases.append((f'M15 vc={float(x):.4f}m>V_i(taub) at a point', X0, {'vc': st(x)}, ['boundary'], 'M15 V_i(taub,c)-vc'))
x = rat(min((r for r, v in Bb)) * F('1.0001'))
assert f_(x) * m > min((r for r, v in Bb))
cases.append((f'M15 rc={float(x):.4f}m>R_i(taub) at a point', X0, {'rc': st(x)}, ['boundary'], 'M15 R_i(taub,c)-rc'))
x = rat(vc - F('1.01') * (U(vc, rc) - max((U(v, r) for r, v in Bb))))
assert U(f_(x) * m, rc) < max((U(v, r) for r, v in Bb))
cases.append((f'M15 vc={float(x):.4f}m: U(vc,rc)<U on the inner surface at a point', X0, {'vc': st(x)}, ['boundary'], 'M15 U(vc,rc)'))
x = Fr(19, 10)
cases.append(('M12 ra=1.9m: the spheres of the gap at tau=0 reach r<2m', X0, {'ra': st(x)}, ['expansion'], 'M12 tau=0 (i)'))
# outgoing expansion of |x|=ro in tau=t

def leaf(t, ro, th):
    X = [t, ro * mp.sin(th), F(0), ro * mp.cos(th)]
    g, gi, Ga = V.christ(s.metric, X)
    r = [X[1] / ro, F(0), X[3] / ro]
    k = [F(0)] + r
    ip = lambda p, q: sum((gi[i, j] * p[i] * q[j] for i in range(4) for j in range(4)))
    T = [F(1), 0, 0, 0]
    NN, nN, nn = (ip(T, T), ip(k, T), ip(k, k))
    y = (-nN + mp.sqrt(nN ** 2 - NN * nn)) / NN
    l = [y] + r
    e = [[0, ro * mp.cos(th), 0, -ro * mp.sin(th)], [0, 0, ro * mp.sin(th), 0]]
    H = mp.matrix(2, 2)
    Q = mp.matrix(2, 2)
    for p in range(2):
        for q in range(2):
            H[p, q] = sum((g[i, j] * e[p][i] * e[q][j] for i in range(4) for j in range(4)))
            Q[p, q] = sum((e[p][i] * e[q][i] for i in range(4))) / ro - sum((k[i] * e[p][i] for i in range(4))) * sum((k[i] * e[q][i] for i in range(4))) / ro - sum((Ga[w][i][j] * l[w] * e[p][i] * e[q][j] for w in range(4) for i in range(4) for j in range(4)))
    I = H ** (-1)
    return sum((I[p, q] * Q[p, q] for p in range(2) for q in range(2)))
for i in range(4, 16):
    t = F(i) / 16
    w = [leaf(t, s.rb + (1 - s.rb) * F(u) / 64, th) for u in (1, 32, 63) for th in (F(1) / 2, F(3) / 2)]
    if min(w) < 0:
        cases.append((f'M12 taub={i}/16: a leaf with expansion {float(min(w)):.3f} at a point', X0, {'taub': f'{i}/16'}, ['expansion'], f'M12 tau={i / 16:.10g} (s)'))
        break
else:
    raise SystemExit('no negative expansion found')
for i, N_ in [(i, 16) for i in range(1, 16)] + [(i, 256) for i in range(241, 256)]:
    if min((s.emb('o', F(i) / N_, q)[0] for q in cs)) < 1:
        cases.append((f'M13 taub={i}/{N_}: outer surface already at r<M at a point', X0, {'taub': f'{i}/{N_}'}, ['signal', *cells, 'm13'], 'M13'))
        break
cases.append(('M13 taub=1/2: later than the latest start (false by floating point only)', X0, {'taub': '1/2'}, ['signal', *cells, 'm13'], 'M13'))
bad = 0
for i, (name, X, over, cmd, label) in enumerate(cases):
    f = os.path.join(wd, f'neg{i}')
    d = dict(d0)
    d['X'] = X
    E.dump(d, f + '.json')
    E.write(E.Sol(f + '.json'), f + '.txt', over)
    r = subprocess.run([binf, cmd[0], f + '.txt', *cmd[1:]], capture_output=True, text=True)
    w = [l for l in r.stdout.split('\n') if 'FAIL' in l and (not l.startswith(cmd[0] + ' FAIL'))]
    ok = r.returncode == 1 and any((label in l for l in w))
    bad += not ok
    print('rejected' if ok else 'NOT REJECTED', name, '|', len(w), 'line(s) with FAIL, the named one:', ([l for l in w if label in l] + [r.stderr[-200:]])[0][:90], flush=True)
    os.remove(f + '.json')
    os.remove(f + '.txt')
print('negative', 'PASSED' if not bad else 'FAILED', f'{len(cases) - bad} of {len(cases)} rejected')
sys.exit(bad > 0)
