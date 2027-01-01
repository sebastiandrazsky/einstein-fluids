"""check_extra.py cert_binary data.txt FILE N seed: 50 digit check of the functions behind the global conditions, by definitions which the program does not use.
Expansion of a sphere = d/de log(area element) of the sphere displaced by e*l, l the outgoing null normal (no Christoffel symbols); metric in the shell and outside from verify_mp.py.
Speed: condition M13 of CONDITIONS.md.  Quantities of M6 to M10: derivatives at fixed Kerr angle by solving for the shell angle.  vstar and U: integrals along the geodesics."""
import sys, os, subprocess, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'reference'))
import mpmath as mp, verify_mp as V
from export import Sol as ESol, constants
binf, dat, sol, N = sys.argv[1:5]
N = int(N)
rnd = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
s = V.Sol(V.read(sol))
F = mp.mpf
k1 = F(10) ** (-8)
dy = lambda lo, hi: round((lo + (hi - lo) * rnd.random()) * 2 ** 20) / 2 ** 20
c = constants(ESol(sol), {})
fr = lambda x: F(x.numerator) / x.denominator
c = {k: fr(v) for k, v in c.items()}
m = s.m
worst = {}
cnt = 0
# the value must lie in the enclosure up to 1e-14 relative for the error of the reference (differences, step 1e-8)

def cmp(name, row, k, ref):
    global cnt
    v, r = (F(float(row[k])), float(row[k + 1]))
    e = abs(v - ref)
    sc = max(abs(ref), F('1e-3'))
    cnt += 1
    o = worst.setdefault(name, [F(0), 0])
    o[0] = max(o[0], e / sc)
    o[1] += e > r + F(10) ** (-14) * sc
# null covector n+mu N, N timelike conormal of the slice

def outgoing(g, n, Nv):
    gi = g ** (-1)
    ip = lambda a, b: sum((gi[i, j] * a[i] * b[j] for i in range(4) for j in range(4)))
    NN, nN, nn = (ip(Nv, Nv), ip(n, Nv), ip(n, n))
    mu = (mp.sqrt(nN ** 2 - NN * nn) - nN) / NN
    l = [a + mu * b for a, b in zip(n, Nv)]
    return ([sum((gi[i, j] * l[j] for j in range(4))) for i in range(4)], -NN)
# Y(th,ph) point, cov(th,ph,g) -> (n,N); area element of the displaced sphere

def theta(gf, Y, cov, th, ph):

    def area(e):
        P = lambda u, f: [y + e * l for y, l in zip(Y(u, f), outgoing(gf(Y(u, f)), *cov(u, f))[0])]
        g = gf(P(th, ph))
        A = [(p - q) / (2 * k1) for p, q in zip(P(th + k1, ph), P(th - k1, ph))]
        B = [(p - q) / (2 * k1) for p, q in zip(P(th, ph + k1), P(th, ph - k1))]
        ip = lambda a, b: sum((g[i, j] * a[i] * b[j] for i in range(4) for j in range(4)))
        return mp.log(ip(A, A) * ip(B, B) - ip(A, B) ** 2) / 2
    e = F(10) ** (-9)
    return ((area(e) - area(-e)) / (2 * e), outgoing(gf(Y(th, ph)), *cov(th, ph))[1])
# (v,r,cos th,phi)

def kerr(M, a):

    def g(P):
        r, u = (P[1], P[2])
        s2 = 1 - u * u
        S = r * r + a * a * u * u
        w = 2 * M * r / S
        h = mp.zeros(4)
        h[0, 0] = w - 1
        h[0, 1] = h[1, 0] = 1
        h[0, 3] = h[3, 0] = -a * w * s2
        h[1, 3] = h[3, 1] = -a * s2
        h[2, 2] = S / s2
        h[3, 3] = s2 * (r * r + a * a + a * a * w * s2)
        return h
    return g
ang = lambda ch, p: mp.asin(F(p)) if ch else mp.acos(F(p))
x = F(12) / 10
vst = lambda r: c['vs'] - mp.quad(lambda q: mp.sqrt(q / (2 * m)) / (1 + mp.sqrt(2 * m / q)), [2 * m, r])
taub = c['taub']
Q = []
ref = []
# leaves of the shell
for i in range(N):
    ch, t, u, p = (i % 2, dy(0, 1), dy(0, 1), dy(0.02, 0.74))
    ro = s.rb + (1 - s.rb) * F(u)
    Y = lambda a, f, t=F(t), ro=ro: [t, ro * mp.sin(a) * mp.cos(f), ro * mp.sin(a) * mp.sin(f), ro * mp.cos(a)]
    cov = lambda a, f, ro=ro: ([F(0), mp.sin(a) * mp.cos(f) / ro, mp.sin(a) * mp.sin(f) / ro, mp.cos(a) / ro], [F(1), F(0), F(0), F(0)])
    Q.append(f'B {ch} {t!r} {u!r} {p!r}')
    ref.append(('expansion shell',) + theta(s.metric, Y, cov, ang(ch, p), x))
# spheres outside and in the gap; the last N outside at tau=0 and tau=taub, where M12 is used
for i in range(3 * N):
    sd, ch, t, e, p = (i % 2 if i < 2 * N else 0, i // 2 % 2, (dy(0, 0.5) if i % 2 else dy(0, 1)) if i < 2 * N else float(taub) if i % 2 else 0.0, dy(0.01, 1), dy(0.02, 0.74))
    T, E = (F(t), F(e))
    side = 'oi'[sd]
    rb, vb = (c['rc'], c['vc'])

    def Y(a, f, T=T, E=E, sd=sd, side=side):
        X = s.X4(side, T, a)
        return [E * (X[0] - X[1]) + X[1], X[1], X[2], f] if sd == 0 else [(1 - E) * X[0] + E * vb, (1 - E) * X[1] + E * rb, X[2], f]

    def cov(a, f, Y=Y, T=T, E=E, sd=sd, side=side):
        h = F(10) ** (-20)
        A, B = (Y(a + h, f), Y(a - h, f))
        dv, dr, dc = [(A[j] - B[j]) / (2 * h) for j in range(3)]
        sn = mp.sqrt(1 - Y(a, f)[2] ** 2)
        t1 = -dc / sn
        n = [F(0), t1, dr / sn, F(0)]
        # n and N fix the positive factor of l; for the Kerr region N is also the conormal of the slice v-r=W
        return (n, [t1, -t1, (dv - dr) / sn, F(0)])
    # gap: conormal of the slice spanned by the spheres, -g^{-1}(N,N)

    def slice_(a, f):
        h = F(10) ** (-20)
        A, B = (Y(a + h, f), Y(a - h, f))
        dv, dr, dc = [(A[j] - B[j]) / (2 * h) for j in range(3)]
        P0 = Y(a, f)
        sn = mp.sqrt(1 - P0[2] ** 2)
        X = s.X4(side, T, a)
        De, Dv = (rb - X[1], vb - X[0])
        N = [De * dc, -Dv * dc, Dv * dr - De * dv, F(0)]
        gi = kerr(m, F(0))(P0) ** (-1)
        return -sum((gi[i, j] * N[i] * N[j] for i in range(4) for j in range(4))) / sn ** 2
    Q.append(f'X {sd} {ch} {t!r} {e!r} {p!r}')
    th, q = theta(kerr(m if sd else E, F(0) if sd else E * s.a), Y, cov, ang(ch, p), x)
    ref.append(('expansion ' + ('gap' if sd else 'Kerr region'), th, slice_(ang(ch, p), x) if sd else q))
# speed d ln|x|/d tau at fixed theta
for i in range(N):
    ch, t, u, p = (i % 2, dy(0, 1), dy(0, 1), dy(0.02, 0.74))
    a = ang(ch, p)
    ro = s.rb + (1 - s.rb) * F(u)
    g = s.metric([F(t), ro * mp.sin(a), F(0), ro * mp.cos(a)])
    e = [[1, 0, 0, 0], [0, mp.sin(a), 0, mp.cos(a)], [0, 0, ro * mp.sin(a), 0]]
    G = [[sum((g[i, j] * A[i] * B[j] for i in range(4) for j in range(4))) for B in e] for A in e]
    ga = lambda i, j: G[i][j] - G[i][2] * G[j][2] / G[2][2]
    Q.append(f'V {ch} {t!r} {u!r} {p!r}')
    ref.append(('speed', (-ga(0, 1) + mp.sqrt(ga(0, 1) ** 2 - ga(0, 0) * ga(1, 1))) / ga(1, 1) / ro, None))
out = [l.split() for l in subprocess.run([binf, 'thin', dat, repr(float(c['rc'])), repr(float(c['vc']))], input='\n'.join(Q) + '\n', capture_output=True, text=True, check=True).stdout.split('\n') if l]
assert len(out) == len(Q)
dvc = abs(F(float(c['vc'])) - c['vc']) + abs(F(float(c['rc'])) - c['rc'])
assert dvc < F('1e-15')
refused = 0
for (n, r, q), o in zip(ref, out):
    # the hypersurface v-r=W is not spacelike there (50 digits), the expansion is not defined and the program refuses it
    if n == 'expansion Kerr region' and q <= 0 and (float(o[0]) >= 1e+199):
        refused += 1
        continue
    cmp(n, o, 0, r)
    if q is not None:
        cmp(n + ', slice', o, 2, q)
# M6 to M10
P = [(i % 2, dy(0.01, 0.99), dy(0.02, 0.98)) for i in range(2 * N)]
o = [l.split() for l in subprocess.run([binf, 'thinq', dat], input=''.join(('%d %r %r\n' % p for p in P)), capture_output=True, text=True, check=True).stdout.split('\n') if l]
h = F(10) ** (-15)
for (sd, t, q), row in zip(P, o):
    T = F(t)
    side = 'oi'[sd]
    a0 = mp.acos(mp.sqrt(F(q)))
    X = lambda T, a: s.X4(side, T, a)
    C = X(T, a0)[2]
    Z = (X(T, a0 + h)[2] - X(T, a0 - h)[2]) / (mp.cos(a0 + h) - mp.cos(a0 - h))
    Yy = (1 - C * C) / mp.sin(a0) ** 2
    fv = lambda x: x[0]
    fw = lambda x: x[0] - x[1]
    fh = (lambda x: x[0] - x[1] + 1 / x[1]) if sd == 0 else lambda x: x[0] - x[1] + m * m / (2 * (x[1] - m))
    fr_ = lambda x: -x[1]
    at = lambda dt: X(T + dt, mp.findroot(lambda a: X(T + dt, a)[2] - C, a0))
    xp, xm = (at(h), at(-h))
    Dt = lambda f: Z * (f(xp) - f(xm)) / (2 * h)
    tK = lambda a: mp.acos(X(T, a)[2])
    gr = (fh(X(T, a0 + h)) - fh(X(T, a0 - h))) / (tK(a0 + h) - tK(a0 - h))
    R = X(T, a0)[1]
    val = [Z, Yy, R - F(3) / 4, Dt(fv), Dt(fw), Dt(fh), Dt(fr_), Z ** 2 * (8 - (1 - C * C) - gr ** 2)] if sd == 0 else [Z, Yy, R - m, Dt(fv), Dt(fh), Dt(fr_), Z ** 2 * (m * m - gr ** 2)] + [m / 2 - sg * (fh(X(T, a0)) - fh(X(T, mp.pi / 4))) for sg in (1, -1)]
    assert len(row) == 2 * len(val)
    for k, v in enumerate(val):
        cmp('M6-M10 ' + ('gap side' if sd else 'Kerr side'), row, 2 * k, v)
rows = o[len(P):]
assert len(rows) == 3
us = []
for r, row in zip(('1.1', '1.5', '1.9'), rows):
    R = F(float(r)) * 2 * m
    cmp('vstar', row, 0, vst(R))
    us.append((R, F(float(row[2])), float(row[3])))
for (r1, u1, e1), (r2, u2, e2) in zip(us, us[1:]):
    cmp('U', [u1 - u2, e1 + e2], 0, 2 * mp.quad(lambda q: 1 / (1 - 2 * m / q), [r1, r2]))
bad = sum((v[1] for v in worst.values()))
print('check_extra: %d points where the slice is not spacelike, refused by the program as they must be' % refused)
print('check_extra: %d values; largest relative distance (values outside): ' % cnt + ', '.join(('%s %s (%d)' % (k, mp.nstr(v[0], 2), v[1]) for k, v in worst.items())))
print('check_extra', 'PASSED' if bad == 0 and cnt > 0 else 'FAILED')
sys.exit(bad > 0)
