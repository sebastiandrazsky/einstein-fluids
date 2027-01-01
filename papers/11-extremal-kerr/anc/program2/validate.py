"""validate.py cert_binary data.txt FILE N [seed]: values of the certificate program at N points of the body and 2N of the surfaces against ../reference/verify_mp.py
(here with 100 digits; metric rebuilt from its definition in (tau,x,y,z), Christoffel symbols and unit normals by differences; shares nothing with this program).
Decisive: every reference value lies in the enclosure given by the program.  Compared: metric, 8 pi T_ab, current; induced metrics, K of both sides, layer tensor S, its trace and S.K+."""
import sys, os, subprocess, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'reference'))
import mpmath as mp, verify_mp as V
# with 50 digits and the step 1e-10 the reference itself has relative errors up to 5e-8 near the axis (truncation, proportional to the square of the step), more than the radii of the program
mp.mp.dps = 100
binf, dat, sol, N = sys.argv[1:5]
N = int(N)
rnd = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 1)
s = V.Sol(V.read(sol))
F = mp.mpf
# difference step: 1e-10 in the body (three nested differences), 1e-14 at the surfaces (needed near the axis)

def step(k):
    V.HH = F(10) ** (-k)
    V.christ.__defaults__ = (V.HH,)
    V.einstein.__defaults__ = (V.HH,)

def dy(lo, hi, k=20):
    return round((lo + (hi - lo) * rnd.random()) * 2 ** k) / 2 ** k
pts = [(i % 2, dy(0, 1), dy(0, 1), dy(0.01, 0.75)) for i in range(N)]
sp = [(i // 2 % 2, i % 2, dy(0, 1), dy(0.01, 0.74)) for i in range(2 * N)]
if N >= 8:
    pts[0] = (0, 1 / 1024, 1 / 1024, 0.5)
    pts[1] = (1, 1023 / 1024, 1023 / 1024, 0.5)
    pts[2] = (0, 1 / 1024, 1023 / 1024, 1 / 1024)
    pts[3] = (1, 1023 / 1024, 1 / 1024, 1 / 1024)
    sp[0] = (0, 0, 1 / 1024, 1 / 1024)
    sp[1] = (0, 1, 1023 / 1024, 1 / 1024)
    sp[2] = (1, 0, 1 / 1024, 1 / 1024)
    sp[3] = (1, 1, 1023 / 1024, 1 / 1024)
inp = ''.join(('I %d %r %r %r\n' % p for p in pts)) + ''.join(('S %d %d %r %r\n' % p for p in sp))
R = [l.split() for l in subprocess.run([binf, 'eval', dat], input=inp, capture_output=True, text=True, check=True).stdout.split('\n') if l]
assert len(R) == 3 * N
cnt = viol = 0
worst = [F(0)] * 7
tight = 0.0
names = ('metric', '8piT', 'current', 'h', 'K-', 'K+', 'layer S')

def cmp(row, k, ref, sc, i):
    global cnt, viol, tight
    mid, rad = (F(float(row[2 * k])), float(row[2 * k + 1]))
    e = abs(mid - ref)
    cnt += 1
    worst[i] = max(worst[i], e / sc)
    tight = max(tight, rad / float(sc))
    if e > rad + F(10) ** (-15) * sc:
        viol += 1
        print('OUTSIDE', names[i], k, mp.nstr(ref, 12), mp.nstr(mid, 12), rad)
sym = lambda n: [(a, b) for a in range(n) for b in range(a, n)]
step(20)
for (ch, t, u, p), r in zip(pts, R[:N]):
    row = r[1:]
    assert row[-1] == '0'
    t, u, p = (F(t), F(u), F(p))
    q = mp.sqrt(1 - p * p)
    S, C = (p, q) if ch else (q, p)
    ro = s.rb + (1 - s.rb) * u
    X = [t, ro * S, F(0), ro * C]
    g, gi, E = V.einstein(s.metric, X)
    J = s.J(X)
    w = mp.sqrt(-mp.det(g))
    Z = [[1, 0, 0, 0], [0, X[1], 0, X[3]], [0, 0, ro * (1 if ch else S), 0], [0, ro, 0, -ro * S / C] if ch else [0, -ro * C / S, 0, ro]]
    tr = lambda M: [[sum((Z[a][i] * M[i, j] * Z[b][j] for i in range(4) for j in range(4))) for b in range(4)] for a in range(4)]
    gg, EE = (tr(g), tr(E))
    k = 0
    sc = max((abs(x) for v in gg for x in v))
    for a, b in sym(4):
        cmp(row, k, gg[a][b], sc, 0)
        k += 1
    # W=sqrt(-det g)|x|^3 in both charts (the program uses W^2=c times the determinant in chart 1)
    W = w * ro ** 3
    sc = max((abs(x) for v in EE for x in v))
    lo = [sum((g[i, j] * J[j] for j in range(4))) for i in range(4)]
    Jl = [sum((Z[a][i] * lo[i] for i in range(4))) * W for a in range(4)]
    sj = max((abs(x) for x in Jl))
    n = -sum((gi[a, b] * E[a, b] for a in range(4) for b in range(4)))
    for a, b in sym(5):
        if b < 4:
            cmp(row, k, EE[a][b], sc, 1)
        elif a < 4:
            cmp(row, k, Jl[a], sj, 2)
        else:
            cmp(row, k, n * W * W, abs(sum(EE[0])) * W * W / abs(g[0, 0]), 1)
        k += 1
step(20)
for (sd, ch, t, p), r in zip(sp, R[N:]):
    row = r[1:]
    assert row[-1] == '0'
    t, p = (F(t), F(p))
    th = mp.asin(p) if ch else mp.acos(p)
    hm, Km, hp, Kp = V.layer(s, 'oi'[sd], t, th)
    f = [1, 1, 1 / mp.sin(th)]
    k = 0
    for M, i in ((hm, 3), (hp, 3), (Km, 4), (Kp, 5)):
        sc = max((abs(M[a, b] * f[a] * f[b]) for a in range(3) for b in range(3)))
        for a, b in sym(3):
            cmp(row, k, M[a, b] * f[a] * f[b], sc, i)
            k += 1
    d = mp.sqrt(-mp.det(hp)) / mp.sin(th)
    j = [x * d for x in s.jS('oi'[sd], t, th, hp)]
    jl = [sum((hp[a, b] * j[b] for b in range(3))) * f[a] for a in range(3)]
    idx = {ab: 24 + n for n, ab in enumerate(sym(4))}
    for a in range(3):
        cmp(row, idx[a, 3], jl[a], max((abs(x) for x in jl)), 2)
    # 8 pi S=-(L-h tr L), its trace n and S^{ab}K+_{ab} in the frame d_t,d_theta,d_phi/sin (program: n*W^2 and -S.K+ * W^4, W^2=-det h)
    fr = lambda M: mp.matrix([[M[a, b] * f[a] * f[b] for b in range(3)] for a in range(3)])
    H, Lk, P = (fr(hp), fr(Kp - Km), fr(Kp))
    Hi = H ** (-1)
    tL = sum((Hi[a, b] * Lk[a, b] for a in range(3) for b in range(3)))
    S_ = -(Lk - H * tL)
    W2 = -mp.det(H)
    up = Hi * S_ * Hi
    sK = max((abs(Kp[a, b] * f[a] * f[b]) for a in range(3) for b in range(3)))
    for a in range(3):
        for b in range(a, 3):
            cmp(row, idx[a, b], S_[a, b], sK, 6)
    cmp(row, idx[3, 3], -sum((Hi[a, b] * S_[a, b] for a in range(3) for b in range(3))) * W2, sK * W2 * max(1, mp.norm(Hi)), 6)
    cmp(row, 34 + 1, -sum((up[a, b] * P[a, b] for a in range(3) for b in range(3))) * W2 ** 2, (sK * W2 * mp.norm(Hi)) ** 2, 6)
print('validate: %d values, %d outside the enclosure; largest relative distance: ' % (cnt, viol) + ', '.join(('%s %s' % (n, mp.nstr(x, 2)) for n, x in zip(names, worst))) + '; largest relative radius %.1e' % tight)
print('validate', 'PASSED' if viol == 0 and cnt > 0 else 'FAILED')
sys.exit(viol > 0)
