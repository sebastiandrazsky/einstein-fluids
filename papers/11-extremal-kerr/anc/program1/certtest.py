"""certtest.py file [N] [seed]: containment test.  In N random boxes of the body and of each layer the values from ../reference/verify_mp.py (50 digits: metric from the
coefficients, Christoffel symbols, unit normals, central differences) at a random point of the box must lie in polynomial +- remainder of cert.cpp.  Exit code 1 if one does not."""
import sys, random
from certlib import *
sys.path.insert(0, os.path.join(HERE, '..', 'reference'))
import verify_mp as V
mp, F = (V.mp, V.F)

def sol50(fn, o):
    # the object with rb = the double
    s = V.Sol(V.read(fn))
    s.rb = F(float(o[1][6]))
    s.b0 = s.rb ** 2
    return s

def ref_int(s, t, u, X, Fr):
    rho = s.rb + (1 - s.rb) * u
    w = 2 / (1 + X * X)
    P = [t, rho * X * w, F(0), rho * (w - 1)]
    g, gi, G = V.einstein(s.metric, P)
    J = s.J(P)
    sq = mp.sqrt(-mp.det(g))
    Fr = mp.matrix(Fr.tolist())
    dF = mp.det(Fr)
    Gf = Fr * G * Fr.T
    low = [sum((g[a, b] * J[b] for b in range(4))) for a in range(4)]
    jl = [sq * dF * sum((Fr[a, i] * low[i] for i in range(4))) for a in range(4)]
    R = -sum((gi[a, b] * G[a, b] for a in range(4) for b in range(4)))
    mg = -mp.det(g) * dF ** 2
    jj = -sum((low[a] * J[a] for a in range(4))) * (sq * dF) ** 2
    r = []
    for a in range(4):
        r += [Gf[a, b] for b in range(a, 4)] + [jl[a]]
    return r + [R * mg, jj - mg * R * R, mg, -g[0, 0], -low[0] * sq, R] + [g[a, b] for a in range(1, 4) for b in range(a, 4)]

def ref_surf(s, sd, t, Xs):
    # chart (tau,X,Y): dtheta=w dX, dphi=dY/X
    side = 'oi'[sd]
    th = 2 * mp.atan(Xs)
    hm, Km, hp, Kp = V.layer(s, side, t, th)
    Lm = Kp - Km
    hi = hp ** (-1)
    tr = sum((hi[a, b] * Lm[a, b] for a in range(3) for b in range(3)))
    Sab = -(Lm - hp * tr)
    w = 2 / (1 + Xs ** 2)
    cc = [1, w, 1 / Xs]
    up = hi * Sab * hi
    SK = -sum((up[a, b] * Kp[a, b] for a in range(3) for b in range(3)))
    nS = -2 * tr
    js = s.jS(side, t, th, hp)
    dt = mp.sqrt(-mp.det(hp)) * w / Xs
    jl = [dt * cc[a] * sum((hp[a, b] * js[b] for b in range(3))) for a in range(3)]
    jj = -sum((hp[a, b] * js[a] * js[b] for a in range(3) for b in range(3))) * dt ** 2
    r = []
    for a in range(3):
        r += [Sab[a, b] * cc[a] * cc[b] for b in range(a, 3)] + [jl[a]]
    e = V.HH
    f = lambda t, th: s.X4(side, t, th)
    tk = lambda t, th: mp.acos(f(t, th)[2])
    D = lambda g: (g(e) - g(-e)) / (2 * e)
    x = f(t, th)
    Y = (1 - x[2] ** 2) / mp.sin(th) ** 2
    Z = -D(lambda q: f(t, th + q)[2]) / mp.sin(th)
    Vt, Vh = (D(lambda q: f(t + q, th)[0]), D(lambda q: f(t, th + q)[0]))
    jac = mp.sqrt(Y) * (Vt * D(lambda q: tk(t, th + q)) - Vh * D(lambda q: tk(t + q, th)))
    return r + [nS * dt ** 2, jj - nS ** 2 * dt ** 2, nS, SK, Y, Z, jac, x[1], Vt - D(lambda q: f(t + q, th)[1]), -hp[0, 0], -jl[0]] + [(hm - hp)[a, b] * cc[a] * cc[b] for a in range(3) for b in range(a, 3)]

def basis_null(gi, tang, up, tm):
    """conormals of the 2-surface with the tangents tang: Nt(up)=0, Nt(tm)=1 ; Nr(up)=1, Nr(tm)=0 ; the null covector Nr-al*Nt, al the larger root"""
    M = mp.matrix([list(up), list(tm)] + [list(x) for x in tang])
    Mi = M ** (-1)
    Nr = [Mi[a, 0] for a in range(4)]
    Nt = [Mi[a, 1] for a in range(4)]
    ip = lambda x, y: sum((gi[a, b] * x[a] * y[b] for a in range(4) for b in range(4)))
    tt, tr, rr = (ip(Nt, Nt), ip(Nt, Nr), ip(Nr, Nr))
    d = mp.sqrt(tr * tr - tt * rr)
    al = max((tr - d) / tt, (tr + d) / tt)
    return ([x - al * y for x, y in zip(Nr, Nt)], -tt)

def expansion(gf, Psi, tm):
    """sphere Psi(s,th,ph) in any coordinates: -sigma^{AB} l(nabla_A X_B) with l(d_s Psi)=1, l the outgoing future null covector, and -g^{-1}(Nt,Nt)"""
    h = V.HH
    S = [F(0)] * 3
    pt = lambda i=None, q=F(0), j=None, k=F(0): Psi(*[S[n] + (q if n == i else 0) + (k if n == j else 0) for n in range(3)])
    d1 = lambda i: [(x - y) / (2 * h) for x, y in zip(pt(i, h), pt(i, -h))]
    X = [d1(i) for i in range(3)]
    g, gi, G = V.christ(gf, pt())
    l, tt = basis_null(gi, X[1:], X[0], tm)

    def d2(i, j):
        if i == j:
            return [(x - 2 * y + z) / h ** 2 for x, y, z in zip(pt(i, h), pt(), pt(i, -h))]
        return [(a - b - c + d) / (4 * h * h) for a, b, c, d in zip(pt(i, h, j, h), pt(i, h, j, -h), pt(i, -h, j, h), pt(i, -h, j, -h))]
    R = range(4)
    sg = mp.matrix(2, 2)
    H = mp.matrix(2, 2)
    for A in (0, 1):
        for B in (0, 1):
            D = d2(A + 1, B + 1)
            sg[A, B] = sum((g[a, b] * X[A + 1][a] * X[B + 1][b] for a in R for b in R))
            H[A, B] = -sum((l[k] * (D[k] + sum((G[k][a][b] * X[A + 1][a] * X[B + 1][b] for a in R for b in R))) for k in R))
    si = sg ** (-1)
    return (sum((si[A, B] * H[A, B] for A in (0, 1) for B in (0, 1))), tt)

def ref_spheres(s, t, u, X):
    """kind 1: covector field l=d rho+y d tau with y from the metric at every point, theta=sigma^{AB}(d_A l_B-Gamma l) ; s from the induced metric of theta=const"""
    rho = s.rb + (1 - s.rb) * u
    th = 2 * mp.atan(X)
    P = [t, rho * mp.sin(th), F(0), rho * mp.cos(th)]

    def l(Q):
        gi = s.metric(Q) ** (-1)
        r = mp.sqrt(Q[1] ** 2 + Q[2] ** 2 + Q[3] ** 2)
        n = [F(0)] + [x / r for x in Q[1:]]
        Qq = sum((gi[0, i] * n[i] for i in range(4)))
        S = sum((gi[i, j] * n[i] * n[j] for i in range(4) for j in range(4)))
        y = (-Qq + mp.sqrt(Qq ** 2 - gi[0, 0] * S)) / gi[0, 0]
        return [y] + n[1:]
    g, gi, G = V.christ(s.metric, P)
    L = l(P)
    h = V.HH
    E = [[0, mp.cos(th), 0, -mp.sin(th)], [0, 0, 1, 0]]
    R = range(4)
    dl = [[(x - y) / (2 * h) for x, y in zip(l(V.shift(P, c, h)), l(V.shift(P, c, -h)))] for c in R]
    sg = mp.matrix(2, 2)
    H = mp.matrix(2, 2)
    for A in (0, 1):
        for B in (0, 1):
            sg[A, B] = sum((g[a, b] * E[A][a] * E[B][b] for a in R for b in R))
            H[A, B] = sum((E[A][a] * E[B][b] * (dl[a][b] - sum((G[k][a][b] * L[k] for k in R))) for a in R for b in R))
    si = sg ** (-1)
    vr = [0, mp.sin(th), 0, mp.cos(th)]
    B3 = [[1, 0, 0, 0], vr, [0, 0, 1, 0]]
    q = [[sum((g[a, b] * x[a] * y[b] for a in R for b in R)) for y in B3] for x in B3]
    c = lambda i, j: q[i][j] - q[i][2] * q[j][2] / q[2][2]
    return [rho * sum((si[A, B] * H[A, B] for A in (0, 1) for B in (0, 1))), (-c(0, 1) + mp.sqrt(c(0, 1) ** 2 - c(1, 1) * c(0, 0))) / c(1, 1), -gi[0, 0]]

def numbers(s, ch):
    m = s.m
    q = lambda k: F(ch[k].numerator) / ch[k].denominator * m
    Fs = lambda x: x ** 3 / 3 - x * x / 2 + x - mp.log(1 + x)
    vst = lambda r: q('vstar') - 4 * m * (Fs(mp.sqrt(r / (2 * m))) - Fs(F(1)))
    return dict(vstar=q('vstar'), ra=q('ra'), rc=q('rc'), vc=q('vc'), v1=q('v1'), va=vst(q('ra')), f=vst, U=lambda v, r: v - 2 * r - 4 * m * mp.log(r / (2 * m) - 1))

def ref_cuts(s, kind, t, e, X, ch):
    """kind 2: coordinates (v,r,cos th,ph) of Kerr(e,ea), sphere r=R, v=R+e(V-R) ; kinds 3,4 also by the closed formula M12(i)"""
    n = numbers(s, ch)
    th0 = 2 * mp.atan(X)
    side = 'o' if kind == 2 else 'i'
    a, M = (s.a * e, e) if kind == 2 else (F(0), s.m)

    def gf(Y):
        S = Y[1] ** 2 + a * a * Y[2] ** 2
        s2 = 1 - Y[2] ** 2
        w = 2 * M * Y[1] / S
        g = mp.zeros(4)
        g[0, 0] = w - 1
        g[0, 1] = g[1, 0] = 1
        g[0, 3] = g[3, 0] = -a * w * s2
        g[1, 3] = g[3, 1] = -a * s2
        g[2, 2] = S / s2
        g[3, 3] = s2 * (Y[1] ** 2 + a * a + a * a * w * s2)
        return g
    if kind > 2:
        rb, vb = (n['ra'], n['va']) if kind == 3 else (n['rc'], n['vc'])

    def Psi(q, th, ph):
        v, r, u, p = s.X4(side, t, th0 + th, ph)
        if kind == 2:
            return [e * (v - r) + r + q, r + q, u, p]
        z = 1 - e + q
        return [vb + z * (v - vb), rb + z * (r - rb), u, p]
    th, tt = expansion(gf, Psi, [1, 0, 0, 0])

    def ks(q, x, y):
        h = 2 * mp.atan(mp.sqrt(x * x + y * y)) - th0
        v, r, u, p = Psi(q, h, mp.atan2(y, x))
        sn = mp.sqrt(1 - u * u)
        return [sn * (r * mp.cos(p) - a * mp.sin(p)), sn * (r * mp.sin(p) + a * mp.cos(p)), r * u]
    D = mp.matrix([[(p - q) / (2 * V.HH) for p, q in zip(ks(*[F(V.HH * (i == j)) + (X if j == 1 else 0) for j in range(3)]), ks(*[-F(V.HH * (i == j)) + (X if j == 1 else 0) for j in range(3)]))] for i in range(3)])
    det = mp.det(D)
    v, r, u, p = s.X4(side, t, th0, 0)
    out = [th * det, tt * det ** 2, det] + ([F(1), F(1)] if kind == 2 else [r - rb, rb - 2 * s.m])
    # closed formula with d/dth_K by differences
    if kind > 2:
        h = F(10) ** (-12)
        f0 = lambda th: [Psi(0, th, 0)[k] for k in (0, 1)] + [mp.acos(Psi(0, th, 0)[2])]
        A, B, C = (f0(h), f0(F(0)), f0(-h))
        tk = (A[2] - C[2]) / (2 * h)
        tkk = (A[2] - 2 * B[2] + C[2]) / h ** 2
        d1 = [(A[k] - C[k]) / (2 * h) for k in (0, 1)]
        d2 = [(A[k] - 2 * B[k] + C[k]) / h ** 2 for k in (0, 1)]
        gp, rp = [x / tk for x in d1]
        gg, rr = [(y - x / tk * tkk) / tk ** 2 for x, y in zip(d1, d2)]
        r = B[1]
        f = 1 - 2 * s.m / r
        fp = 2 * s.m / r ** 2
        hh = r * r - f * gp * gp + 2 * gp * rp
        # g'(beta-f)+rho'+r^2 gamma=0, 2 beta=f-r^2 gamma^2 : g' r^2 gamma^2-2 r^2 gamma+g' f-2 rho'=0
        ga = (2 * rp - gp * f) * -1 / (r * r + mp.sqrt(r ** 4 - gp * r * r * (gp * f - 2 * rp))) if gp != 0 or rp != 0 else F(0)
        be = (f - r * r * ga * ga) / 2
        closed = be / r + ga * mp.cot(B[2]) - ((be - f) * (gg + fp * gp ** 2 / 2 - r) + rr + f * fp * gp ** 2 / 2 - fp * gp * rp - r * f + 2 * r * ga * rp) / hh
        Xs = [(p - q) / (2 * V.HH) for p, q in zip(Psi(V.HH, 0, 0), Psi(-V.HH, 0, 0))]
        dth = 0
        lam = -f * Xs[0] + Xs[1] + be * Xs[0]
        out.append(closed / lam * det - th * det)
    return out

def ref_boundary(s, sd, t, X, ch):
    # derivative along th_K
    side = 'oi'[sd]
    n = numbers(s, ch)
    th = 2 * mp.atan(X)
    c = mp.cos(th) ** 2
    h = V.HH
    x4 = lambda t, th: s.X4(side, t, th)
    D = lambda f: (f(h) - f(-h)) / (2 * h)
    m = s.m
    tK = lambda t, th: mp.acos(x4(t, th)[2])
    wh = lambda t, th: (lambda v, r: v - r + (1 / r if sd == 0 else m * m / (2 * (r - m))))(*x4(t, th)[:2])
    Z = -D(lambda q: x4(t, th + q)[2]) / mp.sin(th)
    Y = (1 - x4(t, th)[2] ** 2) / mp.sin(th) ** 2
    slip = -D(lambda q: tK(t + q, th)) / D(lambda q: tK(t, th + q))
    d = lambda f: Z * D(lambda q: f(t + q, th + slip * q))
    v, r = x4(t, th)[:2]
    grad = D(lambda q: wh(t, th + q)) / D(lambda q: tK(t, th + q))
    m8 = (8 - (1 - c) * Y - grad ** 2) * Z * Z if sd == 0 else (m * m - grad ** 2) * Z * Z
    return [Z, Y, r, v, d(lambda t, h_: x4(t, h_)[0]), d(lambda t, h_: x4(t, h_)[0] - x4(t, h_)[1]), d(wh), m8, -d(lambda t, h_: x4(t, h_)[1]), wh(t, th), v - n['f'](r) if sd else F(1)]

def ref_conds(s, kind, t, X, ch):
    n = numbers(s, ch)
    v, r = s.X4('i', t, 2 * mp.atan(X))[:2]
    m2 = 2 * s.m
    U = n['U']
    if kind == 3:
        return [n['ra'] - m2, s.r0 - n['ra'], v - n['va'], U(n['va'], n['ra']) - U(v, r)]
    return [r - m2, U(v, r) - U(n['va'], n['ra']), n['v1'] - n['vstar'], n['vc'] - n['v1'], n['rc'] - m2, v - n['vc'], r - n['rc'], U(n['vc'], n['rc']) - U(v, r), 2 * (n['rc'] - m2) / (1 - m2 / n['rc']) - (n['vc'] - n['v1'])]

def compare(L, o, D, ref):
    # tol: rounding of the evaluation of the polynomial in this test
    v, r = L.pol(o, D)
    e = np.array([abs(float(F(a) - F(float(b)))) for a, b in zip(ref, v)])
    tol = 1e-13 * (1 + np.abs(v))
    return (e, r, bool((e <= r + tol).all()), (e / (r + 1e-15 * (1 + np.abs(v)))).max())

def run(fn, N=10, seed=1, lib=None, quiet=False):
    L = Lib(lib)
    o = load(fn)
    L.set(o)
    s = sol50(fn, o)
    rnd = random.Random(seed)
    bad = 0
    mxs = [0, 0]
    for it in range(N):
        for kind in (None, 0, 1):
            h = 10 ** rnd.uniform(-3.5, -1.8)
            c = [rnd.random() * 0.96 + 0.02 for _ in range(3)]
            D = [rnd.uniform(-1, 1) for _ in range(3)]
            if it % 4 == 0:
                D = [rnd.choice((-1.0, 1.0)) for _ in range(3)]
            # no enclosure (nan): smaller box ; none at any size counts as not contained
            for _ in range(14):
                a, Fr = L.interior(*c, h, h, h) if kind is None else (L.surface(kind, c[0], c[1], h, h), None)
                if np.isfinite(a).all():
                    break
                h /= 4
            if kind is None:
                ref = ref_int(s, *[F(c[i]) + F(h) * F(D[i]) for i in range(3)], Fr)
            else:
                D[2] = 0.0
                ref = ref_surf(s, kind, *[F(c[i]) + F(h) * F(D[i]) for i in range(2)])
            e, r, ok, q = compare(L, a, D, ref)
            bad += not ok
            mxs[0] = max(mxs[0], q)
            mxs[1] = max(mxs[1], e.max())
            if not quiet or not ok:
                print({None: 'body ', 0: 'outer', 1: 'inner'}[kind], np.round(c[:3 if kind is None else 2], 3), f'h {h:.1e} largest error {e.max():.1e} radius {r.max():.1e} error/radius {q:.3f}', 'contained' if ok else f'NOT CONTAINED {np.where(e > r + 1e-13)[0]}', flush=True)
    print(fn, 'boxes', 3 * N, 'not contained', bad, 'largest error/radius %.3f' % mxs[0])
    return bad

def elementary(N=40, seed=3, quiet=False):
    """remainders of 1/x, sqrt, log and of the product on wide intervals, at the corners, where the truncation error is of the size of the remainder"""
    L = Lib()
    rnd = random.Random(seed)
    bad = 0
    mx = [0] * 5
    f = [lambda x, y: 1 / x, lambda x, y: mp.sqrt(x), lambda x, y: mp.log(x), lambda x, y: x * x, lambda x, y: (x * y) ** 2]
    for it in range(N):
        for op in range(5):
            c0 = rnd.uniform(0.3, 5) * (rnd.choice((-1, 1)) if op in (0, 3, 4) else 1)
            w = rnd.uniform(0.05, 0.45) * abs(c0)
            q = rnd.random()
            c1, c2 = (w * q, w * (1 - q))
            a = L.elem(op, c0, c1, c2)
            for D in [(x, y, z) for x in (-1.0, 1.0) for y in (-1.0, 1.0) for z in (-1.0, 1.0)]:
                x = F(c0) + F(c1) * F(D[0]) + F(c2) * F(D[1])
                y = F(c0) - F(c1) * F(D[0]) + F(c2) * F(D[2])
                e, r, ok, k = compare(L, a, D, [f[op](x, y)])
                bad += not ok
                mx[op] = max(mx[op], k)
                if not ok and (not quiet):
                    print('elem', op, 'NOT CONTAINED', e, r)
    print('elementary functions: points', 40 * N, 'not contained', bad, 'largest error/radius for inv, sqrt, log, square, product', np.round(mx, 3))
    return bad

def gauss(fn, N=6, seed=4):
    """a third check of the relative signs: 2 G(n,n) = -2 S.K+ + (tr L)^2 - L.L on both surfaces (Gauss equation, the outside is vacuum), 50 digits, with S.K+ from cert.cpp and G from the metric of the body"""
    L = Lib()
    o = load(fn)
    L.set(o)
    s = sol50(fn, o)
    rnd = random.Random(seed)
    mx = 0
    for it in range(N):
        for sd in (0, 1):
            t, X = (rnd.random() * 0.9 + 0.05, rnd.random() * 0.8 + 0.1)
            T_, X_ = (F(t), F(X))
            th = 2 * mp.atan(X_)
            hm, Km, hp, Kp = V.layer(s, 'oi'[sd], T_, th)
            Lm = Kp - Km
            hi = hp ** (-1)
            R = range(3)
            tr = sum((hi[a, b] * Lm[a, b] for a in R for b in R))
            up = hi * Lm * hi
            LL = sum((up[a, b] * Lm[a, b] for a in R for b in R))
            rho = F(1) if sd == 0 else s.rb
            P = [T_, rho * mp.sin(th), F(0), rho * mp.cos(th)]
            g, gi, G = V.einstein(s.metric, P)
            n = [0, mp.sin(th), 0, mp.cos(th)]
            q = range(4)
            nn = sum((gi[a, b] * n[a] * n[b] for a in q for b in q))
            nu = [sum((gi[a, b] * n[b] for b in q)) for a in q]
            Gn = sum((G[a, b] * nu[a] * nu[b] for a in q for b in q)) / nn
            v = L.surface(sd, t, X)[12, 0]
            mx = max(mx, abs(float(2 * Gn - (2 * F(float(v)) + tr ** 2 - LL))))
    print(fn, 'Gauss identity on both surfaces, points', 2 * N, 'largest error %.1e' % mx)
    return int(mx > 1e-09)

def more(fn, ch, taub, N=6, seed=2, quiet=False):
    """M6 to M16: spheres, slices, signal speed, boundary functions"""
    L = Lib()
    o = load(fn)
    L.set(o)
    L.setchoice(ch)
    s = sol50(fn, o)
    rnd = random.Random(seed)
    bad = 0
    mx = 0
    form = 0
    shr = nu = 0
    for it in range(N):
        # asked=1,2: at the times at which the condition is asked (tau=0, tau_b); there the program must have an enclosure
        for kind, asked in (('b0', 0), ('b1', 0), ('c3', 0), ('c4', 1), (1, 0), (2, 0), (3, 0), (4, 1), (2, 1), (2, 2), (3, 1), ('c3', 1)):
            h = 10 ** rnd.uniform(-3.5, -1.8)
            c = [rnd.random() * 0.96 + 0.02 for _ in range(3)]
            D = [rnd.uniform(-1, 1) for _ in range(3)] if it % 4 else [rnd.choice((-1.0, 1.0)) for _ in range(3)]
            if kind in (3, 'c3'):
                c[0] = 0.002 + rnd.random() * 0.05
                h = min(h, 0.002)
            if kind in (3, 'c3') and asked or (kind == 2 and asked == 1):
                h = min(h, 2.0 ** (-17))
                c[0] = h
            if kind in (4, 'c4') or asked == 2:
                c[0] = taub
            # a wide box may have no enclosure (the program says so with nan and certifies nothing): then the box is made smaller
            # no enclosure at any size: right only if the 50-digit reference is undefined at this point too (slice not spacelike, or R_i<2m in U), and never at a time at which the condition is asked
            for _ in range(14):
                a = (L.boundary(0, int(kind[1]), c[0], c[1], h, h) if kind[0] == 'b' else L.boundary(int(kind[1]), 1, c[0], c[1], h, h)) if isinstance(kind, str) else L.extra(kind, *c, h, h, h)
                if np.isfinite(a).all():
                    break
                h /= 4
                shr += 1
            else:
                P = [F(x) for x in c]
                try:
                    ref = ref_conds(s, int(kind[1]), P[0], P[1], ch) if isinstance(kind, str) and kind[0] == 'c' else ref_cuts(s, kind, *P, ch) if kind in (2, 3, 4) else None
                    und = ref is not None and (any((isinstance(x, mp.mpc) and x.imag != 0 for x in ref)) or (kind in (2, 3, 4) and ref[1] <= 0))
                except (ValueError, ZeroDivisionError):
                    und = True
                ok = und and (not asked)
                bad += not ok
                nu += ok
                print('cond', kind, np.round(c, 3), 'no enclosure; reference:', 'undefined too' if und else 'DEFINED', *(['spacelike number', mp.nstr(ref[1], 5)] if und and kind in (2, 3, 4) else []), '' if ok else 'NOT CONTAINED', flush=True)
                continue
            P = [F(c[i]) + F(h) * F(D[i]) for i in range(3)]
            if isinstance(kind, str):
                D = [D[0], D[1], 0.0]
                k = int(kind[1])
                ref = ref_boundary(s, k, P[0], P[1], ch) if kind[0] == 'b' else ref_conds(s, k, P[0], P[1], ch)
            else:
                ref = ref_spheres(s, *P) if kind == 1 else ref_cuts(s, kind, *P, ch)
                if kind > 2:
                    form = max(form, abs(float(ref.pop())))
                a = a[:len(ref)]
            e, r, ok, q = compare(L, a, D, ref)
            bad += not ok
            mx = max(mx, q)
            if not quiet or not ok:
                print('cond', kind, np.round(c, 3), f'h {h:.1e} largest error {e.max():.1e} radius {r.max():.1e} error/radius {q:.3f}', 'contained' if ok else f'NOT CONTAINED {np.where(e > r + 1e-13)[0]} {e}', flush=True)
    print(fn, 'M6-M16: boxes', 12 * N, 'not contained', bad, 'largest error/radius %.3f' % mx, 'closed formula M12(i) against the general one: %.1e' % form, 'boxes made smaller', shr, 'undefined in program and reference', nu)
    return bad
if __name__ == '__main__':
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    ch = choices(load(sys.argv[1]))
    b = elementary() + gauss(sys.argv[1]) + run(sys.argv[1], N, seed) + more(sys.argv[1], ch, ch['taub'], N, seed + 1)
    sys.exit(1 if b else 0)
