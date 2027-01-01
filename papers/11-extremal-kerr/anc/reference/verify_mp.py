"""Reference values with 50-digit arithmetic (mpmath), used by the tests of both programs and by nothing else.  The metric is rebuilt from the coefficients, the
boundary values by a direct pull-back of the ingoing Kerr metric (M=1,a) and of the ingoing Schwarzschild metric (mass m), all derivatives by central differences with step 1e-10
in 50 digits, the Einstein tensor from the Christoffel symbols at points with y != 0, the second fundamental forms from derivatives of the unit normals.
Both normals point from the body into the vacuum.   usage: verify_mp.py file npoints seed [edges]"""
import sys, json, random
import mpmath as mp
mp.mp.dps = 50
F = mp.mpf
HH = F(10) ** (-10)
# data file -> dictionary of integers, doubles and the list X

def read(fn):
    z = json.load(open(fn))
    h = float.fromhex
    return {**z['degrees'], **{k: h(x) for k, x in z['parameters'].items()}, 'X': [h(x) for x in z['X']]}

class Sol:

    def __init__(s, d):
        for k in ('nr', 'nc', 'nt', 'nqo', 'nqi', 'nte', 'ntw', 'nqs', 'tri'):
            setattr(s, k, int(d[k]))
        for k in ('a', 'm', 'R0', 'R1', 'r0', 'r1', 'b0', 'Ascale'):
            setattr(s, k, F(float(d[k])))
        s.rb = mp.sqrt(s.b0)
        n = max(s.nr, 1)
        s.ij = [(i, j) for j in range(s.nc + 1) for i in range(s.nr + 1) if not s.tri or i * (s.nc + 1) + j * n <= n * (s.nc + 1)]
        nb = len(s.ij)
        X = [F(float(x)) for x in d['X']]
        k = 0

        def take(*sh):
            nonlocal k
            if not sh:
                k += 1
                return X[k - 1]
            return [take(*sh[1:]) for _ in range(sh[0])]
        s.P = take(10, nb, s.nt)
        s.Eo = take(4, s.nqo, s.nte)
        s.Ei = take(4, s.nqi, s.nte)
        s.nu = take(nb)
        s.om = take(nb, s.ntw)
        s.nSo = take(s.nqs)
        s.oSo = take(s.nqs, s.ntw)
        s.nSi = take(s.nqs)
        s.oSi = take(s.nqs, s.ntw)
        assert k == len(X)

    @staticmethod
    def leg(n, x):
        x = 2 * x - 1
        p = [F(1), x]
        for k in range(1, n):
            p.append(((2 * k + 1) * x * p[k] - k * p[k - 1]) / (k + 1))
        return p[:n]

    @staticmethod
    def cheb(n, x):
        x = 2 * x - 1
        p = [F(1), x]
        for k in range(1, n):
            p.append(2 * x * p[k] - p[k - 1])
        return p[:n]

    def emb(s, side, t, c):
        """r, v, cos(theta_K)/cos(theta), phi shift"""
        E, n, A, B = (s.Eo, s.nqo, s.R0, s.R1) if side == 'o' else (s.Ei, s.nqi, s.r0, s.r1)
        L, T = (s.leg(n, c), s.cheb(s.nte, t))
        f = [sum((E[i][p][b] * L[p] * T[b] for p in range(n) for b in range(s.nte))) for i in range(4)]
        return (A + (B - A) * t + 4 * t * (1 - t) * f[0], f[1], 1 + (1 - c) * f[2], f[3])

    def ext(s, side, Y):
        """exact exterior metric in (v,r,u=cos theta,phi)"""
        a, M = (s.a, F(1)) if side == 'o' else (F(0), s.m)
        r, u = (Y[1], Y[2])
        s2 = 1 - u * u
        S = r * r + a * a * u * u
        w = 2 * M * r / S
        g = mp.zeros(4)
        g[0, 0] = w - 1
        g[0, 1] = g[1, 0] = 1
        g[0, 3] = g[3, 0] = -a * w * s2
        g[1, 3] = g[3, 1] = -a * s2
        g[2, 2] = S / s2
        g[3, 3] = s2 * (r * r + a * a + a * a * w * s2)
        return g

    def X4(s, side, t, th, ph=0):
        r, v, c, p = s.emb(side, t, mp.cos(th) ** 2)
        return [v, r, mp.cos(th) * c, ph + p]

    def bdata(s, side, t, c):
        """induced metric of the surface on the unit sphere: A,Bm,C,D,E',Hm"""
        th = mp.acos(mp.sqrt(c))
        D = lambda f: [(p - q) / (2 * HH) for p, q in zip(f(HH), f(-HH))]
        x = s.X4(side, t, th)
        Xt = D(lambda e: s.X4(side, t + e, th))
        Xh = D(lambda e: s.X4(side, t, th + e))
        Xp = [0, 0, 0, 1]
        g = s.ext(side, x)
        ip = lambda A, B: sum((g[i, j] * A[i] * B[j] for i in range(4) for j in range(4)))
        S, co = (mp.sin(th), mp.cos(th))
        hpp = ip(Xp, Xp) / S ** 2
        return (ip(Xt, Xt), ip(Xt, Xh) / (S * co), ip(Xt, Xp) / S ** 2, hpp, (ip(Xh, Xh) - hpp * co ** 2) / S ** 2, ip(Xh, Xp) / (S ** 3 * co))

    def basis(s, S, Q):
        sg = S + Q
        u = (mp.sqrt(sg) - s.rb) / (1 - s.rb)
        c = Q / sg
        Lu, Lc = (s.leg(s.nr + 1, u), s.leg(s.nc + 1, c))
        return (u, c, [Lu[i] * Lc[j] for i, j in s.ij])

    def metric(s, X):
        t, x, y, z = X
        S, Q = (x * x + y * y, z * z)
        u, c, B = s.basis(S, Q)
        T = s.cheb(s.nt, t)
        r = s.R0 + (s.R1 - s.R0) * t
        wt = [r * s.Ascale, r, r, r] + [r * r] * 6
        P = [wt[k] * sum((B[b] * sum((s.P[k][b][n] * T[n] for n in range(s.nt))) for b in range(len(B)))) for k in range(10)]
        o = s.bdata('o', t, c)
        i = s.bdata('i', t, c)
        f = [u * p + (1 - u) * q for p, q in zip(o, i)]
        bu = 4 * u * (1 - u)
        v = 1 / (S + Q)
        A = f[0] + bu * P[0]
        Bm = (f[1] + bu * P[1]) * v
        Bp = P[2] * v
        C = (f[2] + bu * P[3]) * v
        Dt = f[3] + bu * P[4]
        D = Dt * v
        Ep = (f[4] + bu * P[5]) * v
        Fc, G = ((P[6] - Dt * v) * v, (P[7] - Dt * v) * v)
        Hm = (f[5] + bu * P[8]) * v * v
        Hp = P[9] * v * v
        E = Ep - Q * (Fc - 2 * G)
        B1, B2, H, I = ((Bm + Bp) / 2, (Bp - Bm) / 2, (Hm + Hp) / 2, (Hp - Hm) / 2)
        # dtau, rho drho, z dz, rho^2 dphi
        g = mp.zeros(4)
        e = [[1, 0, 0, 0], [0, x, y, 0], [0, 0, 0, z], [0, -y, x, 0]]
        for co, a1, a2 in ((A, 0, 0), (2 * B1, 0, 1), (2 * B2, 0, 2), (2 * C, 0, 3), (Fc, 1, 1), (2 * G, 1, 2), (2 * H, 1, 3), (2 * I, 2, 3)):
            for p in range(4):
                for q in range(4):
                    g[p, q] += co * (e[a1][p] * e[a2][q] + e[a2][p] * e[a1][q]) / 2
        g[1, 1] += D
        g[2, 2] += D
        g[3, 3] += E
        return g

    def J(s, X):
        """8 pi J (upper index): density nu d_tau + omega d_phi divided by sqrt(-det g)"""
        t, x, y, z = X
        _, _, B = s.basis(x * x + y * y, z * z)
        T = s.cheb(s.ntw, t) if s.ntw else []
        nu = sum((p * q for p, q in zip(s.nu, B)))
        om = sum((B[b] * s.om[b][n] * T[n] for b in range(len(B)) for n in range(s.ntw)))
        w = 1 / mp.sqrt(-mp.det(s.metric(X)))
        return [nu * w, -y * om * w, x * om * w, F(0)]

    def jS(s, side, t, th, h3):
        nS, oS = (s.nSo, s.oSo) if side == 'o' else (s.nSi, s.oSi)
        L = s.leg(s.nqs, mp.cos(th) ** 2)
        T = s.cheb(s.ntw, t) if s.ntw else []
        d = mp.sqrt(-mp.det(h3)) / mp.sin(th)
        return [sum((p * q for p, q in zip(nS, L))) / d, F(0), sum((L[i] * oS[i][n] * T[n] for i in range(s.nqs) for n in range(s.ntw))) / d]

def shift(X, c, e):
    Y = list(X)
    Y[c] += e
    return Y

def christ(gf, X, h=HH):
    g = gf(X)
    gi = g ** (-1)
    dg = [(gf(shift(X, c, h)) - gf(shift(X, c, -h))) / (2 * h) for c in range(4)]
    return (g, gi, [[[sum((gi[a, d] * (dg[b][d, c] + dg[c][d, b] - dg[d][b, c]) for d in range(4))) / 2 for c in range(4)] for b in range(4)] for a in range(4)])

def einstein(gf, X, h=HH):
    g, gi, G = christ(gf, X, h)
    dG = []
    for c in range(4):
        A, B = (christ(gf, shift(X, c, h), h)[2], christ(gf, shift(X, c, -h), h)[2])
        dG.append([[[(A[a][b][d] - B[a][b][d]) / (2 * h) for d in range(4)] for b in range(4)] for a in range(4)])
    R = mp.zeros(4)
    for b in range(4):
        for c in range(4):
            R[b, c] = sum((dG[a][a][b][c] - dG[c][a][b][a] for a in range(4))) + sum((G[a][a][d] * G[d][b][c] - G[a][c][d] * G[d][b][a] for a in range(4) for d in range(4)))
    sc = sum((gi[a, b] * R[a, b] for a in range(4) for b in range(4)))
    return (g, gi, R - g * sc / 2)

def frame(g):
    n = g.rows
    E = []
    for i in range(n):
        v = [F(int(k == i)) for k in range(n)]
        for e, sg in E:
            c = sg * sum((g[a, b] * v[a] * e[b] for a in range(n) for b in range(n)))
            v = [x - c * y for x, y in zip(v, e)]
        N = sum((g[a, b] * v[a] * v[b] for a in range(n) for b in range(n)))
        E.append(([x / mp.sqrt(abs(N)) for x in v], 1 if N > 0 else -1))
    return E

def test(T, J, g):
    """T_ab, J^a -> smallest eigenvalue of [[T,J],[J,n]] / T00, (|J|-n)/T00, smallest eigenvalue of (T-JJ/n)/T00, n/T00, T00 (frame along d_tau)"""
    n = g.rows
    E = frame(g)
    assert E[0][1] == -1 and all((e[1] == 1 for e in E[1:])), 'signature'
    t = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            t[i, j] = E[i][1] * E[j][1] * sum((T[a, b] * E[i][0][a] * E[j][0][b] for a in range(n) for b in range(n)))
    jj = [E[i][1] * sum((g[a, b] * J[a] * E[i][0][b] for a in range(n) for b in range(n))) for i in range(n)]
    N = t[0, 0] - sum((t[i, i] for i in range(1, n)))
    M = mp.matrix(n + 1, n + 1)
    A = mp.matrix(n, n)
    for i in range(n):
        M[i, n] = M[n, i] = jj[i]
        for j in range(n):
            M[i, j] = t[i, j]
            A[i, j] = t[i, j] - jj[i] * jj[j] / N
    M[n, n] = N
    assert jj[0] > 0, 'J not future'
    nj = mp.sqrt(jj[0] ** 2 - sum((x * x for x in jj[1:])))
    em = lambda M: min(mp.eigsy(M, eigvals_only=True))
    return (em(M) / t[0, 0], (nj - N) / t[0, 0], em(A) / t[0, 0], N / t[0, 0], t[0, 0])

def layer(s, side, t, th):
    """h and K on both sides; normal from the body into the vacuum"""
    sg = 1 if side == 'o' else -1
    ro = F(1) if side == 'o' else s.rb
    D = lambda f: [(p - q) / (2 * HH) for p, q in zip(f(HH), f(-HH))]

    def calc(gf, XF, out, kill):
        X = XF(t, th, F(0))
        e = lambda t, th: [D(lambda q: XF(t + q, th, F(0))), D(lambda q: XF(t, th + q, F(0))), D(lambda q: XF(t, th, q))]

        def nrm(t, th):
            V = e(t, th)
            N = []
            for k in range(4):
                A, B, C = [[V[i][j] for j in range(4) if j != k] for i in range(3)]
                N.append((-1) ** k * (A[0] * (B[1] * C[2] - B[2] * C[1]) - A[1] * (B[0] * C[2] - B[2] * C[0]) + A[2] * (B[0] * C[1] - B[1] * C[0])))
            Y = XF(t, th, F(0))
            gi = gf(Y) ** (-1)
            q = mp.sqrt(sum((gi[a, b] * N[a] * N[b] for a in range(4) for b in range(4))))
            o = sum((a * b for a, b in zip(N, out(Y))))
            q = q if o * sg > 0 else -q
            return [x / q for x in N]
        V = e(t, th)
        N = nrm(t, th)
        g, gi, G = christ(gf, X)
        h = mp.matrix(3, 3)
        K = mp.matrix(3, 3)
        dN = [D(lambda q: nrm(t + q, th)), D(lambda q: nrm(t, th + q))]
        for i in range(3):
            for j in range(3):
                h[i, j] = sum((g[a, b] * V[i][a] * V[j][b] for a in range(4) for b in range(4)))
        for i in range(2):
            for j in range(3):
                K[i, j] = sum((dN[i][b] * V[j][b] for b in range(4))) - sum((N[d] * G[d][a][b] * V[i][a] * V[j][b] for a in range(4) for b in range(4) for d in range(4)))
                K[j, i] = K[i, j]
        nu = [sum((gi[a, b] * N[b] for b in range(4))) for a in range(4)]

        def gpp(Y):
            g, k = (gf(Y), kill(Y))
            return sum((g[a, b] * k[a] * k[b] for a in range(4) for b in range(4)))
        K[2, 2] = (gpp([x + HH * n for x, n in zip(X, nu)]) - gpp([x - HH * n for x, n in zip(X, nu)])) / (4 * HH)
        return (h, K)
    hm, Km = calc(s.metric, lambda t, th, p: [t, ro * mp.sin(th) * mp.cos(p), ro * mp.sin(th) * mp.sin(p), ro * mp.cos(th)], lambda Y: [0, Y[1], Y[2], Y[3]], lambda Y: [0, -Y[2], Y[1], 0])
    hp, Kp = calc(lambda Y: s.ext(side, Y), lambda t, th, p: s.X4(side, t, th, p), lambda Y: [0, 1, 0, 0], lambda Y: [0, 0, 0, 1])
    return (hm, Km, hp, Kp)

def run(fn, N, seed=0, edges=False, quiet=False):
    d = read(fn)
    s = Sol(d)
    rnd = random.Random(seed)
    print(fn, 'a =', mp.nstr(s.a, 17), 'm =', mp.nstr(s.m, 17), 'outer', mp.nstr(s.R0, 6), mp.nstr(s.R1, 6), 'inner', mp.nstr(s.r0, 6), mp.nstr(s.r1, 6))
    lo = [F(9)] * 2
    ls = {'o': [F(9)] * 3, 'i': [F(9)] * 3}
    mm = F(0)
    f = lambda x: mp.nstr(x, 8)
    for i in range(N):
        w = rnd.random
        t, u, mu, ph = (F(w()), F(w()), F(w()) * F('0.998') + F('0.001'), F(w()) * 6)
        if edges:
            t = [F('1e-4'), 1 - F('1e-4'), t][i % 3]
            u = [F('1e-3'), 1 - F('1e-3'), u][i // 3 % 3]
            mu = [F('0.001'), F('0.9995'), mu][i // 9 % 3]
        r = s.rb + (1 - s.rb) * (F('1e-3') + u * F('0.998'))
        S = mp.sqrt(1 - mu * mu)
        X = [t, r * S * mp.cos(ph), r * S * mp.sin(ph), r * mu]
        g, gi, G = einstein(s.metric, X)
        m = test(G, s.J(X), g)
        lo = [min(lo[0], m[0]), min(lo[1], m[1])]
        ok = m[0] > 0 and m[1] > 0 and (m[2] > 0) and (m[3] > 0)
        if not quiet:
            print('T', [f(x) for x in X], 'margins', [f(x) for x in m], 'g^tautau', mp.nstr(gi[0, 0], 5), '' if ok else 'FAIL', flush=True)
        for side in 'oi':
            t = F(w())
            th = mp.acos(F(w()) * F('0.995') + F('0.002'))
            if edges:
                t = [F('1e-4'), 1 - F('1e-4'), t][i % 3]
                th = [F('0.02'), mp.pi / 2 - F('0.002'), th][i // 3 % 3]
            hm, Km, hp, Kp = layer(s, side, t, th)
            mm = max(mm, mp.norm(hm - hp))
            L = Kp - Km
            hi = hp ** (-1)
            tr = sum((hi[a, b] * L[a, b] for a in range(3) for b in range(3)))
            Sab = -(L - hp * tr)
            m = test(Sab, s.jS(side, t, th, hp), hp)
            up = hi * Sab * hi
            SK = -sum((up[a, b] * Kp[a, b] for a in range(3) for b in range(3)))
            rr = s.R0 + (s.R1 - s.R0) * t if side == 'o' else s.r0 + (s.r1 - s.r0) * t
            ls[side] = [min(p, q) for p, q in zip(ls[side], (m[0], m[1], SK * rr / m[4]))]
            ok = m[0] > 0 and m[1] > 0 and (m[2] > 0) and (m[3] > 0) and (SK > 0)
            if not quiet:
                print('S' + side, 'tau', f(t), 'th', f(th), 'margins', [f(x) for x in m], '-S.K+ r/S00', f(SK * rr / m[4]), '|h- - h+|', mp.nstr(mp.norm(hm - hp), 3), '-S.(K+ + K-)/2', f(-sum((up[a, b] * (Kp[a, b] + Km[a, b]) for a in range(3) for b in range(3))) / 2), '' if ok else 'FAIL', flush=True)
    print('min interior', [mp.nstr(x, 6) for x in lo], 'outer layer', [mp.nstr(x, 6) for x in ls['o']], 'inner layer', [mp.nstr(x, 6) for x in ls['i']], 'max metric mismatch', mp.nstr(mm, 3))
    return (s, lo, ls)
if __name__ == '__main__':
    run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 0, len(sys.argv) > 4)
