"""margins.py: how far the conditions M1, M2 and M3 are from being violated.  Ordinary floating point without error bounds, so these numbers are computed and not proved;
no proof uses them.  With n = -tr T and A = T - JJ/n, and for the two layers the same with S, j and the metric h of the boundary, it prints for every data file
  (a) the smallest value of |J|/n - 1,
  (b) the smallest eigenvalue of A divided by n, in an orthonormal frame whose first vector is J/|J|,
  (c) for the layers also the smallest value of -S^{ab}K^+_{ab}/(n|K^+|), with the Euclidean norm of K^+ in such a frame.
M1 to M3 say that these numbers are positive.  They are searched for at N random points of the closed shell and of each boundary, a part of them on the edges, and then
improved by a random search near the 50 smallest values.  So the true minima can be a little smaller.  On the two boundaries only cos(theta) <= 0.9995 is searched, because
the formulas there divide by sin(theta).  Nearer to the pole (a) is a little smaller for two layers: 0.2033 instead of 0.2061 for the outer layer of m030b and 0.2278
instead of 0.2309 for the inner layer of m583.  The numbers in the paper, which are rounded downwards, stay the same.  The Einstein tensor is computed from exact first and second
derivatives of the polynomials.   usage: margins.py [N] [NAME ...]     margins.py test [NAME ...] compares with the 50 digits of verify_mp.py at random points"""
import os, sys
import numpy as np
from numpy.polynomial import legendre as Le, chebyshev as Ch
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'reference'))
import verify_mp as vm

class Jet:
    """value, gradient and second derivatives in the four coordinates, for many points at once"""
    def __init__(s, v, g, h): s.v, s.g, s.h = v, g, h
    def __add__(s, o): return Jet(s.v + o.v, s.g + o.g, s.h + o.h) if isinstance(o, Jet) else Jet(s.v + o, s.g, s.h)
    __radd__ = __add__
    def __neg__(s): return Jet(-s.v, -s.g, -s.h)
    def __sub__(s, o): return s + (-o)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if not isinstance(o, Jet): return Jet(s.v * o, s.g * o, s.h * o)
        x = s.g[:, :, None] * o.g[:, None, :]
        return Jet(s.v * o.v, s.v[:, None] * o.g + o.v[:, None] * s.g, s.v[:, None, None] * o.h + o.v[:, None, None] * s.h + x + x.transpose(0, 2, 1))
    __rmul__ = __mul__
    def fun(s, f, f1, f2): return Jet(f, f1[:, None] * s.g, f1[:, None, None] * s.h + f2[:, None, None] * s.g[:, :, None] * s.g[:, None, :])
    def inv(s): return s.fun(1 / s.v, -1 / s.v ** 2, 2 / s.v ** 3)
    def sqrt(s): r = np.sqrt(s.v); return s.fun(r, .5 / r, -.25 / r ** 3)
    def __truediv__(s, o): return s * o.inv() if isinstance(o, Jet) else s * (1 / o)

def coordinate(x, i):
    g = np.zeros((len(x), 4)); g[:, i] = 1
    return Jet(x[:, i].copy(), g, np.zeros((len(x), 4, 4)))

def table(mod, n, x, d):
    """derivatives 0..d (times 2^k for the map of [0,1] to [-1,1]) of the first n basis polynomials at x: [k][j, point]"""
    der, val = (Le.legder, Le.legval) if mod == 'L' else (Ch.chebder, Ch.chebval)
    I = np.eye(n)
    return [np.array([val(2 * x - 1, der(I[j], k) if k else I[j]) * 2. ** k for j in range(n)]) for k in range(d + 1)]

class Data:
    def __init__(s, name):
        fn = name if name.endswith('.json') else os.path.join(HERE, '..', 'data', name + '.json')
        d = vm.read(fn); s.raw = d; S = vm.Sol(d); f = lambda z: np.array(z, dtype=float)
        for k in ('nr', 'nc', 'nt', 'nqo', 'nqi', 'nte', 'ntw', 'nqs', 'ij'): setattr(s, k, getattr(S, k))
        for k in ('a', 'm', 'R0', 'R1', 'r0', 'r1', 'Ascale', 'rb'): setattr(s, k, float(getattr(S, k)))
        s.P, s.E = f(S.P), {'o': f(S.Eo), 'i': f(S.Ei)}
        s.nu, s.om = f(S.nu), f(S.om).reshape(len(S.ij), S.ntw)
        s.nS, s.oS = {'o': f(S.nSo), 'i': f(S.nSi)}, {'o': f(S.oSo).reshape(S.nqs, S.ntw), 'i': f(S.oSi).reshape(S.nqs, S.ntw)}

    def embedding(s, side, t, c, d=3):
        """partial derivatives [i][j] = d_tau^i d_c^j, i+j<=d, of r, v, mu, phi"""
        E = s.E[side]; L, T = table('L', E.shape[1], c, d), table('C', E.shape[2], t, d)
        A, B = (s.R0, s.R1) if side == 'o' else (s.r0, s.r1)
        e = [[[np.einsum('pn,pq,nq->q', E[k], L[j], T[i], optimize=True) if i + j <= d else None for j in range(d + 1)] for i in range(d + 1)] for k in range(4)]
        w = [4 * t * (1 - t), 4 - 8 * t, -8 + 0 * t]; C = [1, 1, 1]; R = [[None] * (d + 1) for _ in range(d + 1)]
        for i in range(d + 1):
            for j in range(d + 1 - i):
                x = w[0] * e[0][i][j] + (i * w[1] * e[0][i - 1][j] if i else 0) + (i * (i - 1) / 2 * w[2] * e[0][i - 2][j] if i > 1 else 0)
                if j == 0: x = x + (A + (B - A) * t if i == 0 else B - A if i == 1 else 0)
                R[i][j] = x
        return [R] + e[1:]

    def boundary(s, side, jt, jc):
        """the six smooth components b of the induced metric as jets"""
        D = s.embedding(side, jt.v, jc.v)
        def J(f, i=0, j=0):
            o = lambda a, b: f[i + a][j + b]
            g = o(1, 0)[:, None] * jt.g + o(0, 1)[:, None] * jc.g
            x = jt.g[:, :, None] * jc.g[:, None, :]
            h = o(0, 1)[:, None, None] * jc.h + o(2, 0)[:, None, None] * jt.g[:, :, None] * jt.g[:, None, :] + o(0, 2)[:, None, None] * jc.g[:, :, None] * jc.g[:, None, :] + o(1, 1)[:, None, None] * (x + x.transpose(0, 2, 1))
            return Jet(o(0, 0), g, h)
        (r, rt, rc), (v, vt, vc), (mu, mt, mc), (p, pt, pc) = [(J(f), J(f, 1, 0), J(f, 0, 1)) for f in D]
        a, M = (s.a, 1.) if side == 'o' else (0., s.m)
        c, e = jc, 1 - jc
        k = 1 - 2 * c * mu; al = mu + 2 * c * mc; be = c * mu * mu; Z = k + e * al; Y = k - e * be; ga = al + mu * k + e * mu * al; C1 = 1 + e * mu
        Sg = r * r + a * a * c * C1 * C1; w = 2 * M * r / Sg; G = r * r + a * a + a * a * w * e * Y; s2 = e * Y
        gvv, gvp, grp, gpp = w - 1, -a * (w * s2), -a * s2, s2 * G
        q = lambda A, B: gvv * A[0] * B[0] + A[0] * B[1] + A[1] * B[0] + gvp * (A[0] * B[2] + A[2] * B[0]) + grp * (A[1] * B[2] + A[2] * B[1]) + gpp * A[2] * B[2]
        t_, c_ = (vt, rt, pt), (vc, rc, pc)
        return [q(t_, t_) + c * e * mt * mt * Sg / Y, -(2 * q(t_, c_) + Sg / Y * mt * Z), Y * (-a * (w * vt) - a * rt + G * pt), Y * G,
                4 * c * q(c_, c_) + r * r * (k * k + 2 * k * al + e * al * al + 2 * c * k * be - c * e * be * be) / Y + a * a * c * ((ga + be) * (2 * k + e * (ga - be)) / Y - w * Y * Y),
                -2 * Y * (-a * (w * vc) - a * rc + G * pc)]

    def polynomial(s, co, T, ju, jc, jt):
        """sum co[b][n] L_i(u) L_j(c) T_n(tau) as a jet; T: tables"""
        Lu, Lc, Tt = T; I, Jx = np.array(s.ij).T
        def d(i, j, k): return np.einsum('bq,bq,bq->q', Lu[i][I], Lc[j][Jx], co @ Tt[k][:co.shape[1]])
        js = (ju, jc, jt); one = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        g = sum(d(*one[p])[:, None] * js[p].g for p in range(3)); h = sum(d(*one[p])[:, None, None] * js[p].h for p in range(3))
        for p in range(3):
            for q in range(3): h = h + d(*np.add(one[p], one[q]))[:, None, None] * js[p].g[:, :, None] * js[q].g[:, None, :]
        return Jet(d(0, 0, 0), g, h)

    def metric(s, X):
        """g, dg[k,a,b], ddg[k,l,a,b] of the metric in the shell, and the density 8 pi sqrt|g| J"""
        t, x, y, z = [coordinate(X, i) for i in range(4)]
        W, Q = x * x + y * y, z * z; v = (W + Q).inv(); c = Q * v; u = ((W + Q).sqrt() - s.rb) / (1 - s.rb)
        T = (table('L', s.nr + 1, u.v, 2), table('L', s.nc + 1, c.v, 2), table('C', max(s.nt, s.ntw, 1), t.v, 2))
        r = s.R0 + (s.R1 - s.R0) * t; rr = r * r; P = [s.polynomial(s.P[k], T, u, c, t) * (s.Ascale * r if k == 0 else r if k < 4 else rr) for k in range(10)]
        o, i = s.boundary('o', t, c), s.boundary('i', t, c); f = [u * p + (1 - u) * q for p, q in zip(o, i)]; bu = 4 * u * (1 - u)
        A, Bm, Bp, C, Dt = f[0] + bu * P[0], (f[1] + bu * P[1]) * v, P[2] * v, (f[2] + bu * P[3]) * v, f[3] + bu * P[4]
        D = Dt * v; F, G = (P[6] - D) * v, (P[7] - D) * v; Hm, Hp = (f[5] + bu * P[8]) * v * v, P[9] * v * v
        E = (f[4] + bu * P[5]) * v - Q * (F - 2 * G); B1, B2, H, I = (Bm + Bp) * .5, (Bp - Bm) * .5, (Hm + Hp) * .5, (Hp - Hm) * .5
        m = {(0, 0): A, (0, 1): B1 * x - C * y, (0, 2): B1 * y + C * x, (0, 3): B2 * z,
             (1, 1): D + F * x * x - 2 * (H * x * y), (2, 2): D + F * y * y + 2 * (H * x * y), (3, 3): E,
             (1, 2): F * x * y + H * (x * x - y * y), (1, 3): (G * x - I * y) * z, (2, 3): (G * y + I * x) * z}
        N = len(X); g, dg, dd = np.zeros((N, 4, 4)), np.zeros((N, 4, 4, 4)), np.zeros((N, 4, 4, 4, 4))
        for (a, b), q in m.items():
            for a, b in {(a, b), (b, a)}: g[:, a, b], dg[:, :, a, b], dd[:, :, :, a, b] = q.v, q.g, q.h
        nu = np.einsum('b,bq,bq->q', s.nu, T[0][0][np.array(s.ij)[:, 0]], T[1][0][np.array(s.ij)[:, 1]])
        om = np.einsum('bq,bq,bq->q', T[0][0][np.array(s.ij)[:, 0]], T[1][0][np.array(s.ij)[:, 1]], s.om @ T[2][0][:s.ntw]) if s.ntw else 0 * nu
        return g, dg, dd, np.stack([nu, -om * X[:, 2], om * X[:, 1], 0 * nu], 1)

def gamma(gi, dg):
    low = .5 * (np.einsum('qbdc->qdbc', dg) + np.einsum('qcdb->qdbc', dg) - np.einsum('qdbc->qdbc', dg))   # first index lowered
    return low, np.einsum('qad,qdbc->qabc', gi, low)

def einstein(g, dg, dd):
    """G^{ab}"""
    gi = np.linalg.inv(g); low, Ga = gamma(gi, dg)
    R = .5 * (np.einsum('qbcad->qabcd', dd) + np.einsum('qadbc->qabcd', dd) - np.einsum('qacbd->qabcd', dd) - np.einsum('qbdac->qabcd', dd))
    R = R + np.einsum('qebc,qead->qabcd', low, Ga) - np.einsum('qebd,qeac->qabcd', low, Ga)
    Ric = np.einsum('qac,qabcd->qbd', gi, R); sc = np.einsum('qab,qab->q', gi, Ric)
    return np.einsum('qac,qbd,qcd->qab', gi, gi, Ric, optimize=True) - .5 * sc[:, None, None] * gi

def margins(T, J, g):
    """(|J|/n-1, smallest eigenvalue of A / n, Cholesky factor of the Euclidean metric that belongs to J, n)"""
    n = -np.einsum('qab,qab->q', g, T); Jl = np.einsum('qab,qb->qa', g, J); nj = np.sqrt(np.maximum(-np.einsum('qa,qa->q', J, Jl), 0))
    q = g + 2 * Jl[:, :, None] * Jl[:, None, :] / np.maximum(nj, 1e-300)[:, None, None] ** 2
    L = np.linalg.cholesky(.5 * (q + q.transpose(0, 2, 1))); A = T - J[:, :, None] * J[:, None, :] / n[:, None, None]
    return nj / n - 1, np.linalg.eigvalsh(L.transpose(0, 2, 1) @ A @ L)[:, 0] / n, L, n

def points(s, p):
    """(tau, u, cos theta) in [0,1]^3 to (tau,x,y,z)"""
    r = s.rb + (1 - s.rb) * p[:, 1]; S = np.sqrt(1 - p[:, 2] ** 2); ph = .7
    return np.stack([p[:, 0], r * S * np.cos(ph), r * S * np.sin(ph), r * p[:, 2]], 1)

def shell(s, p):
    g, dg, dd, dJ = s.metric(points(s, p)); J = dJ / np.sqrt(-np.linalg.det(g))[:, None]
    return margins(einstein(g, dg, dd), J, g)[:2]

def form(g, dg, V, VV, N, out):
    """h and K = -n_a (d_i d_j X^a + Gamma^a_bc d_i X^b d_j X^c); N conormal, turned such that it is positive on out"""
    gi = np.linalg.inv(g); Ga = gamma(gi, dg)[1]; N = N / np.sqrt(np.einsum('qab,qa,qb->q', gi, N, N))[:, None]
    N = N * np.sign(np.einsum('qa,qa->q', N, out))[:, None]
    return np.einsum('qia,qjb,qab->qij', V, V, g), -np.einsum('qa,qija->qij', N, VV + np.einsum('qabc,qib,qjc->qija', Ga, V, V))

def layer(s, side, p):
    """values of (|J|/n-1, eigenvalue/n, -S.K^+/(n|K^+|)) on a boundary; p = (tau, cos theta)"""
    N = len(p); t, q = p[:, 0], p[:, 1]; S = np.sqrt(1 - q * q); ro = 1. if side == 'o' else s.rb; sg = 1. if side == 'o' else -1.; c = q * q; z = 0 * t; o = z + 1
    X = np.stack([t, ro * S, z, ro * q], 1); g, dg, _, _ = s.metric(X)
    V = np.zeros((N, 3, 4)); V[:, 0, 0] = 1; V[:, 1, 1], V[:, 1, 3], V[:, 2, 2] = ro * q, -ro * S, ro * S
    VV = np.zeros((N, 3, 3, 4)); VV[:, 1, 1, 1], VV[:, 1, 1, 3] = -ro * S, -ro * q; VV[:, 1, 2, 2] = VV[:, 2, 1, 2] = ro * q; VV[:, 2, 2, 1] = -ro * S
    h, Km = form(g, dg, V, VV, np.stack([z, S, z, q], 1), sg * np.stack([z, S, z, q], 1))
    # vacuum side, coordinates (v, r, theta_K, phi)
    D = s.embedding(side, t, c, 2); R, v, mu, ph = D; a, M = (s.a, 1.) if side == 'o' else (0., s.m)
    U = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3 - i): U[i][j] = (1 if i == j == 0 else 0) + (1 - c) * mu[i][j] - (j * mu[i][j - 1] if j else 0)
    c1, c2 = -2 * q * S, 2 * (S * S - q * q)                                          # derivatives of c by theta
    def th(f): return f[0][0], f[1][0], f[0][1] * c1, f[2][0], f[1][1] * c1, f[0][2] * c1 ** 2 + f[0][1] * c2
    f = [th(v), th(R), None, th(ph)]; u0, ut, uh, utt, uth, uhh = th(U)
    C = [q * u0, q * ut, -S * u0 + q * uh, q * utt, -S * ut + q * uth, -q * u0 - 2 * S * uh + q * uhh]; sk = np.sqrt(1 - C[0] ** 2)
    d1, d2 = -1 / sk, -C[0] / sk ** 3
    f[2] = [np.arccos(C[0]), d1 * C[1], d1 * C[2], d1 * C[3] + d2 * C[1] ** 2, d1 * C[4] + d2 * C[1] * C[2], d1 * C[5] + d2 * C[2] ** 2]
    V = np.zeros((N, 3, 4)); VV = np.zeros((N, 3, 3, 4)); V[:, 2, 3] = 1
    for k in range(4): V[:, 0, k], V[:, 1, k], VV[:, 0, 0, k], VV[:, 1, 1, k] = f[k][1], f[k][2], f[k][3], f[k][5]; VV[:, 0, 1, k] = VV[:, 1, 0, k] = f[k][4]
    K0 = lambda: np.zeros((N, 4, 4)); r, cs = f[1][0], C[0]; s2 = sk ** 2; Sg = r * r + a * a * cs ** 2; w = 2 * M * r / Sg
    def km(w, Sg, s2, r2, d=0):
        g = K0(); g[:, 0, 0] = w - 1; g[:, 0, 1] = g[:, 1, 0] = 1; g[:, 0, 3] = g[:, 3, 0] = -a * w * s2; g[:, 1, 3] = g[:, 3, 1] = -a * s2; g[:, 2, 2] = Sg; g[:, 3, 3] = s2 * (r2 + a * a + a * a * w * s2); return g
    gp = km(w, Sg, s2, r * r); dp = np.zeros((N, 4, 4, 4))
    for k, (wd, Sd, sd, rd) in {1: (2 * M / Sg - w * 2 * r / Sg, 2 * r, z, 2 * r), 2: (w * 2 * a * a * cs * sk / Sg, -2 * a * a * cs * sk, 2 * sk * cs, z)}.items():
        e = K0(); e[:, 0, 0] = wd; e[:, 0, 3] = e[:, 3, 0] = -a * (wd * s2 + w * sd); e[:, 1, 3] = e[:, 3, 1] = -a * sd; e[:, 2, 2] = Sd
        e[:, 3, 3] = sd * (r * r + a * a + a * a * w * s2) + s2 * (rd + a * a * (wd * s2 + w * sd)); dp[:, k] = e
    M4 = np.stack([np.linalg.det(np.delete(V, k, 2)) * (-1) ** k for k in range(4)], 1); hp, Kp = form(gp, dp, V, VV, M4, sg * np.stack([z, o, z, z], 1))
    L = Kp - Km; hi = np.linalg.inv(hp); Sl = -(L - hp * np.einsum('qij,qij->q', hi, L)[:, None, None]); Su = hi @ Sl @ hi
    Lc, Tt = table('L', s.nqs, c, 0)[0], table('C', max(s.ntw, 1), t, 0)[0]; d = np.sqrt(-np.linalg.det(hp)) / S
    om = np.einsum('pq,pq->q', Lc, s.oS[side] @ Tt[:s.ntw]) if s.ntw else z
    a1, a2, Lq, n = margins(Su, np.stack([s.nS[side] @ Lc / d, z, om / d], 1), hp)
    Li = np.linalg.inv(Lq); Kn = np.linalg.norm(Li @ Kp @ Li.transpose(0, 2, 1), axis=(1, 2))
    s.mismatch = np.abs(h - hp).max()
    return a1, a2, -np.einsum('qij,qij->q', Su, Kp) / (n * Kn)

def smallest(f, dim, N, rng, top=1., rounds=40):
    """smallest value of f on [0,1]^dim (last coordinate at most top): random points, a part of them on the faces, and a shrinking random search from the best 50"""
    best, at = np.inf, None; L = []
    for k in range(0, N, 5000):
        p = rng.random((min(5000, N - k), dim)); m = rng.random(p.shape) < .1; p = np.where(m, np.round(p), p); p[:, -1] = np.minimum(p[:, -1], top)
        v = f(p); i = np.argsort(v)[:50]; L.append((v[i], p[i]))
    v, p = np.concatenate([x[0] for x in L]), np.concatenate([x[1] for x in L]); i = np.argsort(v)[:50]; v, p = v[i], p[i]
    w = .05
    for _ in range(rounds):
        q = np.clip(p[:, None, :] + w * rng.normal(size=(len(p), 40, dim)) * (rng.random((len(p), 40, dim)) < .7), 0, 1).reshape(-1, dim); q[:, -1] = np.minimum(q[:, -1], top)
        x = f(q).reshape(len(p), 40); j = x.argmin(1); y = x[np.arange(len(p)), j]; q = q.reshape(len(p), 40, dim)[np.arange(len(p)), j]; m = y < v
        v, p = np.where(m, y, v), np.where(m[:, None], q, p); w *= .8
    i = v.argmin(); return v[i], p[i]

def test(name):
    import mpmath as mp, random
    s = Data(name); S = vm.Sol(s.raw); rnd = random.Random(1); bad = 0.
    for k in range(6):
        p = [rnd.random(), rnd.random(), .02 + .96 * rnd.random()]; X = points(s, np.array([p]))
        g, gi, G = vm.einstein(S.metric, [mp.mpf(float(x)) for x in X[0]]); up = gi * G * gi; a = np.array([[float(up[i, j]) for j in range(4)] for i in range(4)])
        q = s.metric(X); b = einstein(*q[:3])[0]; J = S.J([mp.mpf(float(x)) for x in X[0]]); Jb = q[3][0] / np.sqrt(-np.linalg.det(q[0][0]))
        e = max(np.abs(a - b).max() / np.abs(a).max(), np.abs(np.array([float(x) for x in J]) - Jb).max() / np.abs(Jb).max()); bad = max(bad, e); print('shell ', p, 'relative difference', e)
    for side in 'oi':
        for k in range(4):
            t, th = rnd.random(), .05 + 1.5 * rnd.random(); hm, Km, hp, Kp = vm.layer(S, side, mp.mpf(t), mp.mpf(th)); L = Kp - Km; hi = hp ** -1
            Sl = -(L - hp * sum(hi[i, j] * L[i, j] for i in range(3) for j in range(3))); Su = hi * Sl * hi; f = lambda M: np.array([[[float(M[i, j]) for j in range(3)] for i in range(3)]])
            a = margins(f(Su), np.array([[float(x) for x in S.jS(side, mp.mpf(t), mp.mpf(th), hp)]]), f(hp)); b = layer(s, side, np.array([[t, np.cos(th)]]))
            e = max(abs(a[0][0] - b[0][0]), abs(a[1][0] - b[1][0])); bad = max(bad, e); print('layer', side, (t, th), 'difference', e)
    print('largest difference', bad); return bad < 1e-6

if __name__ == '__main__':
    if sys.argv[1:2] == ['test']: sys.exit(0 if all([test(n) for n in sys.argv[2:] or ['m030a']]) else 1)
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    for n in sys.argv[2:] or ('m030a', 'm030b', 'm010', 'm490', 'm501', 'm547', 'm583'):
        s = Data(n); rng = np.random.default_rng(1); r = []
        for k in (0, 1): r.append(smallest(lambda p: shell(s, p)[k], 3, N, rng)[0])
        for sd in 'oi':
            for k in (0, 1, 2): r.append(smallest(lambda p: layer(s, sd, p)[k], 2, N, rng, .9995)[0])
        f = lambda *x: ' '.join(f'{y:.4f}' for y in x)
        print(f'{n}: shell (a) (b) {f(*r[:2])}   outer layer (a) (b) (c) {f(*r[2:5])}   inner layer (a) (b) (c) {f(*r[5:])}   smallest of (a) and (b) {f(min(r[0], r[1], r[2], r[3], r[5], r[6]))}', flush=True)
