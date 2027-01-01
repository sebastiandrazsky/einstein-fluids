"""Evaluation of the data files in double precision, written from the text of CONDITIONS.md alone (nothing imported from the programs).
Truncated Taylor series (vectorised numpy) in (tau,c) for the surface data and in (tau,x,y,z) for the metric; Einstein tensor from the general formula with Christoffel symbols."""
import numpy as np, json, itertools, math
from numpy.polynomial import legendre as Le, chebyshev as Ch

class TS:
    """series with nv variables, order o: coefficients (not derivatives) c[monomial, ...points]"""
    cache = {}

    @classmethod
    def tab(cls, nv, o):
        if (nv, o) not in cls.cache:
            mon = [m for m in itertools.product(range(o + 1), repeat=nv) if sum(m) <= o]
            mon.sort(key=lambda m: (sum(m), tuple((-x for x in m))))
            ix = {m: i for i, m in enumerate(mon)}
            mul = [(i, j, ix[tuple((a + b for a, b in zip(p, q)))]) for i, p in enumerate(mon) for j, q in enumerate(mon) if sum(p) + sum(q) <= o]
            cls.cache[nv, o] = (mon, ix, mul)
        return cls.cache[nv, o]

    def __init__(s, nv, o, c):
        s.nv, s.o, s.c = (nv, o, c)

    @classmethod
    def const(cls, nv, o, v):
        v = np.asarray(v, float)
        mon, _, _ = cls.tab(nv, o)
        c = np.zeros((len(mon),) + v.shape)
        c[0] = v
        return cls(nv, o, c)

    @classmethod
    def var(cls, nv, o, k, v):
        r = cls.const(nv, o, v)
        if o:
            r.c[cls.tab(nv, o)[1][tuple((int(i == k) for i in range(nv)))]] = 1.0
        return r

    def _w(s, b):
        return b if isinstance(b, TS) else TS.const(s.nv, s.o, np.broadcast_to(np.asarray(b, float), s.c.shape[1:]))

    def __add__(s, b):
        return TS(s.nv, s.o, s.c + s._w(b).c)
    __radd__ = __add__

    def __neg__(s):
        return TS(s.nv, s.o, -s.c)

    def __sub__(s, b):
        return TS(s.nv, s.o, s.c - s._w(b).c)

    def __rsub__(s, b):
        return -s + b

    def __mul__(s, b):
        if not isinstance(b, TS):
            return TS(s.nv, s.o, s.c * np.asarray(b, float))
        r = np.zeros(np.broadcast_shapes(s.c.shape, b.c.shape))
        for i, j, k in TS.tab(s.nv, s.o)[2]:
            r[k] += s.c[i] * b.c[j]
        return TS(s.nv, s.o, r)
    __rmul__ = __mul__

    def comp(s, ders):
        """f(s) from the list of derivatives f,f',f'',... at s.c[0]"""
        d = TS(s.nv, s.o, s.c.copy())
        d.c[0] = 0
        r = TS.const(s.nv, s.o, ders[0])
        p = None
        for k in range(1, s.o + 1):
            p = d if p is None else p * d
            r = r + p * (ders[k] / math.factorial(k))
        return r

    def inv(s):
        x = s.c[0]
        return s.comp([(-1) ** k * math.factorial(k) / x ** (k + 1) for k in range(s.o + 1)])

    def sqrt(s):
        x = s.c[0]
        d = [np.sqrt(x)]
        e = 0.5
        for k in range(s.o):
            d.append(d[-1] * e / x)
            e -= 1
        return s.comp(d)

    def __truediv__(s, b):
        return s * b.inv() if isinstance(b, TS) else s * (1 / np.asarray(b, float))

    def __rtruediv__(s, b):
        return s.inv() * b

    def diff(s, k):
        mon, ix, _ = TS.tab(s.nv, s.o)
        m2, i2, _ = TS.tab(s.nv, s.o - 1)
        c = np.zeros((len(m2),) + s.c.shape[1:])
        for i, m in enumerate(mon):
            if m[k] > 0:
                q = list(m)
                q[k] -= 1
                c[i2[tuple(q)]] = m[k] * s.c[i]
        return TS(s.nv, s.o - 1, c)

    def low(s, o):
        return TS(s.nv, o, s.c[:len(TS.tab(s.nv, o)[0])])

    def d(s, *ks):
        m = [0] * s.nv
        [m.__setitem__(k, m[k] + 1) for k in ks]
        return s.c[TS.tab(s.nv, s.o)[1][tuple(m)]] * np.prod([math.factorial(x) for x in m])

def leg(n, x, o):
    return [[Le.legval(2 * x - 1, Le.legder(np.eye(n)[k], d) if d else np.eye(n)[k]) * 2.0 ** d if d <= k else 0 * x for d in range(o + 1)] for k in range(n)]

def cheb(n, t, o):
    return [[Ch.chebval(2 * t - 1, Ch.chebder(np.eye(n)[k], d) if d else np.eye(n)[k]) * 2.0 ** d if d <= k else 0 * t for d in range(o + 1)] for k in range(n)]

class Sol:

    def __init__(s, fn):
        z = json.load(open(fn))
        h = float.fromhex
        d = {**z['degrees'], **{k: h(x) for k, x in z['parameters'].items()}, 'X': [h(x) for x in z['X']]}
        s.fn = fn
        for k in ('nr', 'nc', 'nt', 'nqo', 'nqi', 'nte', 'ntw', 'nqs', 'tri'):
            setattr(s, k, int(d[k]))
        for k in ('a', 'm', 'R0', 'R1', 'r0', 'r1', 'b0', 'Ascale'):
            setattr(s, k, float(d[k]))
        s.rb = np.sqrt(s.b0)
        n = max(s.nr, 1)
        s.ij = [(i, j) for j in range(s.nc + 1) for i in range(s.nr + 1) if not s.tri or i * (s.nc + 1) + j * n <= n * (s.nc + 1)]
        nb = len(s.ij)
        X = np.asarray(d['X'], float)
        k = 0
        s.nX = len(X)

        def take(*sh):
            nonlocal k
            m = int(np.prod(sh))
            r = X[k:k + m].reshape(sh)
            k += m
            return r
        s.P = take(10, nb, s.nt)
        s.E = {'o': take(4, s.nqo, s.nte), 'i': take(4, s.nqi, s.nte)}
        s.nu = take(nb)
        s.om = take(nb, s.ntw)
        nSo = take(s.nqs)
        oSo = take(s.nqs, s.ntw)
        nSi = take(s.nqs)
        oSi = take(s.nqs, s.ntw)
        assert k == len(X)
        s.nS = {'o': nSo, 'i': nSi}
        s.oS = {'o': oSo, 'i': oSi}
        s.par = {'o': (s.a, 1.0, s.R0, s.R1), 'i': (0.0, s.m, s.r0, s.r1)}

    def emb(s, side, t, c, o):
        """R,V,m,Phi as series in (tau,c) of order o"""
        t, c = np.broadcast_arrays(np.asarray(t, float), np.asarray(c, float))
        T = TS.var(2, o, 0, t)
        C = TS.var(2, o, 1, c)
        E = s.E[side]
        np_, nb_ = E.shape[1:]
        L = [C.comp(q) for q in leg(np_, c, o)]
        H = [T.comp(q) for q in cheb(nb_, t, o)]
        r = []
        for k in range(4):
            f = TS.const(2, o, 0 * t)
            for p in range(np_):
                g = TS.const(2, o, 0 * t)
                for b in range(nb_):
                    g = g + H[b] * E[k][p, b]
                f = f + L[p] * g
            r.append(f)
        _, _, A, B = s.par[side]
        r[0] = A + (B - A) * T + 4 * (T * (1 - T)) * r[0]
        return r

    def base(s, side, t, c, o=2):
        """induced metric on the unit sphere, regular combinations h00,h0t/(sin cos),h0p/sin^2,hpp/sin^2,(htt-hpp cot^2)/sin^2... as series of order o"""
        a, M = s.par[side][:2]
        R, V, m, F = s.emb(side, t, c, o + 1)
        q = TS.var(2, o, 1, np.broadcast_to(np.asarray(c, float), np.broadcast_shapes(np.shape(t), np.shape(c))))
        S = 1 - q
        Rt, Rq, Vt, Vq, mt, mq, Ft, Fq = [f.diff(k) for f in (R, V, m, F) for k in (0, 1)]
        R, V, m, F = [f.low(o) for f in (R, V, m, F)]
        # cos thK=z U, sin^2 thK=S Y, d(cos thK)/dz=Z
        U = 1 + S * m
        Y = 1 - 2 * (q * m) - q * S * (m * m)
        Z = U - 2 * (q * m) + 2 * (q * S * mq)
        # g_phiphi=s2 B
        s2 = S * Y
        Sg = R * R + a * a * (q * U * U)
        w = 2 * M * R / Sg
        B = R * R + a * a + a * a * (w * s2)
        # vectors: d_tau -> (Vt,Rt,C_t=z S mt,Ft); d_z -> (2z Vq,2z Rq,Z,2z Fq); metric in (v,r,C=cos thK,phi): g_CC=Sg/s2
        h00 = (w - 1) * (Vt * Vt) + 2 * (Vt * Rt) - 2 * a * (s2 * Ft * (w * Vt + Rt)) + s2 * B * (Ft * Ft) + Sg * q * S * (mt * mt) / Y
        # divided by z
        h0z = 2 * ((w - 1) * (Vt * Vq) + Vt * Rq + Rt * Vq) - 2 * a * (s2 * (w * (Vt * Fq + Ft * Vq) + Rt * Fq + Ft * Rq)) + 2 * (s2 * B * (Ft * Fq)) + Sg * mt * Z / Y
        # /S ; /(z S)
        h0p = Y * (B * Ft - a * (w * Vt + Rt))
        hzp = 2 * (Y * (B * Fq - a * (w * Vq + Rq)))
        # /q : part without the pole
        hzz_r = 4 * ((w - 1) * (Vq * Vq) + 2 * (Vq * Rq) - 2 * a * (s2 * Fq * (w * Vq + Rq)) + s2 * B * (Fq * Fq))
        # h_thth=S*(q hzz_r+Sg Z^2/(S Y)); h_pp=S*Y*B ; E'=(h_thth-h_pp q/S)/S = q hzz_r+(Sg Z^2/Y-q Y B)/S ; Sg=B-(a^2+a^2 w)s2 -> regular form
        k = Z * Z / Y - Y
        X = s.divS(side, t, c, o)
        Ep = q * hzz_r + Y * B + B * X - (a * a + a * a * w) * (Z * Z)
        # h0th=-sin h0z: Bm=h0th/(sin cos)=-h0z ; Hm=h_thp/(sin^3 cos)=-hzp
        return [h00, -h0z, h0p, Y * B, Ep, -hzp]

    def divS(s, side, t, c, o):
        """(Z^2/Y-Y)/S as a series: Z^2-Y^2=(Z-Y)(Z+Y), Z-Y=S*(m+2 q mq+q m^2)"""
        m = s.emb(side, t, c, o + 1)[2]
        mq = m.diff(1)
        m = m.low(o)
        q = TS.var(2, o, 1, np.broadcast_to(np.asarray(c, float), m.c.shape[1:]))
        S = 1 - q
        U = 1 + S * m
        Y = 1 - 2 * (q * m) - q * S * (m * m)
        Z = U - 2 * (q * m) + 2 * (q * S * mq)
        return (m + 2 * (q * mq) + q * (m * m)) * (Z + Y) / Y

    def lift(s, f, T, C, nv, o):
        """compose a series f(tau,c) with series T,C"""
        dT = TS(nv, o, T.c.copy())
        dT.c[0] = 0
        dC = TS(nv, o, C.c.copy())
        dC.c[0] = 0
        r = TS.const(nv, o, f.c[0])
        pT = [None, dT]
        pC = [None, dC]
        for k in range(2, o + 1):
            pT.append(pT[-1] * dT)
            pC.append(pC[-1] * dC)
        for i, (a, b) in enumerate(TS.tab(2, f.o)[0]):
            if a + b == 0 or a + b > o:
                continue
            g = pT[a] if b == 0 else pC[b] if a == 0 else pT[a] * pC[b]
            r = r + g * f.c[i]
        return r

    def metric(s, t, x, y, z, o=2):
        """g_{mu nu} as series in (tau,x,y,z)"""
        t, x, y, z = [np.asarray(v, float) for v in np.broadcast_arrays(t, x, y, z)]
        v = lambda k, a: TS.var(4, o, k, a)
        T, Xx, Yy, Zz = (v(0, t), v(1, x), v(2, y), v(3, z))
        Q = Zz * Zz
        sg = Xx * Xx + Yy * Yy + Q
        i = sg.inv()
        c = Q * i
        u = (sg.sqrt() - s.rb) / (1 - s.rb)
        c0 = np.clip(c.c[0], 0, 1)
        Lu = [u.comp(p) for p in leg(s.nr + 1, u.c[0], o)]
        Lc = [c.comp(p) for p in leg(s.nc + 1, c.c[0], o)]
        H = [T.comp(p) for p in cheb(s.nt, t, o)]
        B = [Lu[i_] * Lc[j_] for i_, j_ in s.ij]
        r = s.R0 + (s.R1 - s.R0) * T
        wt = [r * s.Ascale, r, r, r] + [r * r] * 6
        P = []
        for k in range(10):
            f = 0 * r
            for n in range(s.nt):
                g = 0 * r
                for b in range(len(B)):
                    g = g + B[b] * s.P[k][b, n]
                f = f + g * H[n]
            P.append(f * wt[k])
        bo = [s.lift(f, T, c, 4, o) for f in s.base('o', t, c0)]
        bi = [s.lift(f, T, c, 4, o) for f in s.base('i', t, c0)]
        f = [u * p + (1 - u) * q for p, q in zip(bo, bi)]
        bu = 4 * (u * (1 - u))
        A = f[0] + bu * P[0]
        Bm = (f[1] + bu * P[1]) * i
        Bp = P[2] * i
        C = (f[2] + bu * P[3]) * i
        Dt = f[3] + bu * P[4]
        D = Dt * i
        Ep = (f[4] + bu * P[5]) * i
        Fc, G = ((P[6] - D) * i, (P[7] - D) * i)
        Hm = (f[5] + bu * P[8]) * i * i
        Hp = P[9] * i * i
        E = Ep - Q * (Fc - 2 * G)
        B1, B2, Hh, I = (0.5 * (Bm + Bp), 0.5 * (Bp - Bm), 0.5 * (Hm + Hp), 0.5 * (Hp - Hm))
        g = {(0, 0): A, (0, 1): Xx * B1 - Yy * C, (0, 2): Yy * B1 + Xx * C, (0, 3): Zz * B2, (1, 1): D + Xx * Xx * Fc - 2 * (Xx * Yy * Hh), (2, 2): D + Yy * Yy * Fc + 2 * (Xx * Yy * Hh), (1, 2): Xx * Yy * Fc + (Xx * Xx - Yy * Yy) * Hh, (3, 3): E, (1, 3): Zz * (Xx * G - Yy * I), (2, 3): Zz * (Yy * G + Xx * I)}
        return g

    def dens(s, t, x, y, z):
        """8 pi sqrt|g| J : nu, omega"""
        sg = x * x + y * y + z * z
        u = (np.sqrt(sg) - s.rb) / (1 - s.rb)
        c = z * z / sg
        Lu = leg(s.nr + 1, u, 0)
        Lc = leg(s.nc + 1, c, 0)
        H = cheb(s.ntw, t, 0)
        nu = 0
        om = 0
        for b, (i, j) in enumerate(s.ij):
            p = Lu[i][0] * Lc[j][0]
            nu = nu + s.nu[b] * p
            om = om + p * sum((s.om[b, n] * H[n][0] for n in range(s.ntw)))
        return (nu, om)

def arrays(g, N, second=True):
    G = np.zeros((N, 4, 4))
    dG = np.zeros((N, 4, 4, 4))
    d2 = np.zeros((N, 4, 4, 4, 4))
    for (i, j), f in g.items():
        G[:, i, j] = G[:, j, i] = f.c[0]
        for a in range(4):
            dG[:, a, i, j] = dG[:, a, j, i] = f.d(a)
            if second:
                for b in range(4):
                    d2[:, a, b, i, j] = d2[:, a, b, j, i] = f.d(a, b)
    return (G, dG, d2)

def einstein(G, dG, d2):
    gi = np.linalg.inv(G)
    Gl = 0.5 * (np.einsum('nbac->nabc', dG) + np.einsum('ncab->nabc', dG) - dG)
    Gu = np.einsum('nad,ndbc->nabc', gi, Gl)
    dgi = -np.einsum('nap,ncpq,nqb->ncab', gi, dG, gi)
    dGl = 0.5 * (np.einsum('nebac->neabc', d2) + np.einsum('necab->neabc', d2) - d2)
    dGu = np.einsum('nead,ndbc->neabc', dgi, Gl) + np.einsum('nad,nedbc->neabc', gi, dGl)
    R = np.einsum('naabc->nbc', dGu) - np.einsum('ncaba->nbc', dGu) + np.einsum('naad,ndbc->nbc', Gu, Gu) - np.einsum('nacd,ndba->nbc', Gu, Gu)
    R = 0.5 * (R + np.swapaxes(R, 1, 2))
    return (gi, Gu, R - 0.5 * G * np.einsum('nab,nab->n', gi, R)[:, None, None])

def frame(G):
    """orthonormal frame E[n,a,mu] by Gram-Schmidt starting with e_0=d_tau; None where the signature fails -> nan"""
    N, d, _ = G.shape
    E = np.zeros((N, d, d))
    eps = np.array([-1.0] + [1.0] * (d - 1))
    with np.errstate(invalid='ignore'):
        for i in range(d):
            v = np.zeros((N, d))
            v[:, i] = 1
            for k in range(i):
                v = v - eps[k] * np.einsum('nab,na,nb->n', G, v, E[:, k])[:, None] * E[:, k]
            q = np.einsum('nab,na,nb->n', G, v, v) * eps[i]
            E[:, i] = v / np.sqrt(q)[:, None]
    return (E, eps)

def margins(T, J, G):
    """T_ab lower, J^a upper. relative: min eig of [[T,J],[J,n]]/T00, (|J|-n)/T00, n/T00, min eig (T-JJ/n)/T00, J^0>0"""
    E, eps = frame(G)
    d = G.shape[1]
    t = np.einsum('nia,nab,njb->nij', E, T, E) * eps[None, :, None] * eps[None, None, :]
    j = np.einsum('nia,nab,nb->ni', E, G, J) * eps
    tr = t[:, 0, 0] - sum((t[:, i, i] for i in range(1, d)))
    M = np.zeros((len(G), d + 1, d + 1))
    M[:, :d, :d] = t
    M[:, :d, d] = M[:, d, :d] = j
    M[:, d, d] = tr
    T0 = t[:, 0, 0]
    bad = ~np.isfinite(M).all((1, 2))
    M[bad] = -np.eye(d + 1)
    A = t - j[:, :, None] * j[:, None, :] / tr[:, None, None]
    A[bad | ~np.isfinite(A).all((1, 2))] = -np.eye(d)
    with np.errstate(invalid='ignore'):
        nj = np.sqrt(j[:, 0] ** 2 - (j[:, 1:] ** 2).sum(1))
    nj = np.where(np.isfinite(nj), nj, -1)
    return dict(lmi=np.linalg.eigvalsh(M)[:, 0] / np.abs(T0), tr=(nj - tr) / np.abs(T0), n=tr / np.abs(T0), A=np.linalg.eigvalsh(A)[:, 0] / np.abs(T0), fut=j[:, 0] / np.abs(T0), T0=T0, bad=bad)

def interior(s, t, rho, th, ph=0.0):
    x, y, z = (rho * np.sin(th) * np.cos(ph), rho * np.sin(th) * np.sin(ph), rho * np.cos(th))
    t, x, y, z = [np.asarray(v, float).ravel() for v in np.broadcast_arrays(t, x, y, z)]
    g = s.metric(t, x, y, z)
    G, dG, d2 = arrays(g, len(t))
    gi, Gu, Ein = einstein(G, dG, d2)
    nu, om = s.dens(t, x, y, z)
    w = 1 / np.sqrt(-np.linalg.det(G))
    J = np.stack([nu * w, -y * om * w, x * om * w, 0 * w], 1)
    return (margins(Ein, J, G), G, gi, Gu, (x, y, z), nu)
# exterior metric in (v,r,th,phi) with first derivatives

def ext(a, M, r, th):
    N = len(r)
    s_, c_ = (np.sin(th), np.cos(th))
    r_ = TS.var(2, 1, 0, r)
    h = TS.var(2, 1, 1, th)
    cs = h.comp([c_, -s_])
    c2 = cs * cs
    s2 = 1 - c2
    Sg = r_ * r_ + a * a * c2
    w = 2 * M * r_ / Sg
    g = np.zeros((N, 4, 4))
    dg = np.zeros((N, 4, 4, 4))
    one = TS.const(2, 1, 0 * r + 1)
    for (i, j), f in {(0, 0): w - 1, (0, 1): one, (0, 3): -a * (w * s2), (1, 3): -a * s2, (2, 2): Sg, (3, 3): s2 * (r_ * r_ + a * a + a * a * (w * s2))}.items():
        g[:, i, j] = g[:, j, i] = f.c[0]
        dg[:, 1, i, j] = dg[:, 1, j, i] = f.d(0)
        dg[:, 2, i, j] = dg[:, 2, j, i] = f.d(1)
    return (g, dg)

def christ(G, dG):
    gi = np.linalg.inv(G)
    Gl = 0.5 * (np.einsum('nbac->nabc', dG) + np.einsum('ncab->nabc', dG) - dG)
    return (gi, np.einsum('nad,ndbc->nabc', gi, Gl))

def second_form(G, dG, X, XX, sgn):
    """K_ij=-N_a (X^a_ij+Gamma X X); N=sgn*det[X_0,.,X_1,X_2] normalised"""
    n = len(G)
    N = np.zeros((n, 4))
    for k in range(4):
        N[:, k] = (-1.0) ** (k + 1) * np.linalg.det(np.stack([np.delete(X[:, i], k, 1) for i in range(3)], 1))
    gi, Gu = christ(G, dG)
    q = np.einsum('nab,na,nb->n', gi, N, N)
    N = sgn * N / np.sqrt(q)[:, None]
    return (-(np.einsum('na,nija->nij', N, XX) + np.einsum('na,nabc,nib,njc->nij', N, Gu, X, X)), N, q)

def surface(s, side, t, th):
    """layer: relative margins, -S.K+ r/S00, mismatch of the induced metrics"""
    t, th = [np.asarray(v, float).ravel() for v in np.broadcast_arrays(t, th)]
    n = len(t)
    sg = 1.0 if side == 'o' else -1.0
    ro = 1.0 if side == 'o' else s.rb
    a, M = s.par[side][:2]
    S, c = (np.sin(th), np.cos(th))
    g = s.metric(t, ro * S, 0 * t, ro * c, 2)
    G, dG, _ = arrays(g, n, False)
    X = np.zeros((n, 3, 4))
    XX = np.zeros((n, 3, 3, 4))
    X[:, 0, 0] = 1
    X[:, 1, 1] = ro * c
    X[:, 1, 3] = -ro * S
    X[:, 2, 2] = ro * S
    XX[:, 1, 1, 1] = -ro * S
    XX[:, 1, 1, 3] = -ro * c
    XX[:, 1, 2, 2] = XX[:, 2, 1, 2] = ro * c
    XX[:, 2, 2, 1] = -ro * S
    hm = np.einsum('nia,nab,njb->nij', X, G, X)
    Km, Nb, _ = second_form(G, dG, X, XX, 1.0)
    o = np.sign(Nb[:, 1] * S + Nb[:, 3] * c) * sg
    Km *= o[:, None, None]
    e = s.emb(side, t, c * c, 2)
    T = TS.var(2, 2, 0, t)
    H = TS.var(2, 2, 1, th)
    cH = H.comp([c, -S, -c])
    q = cH * cH
    f = []
    R, V, m, F = [s.lift(k, T, q, 2, 2) for k in e]
    C = cH * (1 + (1 - q) * m)
    y = 1 - C.c[0] ** 2
    i = 1 / np.sqrt(y)
    TH = C.comp([np.arccos(C.c[0]), -i, -C.c[0] * i ** 3])
    XX = np.zeros((n, 3, 3, 4))
    X = np.zeros((n, 3, 4))
    for k, f in enumerate((V, R, TH, F)):
        X[:, 0, k] = f.d(0)
        X[:, 1, k] = f.d(1)
        XX[:, 0, 0, k] = f.d(0, 0)
        XX[:, 0, 1, k] = XX[:, 1, 0, k] = f.d(0, 1)
        XX[:, 1, 1, k] = f.d(1, 1)
    X[:, 2, 3] = 1
    G, dG = ext(a, M, R.c[0], TH.c[0])
    h = np.einsum('nia,nab,njb->nij', X, G, X)
    Kp, Nn, q = second_form(G, dG, X, XX, 1.0)
    o = np.sign(Nn[:, 1]) * sg
    Kp *= o[:, None, None]
    L = Kp - Km
    hi = np.linalg.inv(h)
    tr = np.einsum('nab,nab->n', hi, L)
    Sab = -(L - h * tr[:, None, None])
    d = np.sqrt(-np.linalg.det(h)) / S
    Ls = leg(s.nqs, c * c, 0)
    Hh = cheb(s.ntw, t, 0)
    nS = sum((s.nS[side][k] * Ls[k][0] for k in range(s.nqs)))
    oS = sum((s.oS[side][k, b] * Ls[k][0] * Hh[b][0] for k in range(s.nqs) for b in range(s.ntw)))
    j = np.stack([nS / d, 0 * d, oS / d], 1)
    r = margins(Sab, j, h)
    up = np.einsum('nab,nbc,ncd->nad', hi, Sab, hi)
    r['SK'] = -np.einsum('nab,nab->n', up, Kp) * R.c[0] / np.abs(r['T0'])
    r['mis'] = np.abs(hm - h).max((1, 2))
    r['nS'] = nS
    r['K+'] = Kp
    r['K-'] = Km
    r['S'] = Sab
    r['h'] = h
    r['r'] = R.c[0]
    r['v'] = V.c[0]
    r['thK'] = TH.c[0]
    r['q'] = q
    return r
