"""check.py file [n]: all conditions M1 to M16 of CONDITIONS.md on grids (floating point); the constants are given as tb=.. vst=.. ra=.. rc=.. vc=.. v1=.. (numbers)"""
import sys, time
from exp import *
from star import F, vs
from sig import speed

def sphere(a, M, V, R, T, both=False):
    """expansion of the sphere v=V, r=R, theta_K=T given as series (order 2) in one parameter; Kerr(M,a), M and a arrays. l=n1+y n2 raised, normalised l^v-component free; returns r*theta/|scale|, det h, disc"""
    dV, dR, dT = [f.diff(0) for f in (V, R, T)]
    V1, R1, T1 = [f.low(1) for f in (V, R, T)]
    one = TS.const(1, 1, 1 + 0 * V.c[0])
    gp, rp = (dV / dT, dR / dT)
    cs = T1.comp([np.cos(T.c[0]), -np.sin(T.c[0])])
    c2 = cs * cs
    s2 = 1 - c2
    A = TS.const(1, 1, a + 0 * V.c[0])
    Mm = TS.const(1, 1, M + 0 * V.c[0])
    r = R1
    Sg = r * r + A * A * c2
    iS = Sg.inv()
    De = r * r - 2 * (Mm * r) + A * A
    gi = {(0, 0): A * A * s2 * iS, (0, 1): (r * r + A * A) * iS, (1, 1): De * iS, (2, 2): iS, (0, 3): A * iS, (1, 3): A * iS, (3, 3): s2.inv() * iS}

    def up(l):
        o = []
        for m in range(4):
            z = 0 * one
            for n in range(4):
                g = gi.get((min(m, n), max(m, n)))
                if g is not None and l[n] is not None:
                    z = z + g * l[n]
            o.append(z)
        return o
    dot = lambda p, q: sum((p[k] * q[k] for k in range(4) if q[k] is not None), 0 * one)
    n1 = [None, one, -rp, None]
    n2 = [one, None, -gp, None]
    u1, u2 = (up(n1), up(n2))
    S, Q, P = (dot(u1, n1), dot(u2, n1), dot(u2, n2))
    D = Q * Q - P * S
    d0 = D.c[0]
    sD = D.sqrt()
    y = -1 * S * (Q + sD).inv()
    l = [u1[k] + y * u2[k] for k in range(4)]
    # metric and derivatives at the points
    G, dG = ext_arr(a, M, R.c[0], T.c[0])
    L = np.stack([k.c[0] for k in l], 1)
    dL = np.stack([k.d(0) for k in l], 1)
    e = np.stack([dV.c[0], dR.c[0], dT.c[0], 0 * T.c[0]], 1)
    f = np.zeros_like(e)
    f[:, 3] = 1
    br = lambda A_, B_, g: np.einsum('na,nab,nb->n', A_, g, B_)
    dg = np.einsum('ncab,nc->nab', dG, L)
    htt, htp, hpp = (br(e, e, G), br(e, f, G), br(f, f, G))
    dtt, dtp, dpp = (2 * br(dL, e, G) + br(e, e, dg), br(dL, f, G) + br(e, f, dg), br(f, f, dg))
    det = htt * hpp - htp ** 2
    return (R.c[0] * 0.5 * (hpp * dtt - 2 * htp * dtp + htt * dpp) / det / np.abs(L[:, 0]), det / np.sin(T.c[0]) ** 2, d0)

def ext_arr(a, M, r, th):
    a, M = (np.broadcast_to(a, r.shape), np.broadcast_to(M, r.shape))
    N = len(r)
    g = np.zeros((N, 4, 4))
    dg = np.zeros((N, 4, 4, 4))
    r_ = TS.var(2, 1, 0, r)
    h = TS.var(2, 1, 1, th)
    cs = h.comp([np.cos(th), -np.sin(th)])
    c2 = cs * cs
    s2 = 1 - c2
    Sg = r_ * r_ + c2 * (a * a)
    w = r_ * (2 * M) / Sg
    for (i, j), f in {(0, 0): w - 1, (0, 1): TS.const(2, 1, 0 * r + 1), (0, 3): w * s2 * -a, (1, 3): s2 * -a, (2, 2): Sg, (3, 3): s2 * (r_ * r_ + a * a + w * s2 * (a * a))}.items():
        g[:, i, j] = g[:, j, i] = f.c[0]
        dg[:, 1, i, j] = dg[:, 1, j, i] = f.d(0)
        dg[:, 2, i, j] = dg[:, 2, j, i] = f.d(1)
    return (g, dg)

def bser(s, side, t, th):
    """R,V,theta_K as series in the shell angle at fixed tau"""
    e = s.emb(side, t + 0 * th, np.cos(th) ** 2, 2)
    h = TS.var(1, 2, 0, th)
    cH = h.comp([np.cos(th), -np.sin(th), -np.cos(th)])
    q = cH * cH
    d = TS(1, 2, q.c.copy())
    d.c[0] = 0
    one = lambda f: TS.const(1, 2, f.c[0]) + d * f.d(1) + d * d * (f.d(1, 1) / 2)
    R, V, m = [one(f) for f in e[:3]]
    C = cH * (1 + (1 - q) * m)
    i = 1 / np.sqrt(1 - C.c[0] ** 2)
    return (R, V, C.comp([np.arccos(C.c[0]), -i, -C.c[0] * i ** 3]))

def rank(name, val, extra=''):
    print(f"{name:58s} {val:10.4f}  {('ok' if val > 0 else 'FAIL')} {extra}", flush=True)

def main(fn, n=24, tb=0.125, vst=None, ra=None, rc=None, vc=None, v1=0.0):
    s = Sol(fn)
    m = s.m
    T0 = time.time()
    vst = -m / 3 if vst is None else vst
    ra = 3.4 * m if ra is None else ra
    rc = 2.5 * m if rc is None else rc
    vc = m / 6 if vc is None else vc
    print(fn, 'a', s.a.hex(), 'm', m, 'R0,R1,r0,r1', s.R0, s.R1, s.r0, s.r1, 'rb', s.rb)
    ch = lambda k: 0.5 * (1 - np.cos(np.pi * np.arange(k) / (k - 1)))
    lo = {}

    def upd(k, v, where):
        i = np.nanargmin(v)
        if k not in lo or v[i] < lo[k][0]:
            lo[k] = (v[i], [round(float(w[i]), 4) for w in where])
    for t in ch(3 * n + 1):
        U, Th = [x.ravel() for x in np.meshgrid(ch(2 * n), np.linspace(0, np.pi / 2, n + 7), indexing='ij')]
        r, G, gi, Gu, X, nu = interior(s, t, s.rb + (1 - s.rb) * U, Th)
        w = (t + 0 * U, U, Th)
        for k in ('lmi', 'tr', 'n', 'A'):
            upd('M1 ' + k, r[k], w)
        upd('M4 nu', nu, w)
        upd('M5 -g_tautau', -G[:, 0, 0], w)
        upd('M5 g^tautau g_tautau', gi[:, 0, 0] * G[:, 0, 0], w)
        upd('M5 -det g', -np.linalg.det(G), w)
        th = np.linspace(0.002, np.pi / 2 - 0.0001, 2 * n + 13)
        for sd in 'oi':
            r = surface(s, sd, t, th)
            w = (t + 0 * th, th)
            for k in ('lmi', 'tr', 'n', 'A', 'SK'):
                upd(('M2 ' if sd == 'o' else 'M3 ') + k, r[k], w)
            upd('M4 nu^' + sd, r['nS'], w)
    for k in sorted(lo):
        rank(k, lo[k][0], str(lo[k][1]))
    t, c = (np.linspace(0, 1, 801)[:, None], np.linspace(0, 1, 101)[None])
    for sd in 'oi':
        e = s.emb(sd, t, c, 1)
        R, V, mu = [f.c[0] for f in e[:3]]
        q = c
        S = 1 - q
        mq, mt = (e[2].d(1), e[2].d(0))
        Z = 1 + S * mu - 2 * q * mu + 2 * q * S * mq
        Y = 1 - 2 * q * mu - q * S * mu ** 2
        D = lambda ft, fc: Z * ft - 2 * q * S * mt * fc
        Rt, Rc, Vt, Vc = (e[0].d(0), e[0].d(1), e[1].d(0), e[1].d(1))
        rank('M6 Z_' + sd, Z.min())
        if sd == 'o':
            rank('M6 R_o-3/4', R.min() - 0.75)
            rank('M6 1-R1', 1 - s.R1)
            rank('M7 D V_o', D(Vt, Vc).min())
            rank('M7 D w_o', D(Vt - Rt, Vc - Rc).min())
            p = 1 + 1 / R ** 2
            rank('M7 D w^_o', D(Vt - p * Rt, Vc - p * Rc).min())
            x = 1 - 4 * q * S * Y * (Vc - p * Rc) ** 2 / ((8 - S * Y) * Z ** 2)
            rank('M8 1-ratio', x.min(), f'tau {t[x.min(1).argmin(), 0]:.3f}')
            k = R >= 1
            rank('M10 -D R_o where R>=1', -D(Rt, Rc)[k].max(), f'R_o>=1 until tau in [{t[(~k).any(1)].min():.4f},{t[k.any(1)].max():.4f}]')
            rank('    -D R_o everywhere', -D(Rt, Rc).max())
        else:
            rank('M6 R_i/m-1', R.min() / m - 1)
            p = 1 + m * m / 2 / (R - m) ** 2
            rank('M7 D V_i', D(Vt, Vc).min())
            rank('M7 D w^_i', D(Vt - p * Rt, Vc - p * Rc).min())
            W = V - R + m * m / 2 / (R - m)
            x = 1 - 4 * q * S * Y * (Vc - p * Rc) ** 2 / (m * Z) ** 2
            rank('M9 1-slope^2/m^2', x.min())
            rank('M9 1-osc/m', 1 - (W.max(1) - W.min(1)).max() / m)
            rank('M11 (V_i-v_star(R_i))/m', (V - vs(R, m, vst)).min() / m)
            k = R <= 2 * m
            ti = t[k.any(1)].min()
            rank('M16 tau_i-tau_b', ti - tb, f'tau_i {ti:.4f}, v there {V[k].min():.4f}, last point with r>=2m: tau {t[(~k).any(1)].max():.4f} v {V[~k].max():.4f}')
            Us = lambda v, r: v - 2 * r - 4 * m * np.log(r / 2 / m - 1)
            ib = int(round(tb * 800))
            va = vs(ra, m, vst)
            V0, Vb, Rb = (V[0], V[ib], R[ib])
            rank('M14 r_a>2m, <r0', min(ra / 2 / m - 1, 1 - ra / s.r0))
            rank('M14 (V_i(0)-v_a)/m', (V0 - va).min() / m, f'v_a {va:.4f}')
            rank('M14 (U_a-U_i(0))/m', (Us(va, ra) - Us(V0, s.r0)).min() / m)
            rank('M14 (U_i(tau_b)-U_a)/m', (Us(Vb, Rb) - Us(va, ra)).min() / m, f'U_a {Us(va, ra):.4f} U_i(tau_b) {Us(Vb, Rb).min():.4f}')
            rank('M14 R_i(tau_b)/2m-1', Rb.min() / 2 / m - 1)
            rank('M15 min of all', min(v1 - vst, vc - v1, rc - 2 * m, (Vb - vc).min(), (Rb - rc).min(), (Us(vc, rc) - Us(Vb, Rb)).min(), 2 * rc - (vc - v1)) / m, f'R_i(tau_b) {Rb.min():.4f}..{Rb.max():.4f}, V_i(tau_b) {Vb.min():.4f}..{Vb.max():.4f}')
    # M12
    U, Th = [x.ravel() for x in np.meshgrid(np.linspace(0, 1, 81), np.linspace(0.001, np.pi / 2 - 0.001, 61), indexing='ij')]
    th = np.linspace(0.004, np.pi / 2 - 0.001, 101)
    E, ThE = [x.ravel() for x in np.meshgrid(np.linspace(0, 1, 101), th, indexing='ij')]
    for tt, (rb_, vb_) in ((0.0, (ra, vs(ra, m, vst))), (tb, (rc, vc))):
        (tp, tm), D = shell_exp(s, tt + 0 * U, s.rb + (1 - s.rb) * U, Th)
        rho = s.rb + (1 - s.rb) * U
        i = (rho * tp).argmin()
        rank(f'M12s tau={tt} rho theta_+ (l^tau=1)', (rho * tp).min(), f'u {U[i]:.2f} th {Th[i]:.2f}; discriminant {D.min():.4f}')
        R, V, T = bser(s, 'o', tt, ThE)
        x, det, d0 = sphere(E * s.a, E, (V - R) * E + R, R, T)
        i = x.argmin()
        rank(f'M12o tau={tt} r theta_+', x.min(), f'e {E[i]:.2f} th {ThE[i]:.2f}; det h {det.min():.3f} disc {d0.min():.3f}')
        q = np.cos(th) ** 2
        b = bfun(s, 'o', tt + 0 * q, q)
        rank(f'M12o tau={tt} slice v-r=w spacelike', b['slope'].min())
        R, V, T = bser(s, 'i', tt, ThE)
        R2 = R * (1 - E) + E * rb_
        V2 = V * (1 - E) + E * vb_
        x, det, d0 = sphere(0 * E, m + 0 * E, V2, R2, T)
        i = x.argmin()
        rank(f'M12i tau={tt} r theta_+', x.min(), f'e {E[i]:.2f} th {ThE[i]:.2f}; det h {det.min():.3f} disc {d0.min():.3f}; r/2m>= {R2.c[0].min() / 2 / m:.3f}')
        # spacelike hypersurface: tangents d_e=(dv,dr) (at fixed th, T fixed) and d_theta ; induced 2-metric in (e,theta) positive
        dv, dr = (vb_ - V.c[0], rb_ - R.c[0])
        r = R2.c[0]
        f = 1 - 2 * m / r
        a1, a2, a3 = (V2.d(0), R2.d(0), T.d(0))
        gee = -f * dv * dv + 2 * dv * dr
        get = -f * dv * a1 + dv * a2 + dr * a1
        gtt = -f * a1 * a1 + 2 * a1 * a2 + r * r * a3 * a3
        rank(f'M12i tau={tt} slice spacelike', min((gee / dr ** 2).min(), ((gee * gtt - get ** 2) / dr ** 2).min()))
    # M13
    th = np.linspace(0.001, np.pi / 2, 41)
    rho = s.rb + 0 * th
    t = tb + 0 * th
    h = 1 / 200.0
    te = np.full(41, np.nan)
    while t[0] < 1 - h / 2 and np.isnan(te).any():
        z = lambda r: np.minimum(r, 1.0)
        k1 = speed(s, t, rho, th)[0]
        k2 = speed(s, t + h / 2, z(rho + h / 2 * k1), th)[0]
        k3 = speed(s, t + h / 2, z(rho + h / 2 * k2), th)[0]
        k4 = speed(s, t + h, z(rho + h * k3), th)[0]
        rn = rho + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        f = (rn >= 1) & np.isnan(te)
        te[f] = (t + h * (1 - rho) / (rn - rho))[f]
        rho = z(rn)
        t = t + h
    R = s.emb('o', np.nan_to_num(te, nan=1.0), np.cos(th) ** 2, 0)[0].c[0]
    rank('M13 r at arrival - 1', R.min() - 1, f'arrival tau {np.nanmin(te):.4f}..{np.nanmax(te):.4f} for the start at tau_b={tb}')
    print(f'{time.time() - T0:.0f} s')
if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 24, **{k: float(v) for k, v in (z.split('=') for z in sys.argv[3:])})
