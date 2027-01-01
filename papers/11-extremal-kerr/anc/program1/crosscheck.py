"""crosscheck.py FILE [N=400] [seed=1]: the values that cert.cpp uses, at N random points, against the separate program in the folder second_reading/.
That program was written from the text of the conditions alone, so this test sees a misreading of the definition, which certtest.py (reference verify_mp.py) would not see.
Floating point on both sides; exit code 1 if a relative difference is above 1e-5."""
import sys, os
from certlib import *
sys.path.insert(0, os.path.join(HERE, 'second_reading'))
import geo, exp, sig, star, check

def main(fn, N=400, seed=1):
    L = Lib()
    o = load(fn)
    L.set(o)
    ch = choices(o)
    L.setchoice(ch)
    s = geo.Sol(fn)
    m = s.m
    rng = np.random.default_rng(seed)
    t, u, X = [rng.random(N) * 0.96 + 0.02 for _ in range(3)]
    th = 2 * np.arctan(X)
    rho = s.rb + (1 - s.rb) * u
    res = {}

    def cmp(name, a, b, scale=None):
        a, b = (np.asarray(a, float), np.asarray(b, float))
        sc = np.maximum(np.abs(a), np.abs(b)) if scale is None else scale
        d = np.abs(a - b) / np.maximum(sc, 1e-12)
        res[name] = float(d.max())
        print(f'{name:58s} largest relative difference {d.max():.1e}  points {len(np.atleast_1d(a))}  values {np.min(a):.3g} .. {np.max(a):.3g}', flush=True)
    # M1, M4, M5
    g = s.metric(t, rho * np.sin(th), 0 * t, rho * np.cos(th))
    G, dG, d2 = geo.arrays(g, N)
    gi, Gu, E = geo.einstein(G, dG, d2)
    nu, om = s.dens(t, rho * np.sin(th), 0 * t, rho * np.cos(th))
    sq = np.sqrt(-np.linalg.det(G))
    J = np.stack([nu, 0 * nu, rho * np.sin(th) * om, 0 * nu], 1) / sq[:, None]
    low = np.einsum('nab,nb->na', G, J)
    tr = -np.einsum('nab,nab->n', gi, E)
    A = [L.interior(*p) for p in zip(t, u, X)]
    Fr = np.array([a[1] for a in A])
    v = np.array([a[0][:, 0] for a in A])
    dF = np.abs(np.linalg.det(Fr))
    T = np.einsum('nia,nab,njb->nij', Fr, E, Fr)
    jl = np.einsum('nia,na->ni', Fr, low) * (sq * dF)[:, None]
    mg = (sq * dF) ** 2
    ix = [(a, b) for a in range(4) for b in range(a, 4)]
    k = 0
    sc = np.abs(T[:, 0, 0])
    for a in range(4):
        for b in range(a, 4):
            cmp(f'M1 T_{a}{b} in the frame', v[:, k], T[:, a, b], sc)
            k += 1
        cmp(f'M1 J_{a}', v[:, k], jl[:, a], np.abs(jl[:, 0]))
        k += 1
    cmp('M1 trace n', v[:, 14], tr * mg)
    jj = -np.einsum('na,na->n', low, J) * mg
    cmp('M1 |J|^2-n^2', v[:, 15], jj - mg * tr ** 2, jj)
    cmp('M5 -g_tautau', v[:, 17], -G[:, 0, 0])
    cmp('M5 -det g', v[:, 16], mg)
    # M2, M3 in the chart (tau,X,Y): d theta=w dX, d phi=dY/X
    w = 2 / (1 + X * X)
    cc = np.stack([1 + 0 * X, w, 1 / X], 1)
    for sd in (0, 1):
        side = 'oi'[sd]
        z = geo.surface(s, side, t, th)
        v = np.array([L.surface(sd, a, b)[:, 0] for a, b in zip(t, X)])
        Ls = geo.leg(s.nqs, np.cos(th) ** 2, 0)
        H = geo.cheb(s.ntw, t, 0)
        oS = sum((s.oS[side][p, b] * Ls[p][0] * H[b][0] for p in range(s.nqs) for b in range(s.ntw)))
        h = z['h']
        nn = w / X
        low = h[:, :, 0] * z['nS'][:, None] + h[:, :, 2] * oS[:, None]
        low = low * (np.sin(th) * nn)[:, None] * cc
        k = 0
        q = 'M2' if sd == 0 else 'M3'
        hh = -np.linalg.det(h) * nn ** 2
        Sc = z['S'] * cc[:, :, None] * cc[:, None, :]
        hc = h * cc[:, :, None] * cc[:, None, :]
        hi = np.linalg.inv(hc)
        nS = -np.einsum('nab,nab->n', hi, Sc)
        jd = np.stack([z['nS'], 0 * nn, X * oS], 1) * (np.sin(th) * nn)[:, None]
        for a in range(3):
            for b in range(a, 3):
                cmp(f'{q} S_{a}{b} in the chart', v[:, k], Sc[:, a, b], np.sqrt(np.abs(Sc[:, a, a] * Sc[:, b, b])) + np.abs(Sc[:, 0, 0]) * np.sqrt(np.abs(hc[:, a, a] * hc[:, b, b])) / np.abs(hc[:, 0, 0]))
                k += 1
            cmp(f'{q} j_{a}', v[:, k], low[:, a], np.sqrt(np.abs(hc[:, a, a])) * np.abs(low[:, 0]) / np.sqrt(np.abs(hc[:, 0, 0])))
            k += 1
        cmp(f'{q} trace', v[:, 11], nS)
        jj = -(low[:, 0] * jd[:, 0] + low[:, 2] * jd[:, 2])
        cmp(f'{q} |j|^2-n^2', v[:, 10], jj - hh * nS ** 2, jj)
        cmp(f'{q} -S.K+', v[:, 12], z['SK'] * np.abs(z['T0']) / z['r'])
    # M6 to M11
    for sd in (0, 1):
        side = 'oi'[sd]
        c = np.cos(th) ** 2
        e = s.emb(side, t, c, 1)
        R, V, mu = [f.c[0] for f in e[:3]]
        mq, mt = (e[2].d(1), e[2].d(0))
        S = 1 - c
        Z = 1 + S * mu - 2 * c * mu + 2 * c * S * mq
        Y = 1 - 2 * c * mu - c * S * mu ** 2
        D = lambda ft, fc: Z * ft - 2 * c * S * mt * fc
        Rt, Rc, Vt, Vc = (e[0].d(0), e[0].d(1), e[1].d(0), e[1].d(1))
        p = 1 + 1 / R ** 2 if sd == 0 else 1 + m * m / 2 / (R - m) ** 2
        sl = 4 * c * S * Y * (Vc - p * Rc) ** 2
        ref = [Z, Y, R, V, D(Vt, Vc), D(Vt - Rt, Vc - Rc), D(Vt - p * Rt, Vc - p * Rc), (8 - S * Y if sd == 0 else m * m) * Z ** 2 - sl, -D(Rt, Rc), V - R + (1 / R if sd == 0 else m * m / 2 / (R - m))]
        v = np.array([L.boundary(0, sd, a, b)[:, 0] for a, b in zip(t, X)])
        for k, (n, r) in enumerate(zip(('Z', 'Y', 'R', 'V', 'D V', 'D w', 'D w^', ('M8', 'M9')[sd] + ' right minus left', '-D R', 'w^'), ref)):
            cmp(f'M6-M10 {side} {n}', v[:, k], r, np.maximum(np.abs(r), 0.1 * np.abs(r).max()))
        if sd:
            cmp('M11 V_i-v_star(R_i)', v[:, 10], V - star.vs(R, m, float(ch['vstar']) * m))
    # M12(s), M13
    (tp, tm), _ = exp.shell_exp(s, t, rho, th)
    n = np.stack([0 * t, np.sin(th), 0 * t, np.cos(th)], 1)
    a, b, c = (gi[:, 0, 0], np.einsum('na,na->n', gi[:, 0], n), np.einsum('nab,na,nb->n', gi, n, n))
    al = (np.sqrt(b * b - a * c) - b) / -a
    lt = b - al * a
    v = np.array([L.extra(1, *q)[:, 0] for q in zip(t, u, X)])
    cmp('M12(s) rho theta_+', v[:, 0], rho * tp * lt)
    cmp('M5 -g^tautau', v[:, 2], -a)
    cmp('M13 signal speed', v[:, 1], sig.speed(s, t, rho, th)[0])
    # M12(o), M12(i)
    # the conditions are asked at tau=0 and tau_b; at other times the slice need not be spacelike, and then both programs must say so
    for kind, at in ((2, 'all times'), (2, 'tau=0'), (2, 'tau_b'), (3, 'tau=0'), (4, 'tau_b')):
        side = 'o' if kind == 2 else 'i'
        e = u
        t2 = {'all times': t, 'tau=0': 0 * t, 'tau_b': 0 * t + float(ch['taub'])}[at]
        z = [check.bser(s, side, x, np.array([y])) for x, y in zip(t2, th)]
        f = lambda k: geo.TS(1, 2, np.concatenate([q[k].c for q in z], 1))
        R, V, Tk = (f(0), f(1), f(2))
        if kind == 2:
            a_, M_ = (e * s.a, e)
            V = (V - R) * e + R
        else:
            rb = float(ch['ra' if kind == 3 else 'rc']) * m
            vb = star.vs(rb, m, float(ch['vstar']) * m) if kind == 3 else float(ch['vc']) * m
            a_, M_ = (0 * e, 0 * e + m)
            R = R * (1 - e) + rb * e
            V = V * (1 - e) + vb * e
        rt, _, _ = check.sphere(a_, M_, V, R, Tk)
        gK = np.linalg.inv(check.ext_arr(a_, M_, R.c[0], Tk.c[0])[0])
        gp, rp = (V.d(0) / Tk.d(0), R.d(0) / Tk.d(0))
        n1 = np.stack([0 * gp, 1 + 0 * gp, -rp, 0 * gp], 1)
        n2 = np.stack([1 + 0 * gp, 0 * gp, -gp, 0 * gp], 1)
        ip = lambda x, y: np.einsum('nab,na,nb->n', gK, x, y)
        S_, Q_, P_ = (ip(n1, n1), ip(n1, n2), ip(n2, n2))
        y = -S_ / (Q_ + np.sqrt(Q_ * Q_ - P_ * S_))
        lv = np.einsum('na,na->n', gK[:, 0], n1 + y[:, None] * n2)
        thl = rt * np.abs(lv) / R.c[0]
        # normalisation of cert.cpp: l(d/de of the sphere)=det ; the sphere moves by (1,1) in (v,r) for kind 2 and by (V_i-vb,R_i-rb) for kinds 3, 4 (weight 1-e of the boundary)
        dv, dr = (1.0, 1.0) if kind == 2 else ((V.c[0] - vb) / (1 - e), (R.c[0] - rb) / (1 - e))
        v = np.array([L.extra(kind, *q)[:, 0] for q in zip(t2, e, X)])
        w = v[:, 2] * thl / (y * dv + dr)
        ua = ~np.isfinite(v[:, 0])
        ub = ~np.isfinite(w) | ~(S_ > 0)
        nm = f"M12({('o' if kind == 2 else 'i')}) expansion, kind {kind}, {at}"
        k = ~ua & ~ub
        cmp(nm, v[k, 0], w[k])
        dif = int((ua != ub).sum())
        print(f'   undefined (slice not spacelike): this program {ua.sum()}, the other {ub.sum()}, different {dif}', flush=True)
        if dif or (at != 'all times' and ua.any()):
            res[nm + ' undefined'] = float('inf')
    bad = [k for k, x in res.items() if not x < 1e-05]
    print(fn, 'quantities', len(res), 'largest relative difference %.1e' % max(res.values()), 'above 1e-5:', bad)
    return len(bad)
if __name__ == '__main__':
    sys.exit(1 if main(sys.argv[1], *[int(x) for x in sys.argv[2:]]) else 0)
