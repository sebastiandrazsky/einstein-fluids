"""text_numbers.py: the numbers of the paper that are marked as computed (ordinary floating point or 50 digits without error bounds; no proof uses them).
For every data file: rest mass of the shell with its two surface layers, speed dr/d(v-r) of the outer boundary at the equator at tau=0 and tau=1 (fixed Kerr angles),
the first time at which the sphere rho=r_b of the slice tau=const, seen from the shell, is outer trapped at all angles, and the time at which the inner boundary passes r=2m."""
import os, sys, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'reference'))
import numpy as np, mpmath as mp, verify_mp as vm
mp.mp.dps = 30
H = mp.mpf(10) ** -10

def rest_mass(S):
    x, w = np.polynomial.legendre.leggauss(24); u, w = (x + 1) / 2, w / 2
    rb = float(S.rb); nu = [float(z) for z in S.nu]; s = 0
    Lg = [[float(z) for z in S.leg(max(S.nr, S.nc, S.nqs) + 2, mp.mpf(y))] for y in u]
    for a in range(24):
        for b in range(24):                                     # cos(theta)=u[b], c=cos^2
            Lc = [float(z) for z in S.leg(S.nc + 2, mp.mpf(u[b] ** 2))]
            s += w[a] * w[b] * (rb + (1 - rb) * u[a]) ** 2 * (1 - rb) * sum(n * Lg[a][i] * Lc[j] for n, (i, j) in zip(nu, S.ij))
    l = sum(w[b] * sum(float(p + q) * float(z) for p, q, z in zip(S.nSo, S.nSi, S.leg(max(S.nqs, 2), mp.mpf(u[b] ** 2)))) for b in range(24))
    return (4 * np.pi * (s + l)) / (8 * np.pi)

def speed(S, t):
    f = lambda e: S.emb('o', mp.mpf(t) + e, mp.mpf(0))          # at the equator theta_K is constant
    p, q = f(H), f(-H); dr, dv = p[0] - q[0], p[1] - q[1]
    return float(dr / (dv - dr))

def theta_plus(S, t, rho, th):
    """outgoing null expansion of the sphere rho=const in tau=const for the metric of the shell, up to a positive factor"""
    X = lambda a, b: [t, rho * mp.sin(a) * mp.cos(b), rho * mp.sin(a) * mp.sin(b), rho * mp.cos(a)]
    x0 = X(th, 0); g = S.metric(x0); gi = g ** -1
    dg = []
    for k in range(4):
        y, z = list(x0), list(x0); y[k] += H; z[k] -= H; dg.append((S.metric(y) - S.metric(z)) / (2 * H))
    Gam = lambda l, a, b: sum(gi[l, k] * (dg[a][k, b] + dg[b][k, a] - dg[k][a, b]) for k in range(4)) / 2
    s, c = mp.sin(th), mp.cos(th)
    E = [[0, rho * c, 0, -rho * s], [0, 0, rho * s, 0]]
    EE = {(0, 0): [0, -rho * s, 0, -rho * c], (0, 1): [0, 0, rho * c, 0], (1, 1): [0, -rho * s, 0, 0]}
    n1, n2 = [-1, 0, 0, 0], [0, s, 0, c]                        # covectors -dtau and drho
    ip = lambda a, b: sum(gi[i, j] * a[i] * b[j] for i in range(4) for j in range(4))
    a, b, d = ip(n1, n1), ip(n1, n2), ip(n2, n2)
    lam = (-b - mp.sqrt(b * b - a * d)) / a                     # l = drho - lam dtau... with l(d/dtau)<0 and l(d/drho)>0
    lam2 = (-b + mp.sqrt(b * b - a * d)) / a; lam = lam if lam > 0 else lam2
    l = [lam * n1[i] + n2[i] for i in range(4)]
    sg = mp.matrix(2, 2)
    K = mp.matrix(2, 2)
    for A in range(2):
        for B in range(2):
            sg[A, B] = sum(g[i, j] * E[A][i] * E[B][j] for i in range(4) for j in range(4))
            v = EE[(min(A, B), max(A, B))]
            K[A, B] = -sum(l[k] * (v[k] + sum(Gam(k, i, j) * E[A][i] * E[B][j] for i in range(1, 4) for j in range(1, 4))) for k in range(4))
    si = sg ** -1
    return float(sum(si[A, B] * K[A, B] for A in range(2) for B in range(2)))

if __name__ == '__main__':
    for n in sys.argv[1:] or ('m030a', 'm030b', 'm010', 'm490', 'm501', 'm547', 'm583'):
        d = vm.read(os.path.join(HERE, '..', 'data', n + '.json')); S = vm.Sol(d)
        ang = [mp.mpf(x) for x in (.02, .3, .6, .9, 1.2, 1.5)]
        bad = lambda t: max(theta_plus(S, mp.mpf(t), S.rb * (1 + mp.mpf(10) ** -8), a) for a in ang) < 0
        lo, hi = 0., 1.
        if not bad(1.): lo = None
        else:
            while hi - lo > 2e-3:
                mid = (lo + hi) / 2
                lo, hi = (lo, mid) if bad(mid) else (mid, hi)
        f = lambda t: max(S.emb('i', mp.mpf(t), mp.mpf(c))[0] for c in (0, .25, .5, .75, 1)) - 2 * S.m
        g = lambda t: min(S.emb('i', mp.mpf(t), mp.mpf(c))[0] for c in (0, .25, .5, .75, 1)) - 2 * S.m
        t1, t2 = mp.findroot(g, (.001, .999), solver='anderson'), mp.findroot(f, (.001, .999), solver='anderson')
        print(f'{n}: rest mass of the shell {rest_mass(S):.4f}; speed of the outer boundary {speed(S, 0):.3f} (tau=0), {speed(S, 1):.4f} (tau=1); '
              f'spheres next to the inner boundary outer trapped from tau={hi if lo is not None else float("nan"):.3f}; inner boundary passes r=2m for tau in [{float(t1):.3f},{float(t2):.3f}]', flush=True)
