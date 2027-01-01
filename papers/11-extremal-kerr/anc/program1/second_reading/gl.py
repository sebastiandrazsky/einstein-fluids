import sys
from geo import *

def bfun(s, side, t, c):
    """scalar conditions on a boundary; t,c arrays"""
    R, V, m, F = s.emb(side, t, c, 1)
    a, M = s.par[side][:2]
    q = c
    S = 1 - q
    m0, mt, mq = (m.c[0], m.d(0), m.d(1))
    U = 1 + S * m0
    Z = U - 2 * q * m0 + 2 * q * S * mq
    Y = 1 - 2 * q * m0 - q * S * m0 ** 2
    w = V - R
    # Z * d/dtau at fixed Kerr angle
    D = lambda f: Z * f.d(0) - 2 * q * S * mt * f.d(1)
    r = R.c[0]
    return dict(Z=Z, Y=Y, JT=D(w), JV=D(V), JR=D(R), slope=(Z ** 2 * (r * r + a * a * q * U * U + 2 * M * r) - 4 * q * S * Y * w.d(1) ** 2) / (Z ** 2 * (r * r + a * a * q * U * U + 2 * M * r)), r=r, v=V.c[0], w=w.c[0], C=np.sqrt(q) * U)
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        s = Sol(fn)
        t, c = [v.ravel() for v in np.meshgrid(np.linspace(0, 1, 201), np.linspace(0, 1, 41), indexing='ij')]
        print(fn)
        for sd in 'oi':
            b = bfun(s, sd, t, c)
            print(sd, {k: (round(float(v.min()), 4), round(float(v.max()), 4)) for k, v in b.items()})
            rh = 1.0 if sd == 'o' else 2 * s.m
            k = b['r'] >= rh
            print('   JR where r>=horizon max', b['JR'][k].max(), ' last tau with r>=rh', t[k].max(), 'first tau with r<rh', t[~k].min(), 'T range there', b['w'][~k].min(), b['w'][k].max(), 'v first below', b['v'][~k].min(), 'v last above', b['v'][k].max())
            print('   last tau JR<0 everywhere', t[b['JR'] >= 0].min() if (b['JR'] >= 0).any() else None)
