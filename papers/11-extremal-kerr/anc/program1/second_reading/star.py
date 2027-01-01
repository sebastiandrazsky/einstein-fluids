import sys
from gl import *
F = lambda s: s ** 3 / 3 - s * s / 2 + s - np.log1p(s)

def vs(r, m, vst):
    return vst - 4 * m * (F(np.sqrt(r / 2 / m)) - F(1.0))
if __name__ == '__main__':
    s = Sol(sys.argv[1])
    m = s.m
    t, c = (np.linspace(0, 1, 401)[:, None], np.linspace(0, 1, 41)[None])
    e = s.emb('i', t, c, 1)
    R, V = (e[0].c[0], e[1].c[0])
    rst = lambda r: r + 2 * m * np.log(r / 2 / m - 1)
    T = t[:, 0]
    b = bfun(s, 'i', *[x.ravel() for x in np.broadcast_arrays(t, c)])
    for vst in [float(x) for x in sys.argv[2].split(',')]:
        d = V - vs(R, m, vst)
        print('v*=%.3f min V_i-v_s(R_i) %.4f at tau %.3f' % (vst, d.min(), T[d.min(1).argmin()]), '; at tau=0:', d[0].min(), '; star r at end slice')
        for r0 in np.arange(2.2, 3.99, 0.15) * m:
            v0 = vs(r0, m, vst)
            u0 = v0 - 2 * rst(r0)
            print('   r0 %.3f=%.2fm v0 %.3f u0 %.3f  V_i(0)-v0 %.3f  u0-U_i(0) %.3f' % (r0, r0 / m, v0, u0, (V[0] - v0).min(), (u0 - (V[0] - 2 * rst(R[0]))).min()))
    U = V - 2 * rst(np.maximum(R, 2 * m * (1 + 1e-09)))
    for tb in (0.1, 0.125, 0.15, 0.1875, 0.2):
        i = np.argmin(abs(T - tb))
        print('tau_b', tb, 'R_i', R[i].min(), R[i].max(), 'V_i', V[i].min(), V[i].max(), 'U_i', U[i].min(), U[i].max())
    h = lambda r: r - m * m / 2 / (r - m)
    hp = lambda r: 1 + m * m / 2 / (r - m) ** 2
    W = V - h(R)
    Wc = e[1].d(1) - hp(R) * e[0].d(1)
    mm = e[2]
    q = c
    S = 1 - q
    mc, mq = (mm.c[0], mm.d(1))
    Z = 1 + S * mc - 2 * q * mc + 2 * q * S * mq
    Y = 1 - 2 * q * mc - q * S * mc ** 2
    Wth = np.sqrt(4 * q * S * Y) * np.abs(Wc) / Z
    Wt = Z * (e[1].d(0) - hp(R) * e[0].d(0)) - 2 * q * S * mm.d(0) * Wc
    print('inner: w^ range', W.min(), W.max(), 'osc/m', ((W.max(1) - W.min(1)) / m).max(), '|w_th|/m', Wth.max() / m, 'D w^ min', Wt.min(), 'D V', b['JV'].min())
    # end: star radius where v_s-h = w^(1)
    for vst in [float(x) for x in sys.argv[2].split(',')]:
        r = np.linspace(1.001 * m, 2 * m, 20000)
        g = vs(r, m, vst) - h(r)
        k = np.argmin(abs(g - W[-1].max()))
        print('v* %.3f: star radius on t^=1: %.4f = %.4f m' % (vst, r[k], r[k] / m))
