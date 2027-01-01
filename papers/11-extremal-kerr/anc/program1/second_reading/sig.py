"""fastest causal curves with fixed polar angle in the shell, from the inner boundary at tau_b to the outer one"""
import sys
from gl import *

def speed(s, t, rho, th):
    x, z = (rho * np.sin(th), rho * np.cos(th))
    g = s.metric(t, x, 0 * t, z, 0)
    G = np.zeros((len(t), 4, 4))
    for (i, j), f in g.items():
        G[:, i, j] = G[:, j, i] = f.c[0]
    n = np.stack([np.sin(th), 0 * th, np.cos(th)], 1)
    tt = G[:, 0, 0]
    tr = (G[:, 0, 1:] * n).sum(1)
    rr = np.einsum('ni,nij,nj->n', n, G[:, 1:, 1:], n)
    tp = G[:, 0, 2]
    pp = G[:, 2, 2]
    rp = (G[:, 2, 1:] * n).sum(1)
    a = rr - rp ** 2 / pp
    b = tr - tp * rp / pp
    c = tt - tp ** 2 / pp
    return ((-b + np.sqrt(b * b - a * c)) / a, (-b - np.sqrt(b * b - a * c)) / a)
if __name__ == '__main__':
    s = Sol(sys.argv[1])
    th = np.linspace(0.001, np.pi / 2, 31)
    for tb in [float(x) for x in sys.argv[2].split(',')]:
        rho = s.rb + 0 * th
        t = tb + 0 * th
        h = 1 / 800.0
        te = np.full(31, np.nan)
        while t[0] < 1 and np.isnan(te).any():
            k1 = speed(s, t, rho, th)[0]
            k2 = speed(s, t + h / 2, np.minimum(rho + h / 2 * k1, 1), th)[0]
            k3 = speed(s, t + h / 2, np.minimum(rho + h / 2 * k2, 1), th)[0]
            k4 = speed(s, t + h, np.minimum(rho + h * k3, 1), th)[0]
            rn = np.minimum(rho + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4), 1)
            f = (rn >= 1) & np.isnan(te)
            te[f] = t[f] + h * (1 - rho[f]) / np.maximum(rn[f] - rho[f], 1e-12)
            rho = rn
            t = t + h
        R = s.emb('o', np.nan_to_num(te, nan=1.0), np.cos(th) ** 2, 0)[0].c[0]
        ei = s.emb('i', tb + 0 * th, np.cos(th) ** 2, 0)
        print('tau_b %.3f: arrival tau %.4f..%.4f, r there min %.4f at th %.2f; inner r %.3f..%.3f v %.3f..%.3f' % (tb, te.min(), te.max(), R.min(), th[R.argmin()], ei[0].c[0].min(), ei[0].c[0].max(), ei[1].c[0].min(), ei[1].c[0].max()), R[::5].round(3))
