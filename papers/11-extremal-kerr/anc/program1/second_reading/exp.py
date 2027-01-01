"""outgoing/ingoing null expansions of the spheres rho=const in tau=const (shell) and of spheres r=const, v=g(theta) in Kerr"""
import sys
from gl import *

def shell_exp(s, t, rho, th):
    t, rho, th = [np.asarray(v, float).ravel() for v in np.broadcast_arrays(t, rho, th)]
    x, z = (rho * np.sin(th), rho * np.cos(th))
    g = s.metric(t, x, 0 * t, z, 1)
    G, dG, _ = arrays(g, len(t), False)
    gi, Gu = christ(G, dG)
    # f1=rho, f2=tau ; Hess f = d2 f - Gamma^c df_c
    N = len(t)
    e = np.zeros((N, 4))
    e[:, 1] = x / rho
    e[:, 3] = z / rho
    H = np.zeros((N, 4, 4))
    n = np.stack([x, 0 * x, z], 1) / rho[:, None]
    H[:, 1:, 1:] = (np.eye(3)[None] - n[:, :, None] * n[:, None, :]) / rho[:, None, None]
    H1 = H - np.einsum('nabc,na->nbc', Gu, e)
    H2 = -Gu[:, 0]
    P, Q, S = (gi[:, 0, 0], gi[:, 0, 1] * e[:, 1] + gi[:, 0, 3] * e[:, 3], np.einsum('nab,na,nb->n', gi, e, e))
    D = np.sqrt(Q * Q - P * S)
    out = []
    # l = sg*drho + y dtau, null, future (l^tau>0)
    for sg in (1, -1):
        y = (-sg * Q + D) / P
        y2 = (-sg * Q - D) / P
        y = np.where(sg * Q + y * P > 0, y, y2)
        l = sg * e.copy()
        l[:, 0] += y
        k = e * 1.0
        k0 = np.zeros_like(e)
        k0[:, 0] = 1
        # projector h^{ab}=g^{ab}-normal part (span of e,k0)
        # normalised l^tau=1
        B = np.stack([np.einsum('nab,nb->na', gi, e), np.einsum('nab,nb->na', gi, k0)], 1)
        M = np.stack([np.stack([S, Q], 1), np.stack([Q, P], 1)], 1)
        h = gi - np.einsum('nia,nij,njb->nab', B, np.linalg.inv(M), B)
        L = sg * H1 + y[:, None, None] * H2
        lt = np.einsum('nab,nb->na', gi, l)[:, 0]
        out.append(np.einsum('nab,nab->n', h, L) / lt)
    return (out, Q * Q - P * S)

def kerr_exp(a, M, r, th, gp, gpp, p=1.0, pp=0.0):
    """sphere r=const, v=g(theta): theta_+ for l = dr - S/(Q+D) (dv-g' dtheta) ; returns r*theta and the smallest of the spacelike tests"""
    r, th, gp, gpp = [np.asarray(v, float).ravel() for v in np.broadcast_arrays(r, th, gp, gpp)]
    G, dG = ext(a, M, r, th)
    gi, Gu = christ(G, dG)
    N = len(r)
    e = np.zeros((N, 4))
    e[:, 1] = 1
    k = np.zeros((N, 4))
    k[:, 0] = 1
    k[:, 2] = -gp
    H1 = -Gu[:, 1]
    H2 = -Gu[:, 0] + gp[:, None, None] * Gu[:, 2]
    H2[:, 2, 2] -= gpp
    P = np.einsum('nab,na,nb->n', gi, k, k)
    Q = np.einsum('nab,na,nb->n', gi, k, e)
    S = gi[:, 1, 1]
    D = np.sqrt(Q * Q - P * S)
    y = -S / (Q + D)
    B = np.stack([np.einsum('nab,nb->na', gi, e), np.einsum('nab,nb->na', gi, k)], 1)
    M_ = np.stack([np.stack([S, Q], 1), np.stack([Q, P], 1)], 1)
    h = gi - np.einsum('nia,nij,njb->nab', B, np.linalg.inv(M_), B)
    return (r * np.einsum('nab,nab->n', h, H1 + y[:, None, None] * H2), Q * Q - P * S, S)

def g_of(s, side, t, th):
    """derivatives of v on the surface at fixed tau with respect to the exterior polar angle"""
    e = s.emb(side, t, np.cos(th) ** 2, 2)
    h = TS.var(1, 2, 0, th)
    cH = h.comp([np.cos(th), -np.sin(th), -np.cos(th)])
    q = cH * cH
    # series in theta at fixed tau

    def one(f):
        d = TS(1, 2, q.c.copy())
        d.c[0] = 0
        r = TS.const(1, 2, f.c[0]) + d * f.d(1) + d * d * (f.d(1, 1) / 2)
        return r
    R, V, m = [one(f) for f in e[:3]]
    C = cH * (1 + (1 - q) * m)
    i = 1 / np.sqrt(1 - C.c[0] ** 2)
    T = C.comp([np.arccos(C.c[0]), -i, -C.c[0] * i ** 3])
    T1, T2 = (T.d(0), T.d(0, 0))
    f = lambda F: (F.d(0) / T1, (F.d(0, 0) - F.d(0) * T2 / T1) / T1 ** 2)
    return (R.c[0], V.c[0], T.c[0], f(R), f(V))
if __name__ == '__main__':
    s = Sol(sys.argv[1])
    u = np.linspace(0, 1, 41)
    th = np.linspace(0.001, np.pi / 2 - 0.001, 31)
    U, Th = np.meshgrid(u, th, indexing='ij')
    rho = s.rb + (1 - s.rb) * U
    for t in (0, 0.05, 0.1, 0.125, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0):
        (tp, tm), D = shell_exp(s, t + 0 * U, rho, Th)
        tp = (tp * rho.ravel()).reshape(U.shape)
        tm = (tm * rho.ravel()).reshape(U.shape)
        i = np.unravel_index(tp.argmin(), tp.shape)
        print('tau %.3f  min rho*theta+ %.4f at u %.2f th %.2f | max over u of min_th %.4f | theta- max %.3f | D min %.3f' % (t, tp.min(), u[i[0]], th[i[1]], tp.min(1).max(), tm.max(), D.min()), 'profile min_th', tp.min(1)[::5].round(3))
    th = np.linspace(0.01, np.pi / 2 - 0.001, 60)
    for t in (0, 0.05, 0.1, 0.125, 0.15, 0.2, 0.3, 0.4, 0.5, 0.7, 0.75, 0.8, 0.9, 1.0):
        R, V, T, (R1, R2), (V1, V2) = g_of(s, 'o', t + 0 * th, th)
        r = R[0] if t in (0, 1.0) else None
        if r is None:
            print('tau', t, 'outer sphere not r=const')
            continue
        out = []
        for f in np.concatenate([np.linspace(1, 1.2, 21), 1 / np.linspace(0.02, 0.83, 20)]):
            rr = r * f
            x, D, S = kerr_exp(s.a, 1.0, rr + 0 * th, T, V1 - 0 * R1, V2)
            out.append((rr, x.min(), x.max()))
        out = np.array(out)
        print('tau', t, 'Kerr spheres v-r=w: r, min r theta', [(round(a, 3), round(b, 5)) for a, b, c in out[::3]])
