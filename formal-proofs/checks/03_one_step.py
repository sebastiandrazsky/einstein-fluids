"""One step of Proposition 4.2 on a random curved background in four variables, with the full Einstein tensor.
Background: a polynomial metric; J, f, sigma depend on x; b is constant. The loop of Lemma 3.1 with a smooth step of width
delta, the current (4.6), the metric (4.7) in mode I and (6.14) in mode II (without the correction (6.15) of the scalar
curvature, which is tested in 06_correction_one_variable.py). Derivatives in the fast variable by Fourier series,
derivatives of the smooth coefficients by differences. rho is the distance from the point x_U where k(J) = k(f) = 0.
Expected: the errors of (4.3) and (4.4) are O(1/lambda) + O(rho) + O(delta), where the energy tensor changes by order one;
in mode II the scalar curvature changes only by O(1/lambda) for every rho. Control: with the wrong sign of H nothing cancels."""
import numpy as np
from report import check, finish

rng = np.random.default_rng(11); pi = np.pi
eta = np.diag([-1., 1, 1, 1]); sym = lambda A: (A + A.T) / 2


def einstein(G, dG, ddG):
    """G^{ab}/8 pi and the scalar curvature from g_ab, dG[c,a,b], ddG[c,d,a,b]"""
    gi = np.linalg.inv(G)
    Gl = (np.einsum('bac->abc', dG) + np.einsum('cab->abc', dG) - dG) / 2; Gu = np.einsum('ae,ebc->abc', gi, Gl)
    R = (np.einsum('bcad->abcd', ddG) + np.einsum('adbc->abcd', ddG) - np.einsum('acbd->abcd', ddG) - np.einsum('bdac->abcd', ddG)) / 2
    A = np.einsum('ebc,ead->bcad', Gl, Gu); R = R + np.einsum('bcad->abcd', A) - np.einsum('bdac->abcd', A)
    Ric = np.einsum('ac,abcd->bd', gi, R); S = np.sum(gi * Ric)
    return gi @ (Ric - G * S / 2) @ gi / (8 * pi), S


C1 = [sym(rng.normal(size=(4, 4))) * .08 for _ in range(4)]
C2 = [[sym(rng.normal(size=(4, 4))) * .15 for _ in range(4)] for _ in range(4)]


def background(x):
    G = eta + sum(C1[i] * x[i] for i in range(4)) + sum(C2[i][j] * x[i] * x[j] for i in range(4) for j in range(4))
    d = np.array([C1[c] + sum((C2[c][j] + C2[j][c]) * x[j] for j in range(4)) for c in range(4)])
    return G, d, np.array([[C2[c][e] + C2[e][c] for e in range(4)] for c in range(4)])


J1, F1 = rng.normal(size=(4, 4)) * .2, rng.normal(size=(4, 4)) * .2
Jf = lambda x: np.array([1.3, .2, -.1, .3]) + J1 @ x
ff = lambda x: np.array([.15, .9, .3, -.2]) + F1 @ x
sigma = lambda x: .5 + .1 * x[1]
b = .7
k = np.linalg.svd(np.array([Jf(np.zeros(4)), ff(np.zeros(4))]))[2][2:].T @ rng.normal(size=2); k /= np.linalg.norm(k); ell = k
M = 4096; th = np.arange(M) / M; freq = np.fft.fftfreq(M, 1 / M)


def loop(x, delta):
    """Section 3: the loop Gamma(x, theta) at the points theta = j/M"""
    G = background(x)[0]; j, f, s = Jf(x), ff(x), sigma(x); f2 = f @ G @ f; Jn = np.sqrt(-j @ G @ j); u = j / Jn
    e = f + (f @ G @ u) * u; e /= np.sqrt(e @ G @ e); a = j @ G @ f / f2; rp, rm = -a + np.sqrt(a * a + s), -a - np.sqrt(a * a + s)
    Ns = np.sqrt(Jn**2 - s * f2); tp, tm = np.arcsinh(rp * (f @ G @ e) / Ns), np.arcsinh(rm * (f @ G @ e) / Ns); mu = -rm / (rp - rm)  # (3.3)
    S = lambda t: .5 * (1 + np.tanh(2 * t / delta)); om = tm + (tp - tm) * S(th - .02) * S(mu + .02 - th)
    w0 = .5 * np.log(np.mean(np.exp(-om)) / np.mean(np.exp(om))); m = Jn / np.mean(np.cosh(om + w0))
    Ga = m * (np.cosh(om + w0)[:, None] * u + np.sinh(om + w0)[:, None] * e)
    return G, j, f, s, Ga, Ga.T @ Ga / M, max(abs(om + w0)), tp - tm


def primitive(Y, n):
    c = np.fft.fft(Y, axis=0); q = freq.copy(); q[0] = q[M // 2] = 1; fac = (2j * pi * q)**-n; fac[0] = fac[M // 2] = 0
    return np.real(np.fft.ifft(c * fac.reshape(-1, *[1] * (Y.ndim - 1)), axis=0))


dth = lambda q: np.real(np.fft.ifft(np.fft.fft(q, axis=0) * (2j * pi * freq).reshape(-1, *[1] * (q.ndim - 1)), axis=0))


def fields(x, delta, mode, sign):
    G, j, f, s, Ga, GG, _, _ = loop(x, delta); X = b * (np.einsum('ta,tb->tab', Ga, Ga) - GG); gi = np.linalg.inv(G); k2 = k @ gi @ k
    H = -sign * 16 * pi / k2 * np.einsum('ac,bd,tcd->tab', G, G, X)                       # second derivative of (4.7)
    if mode == 2:                                                                           # (6.14)
        ku = gi @ k; P = np.einsum('a,b,tab->t', ku, ku, H) - k2 * np.einsum('ab,tab->t', gi, H); H = H + P[:, None, None] * G / (3 * k2)
    return primitive(H, 2), primitive(np.sqrt(-np.linalg.det(G)) * (Ga - j), 1)


def step(x, lam, delta, mode=1, sign=1, h=2e-4):
    H, Y = fields(x, delta, mode, sign); E = np.eye(4) * h
    pl, mi = [fields(x + E[i], delta, mode, sign) for i in range(4)], [fields(x - E[i], delta, mode, sign) for i in range(4)]
    dH, dY = (np.array([(pl[i][q] - mi[i][q]) / (2 * h) for i in range(4)]) for q in (0, 1))
    Hd = dth(H); Hdd = dth(Hd); Yd = dth(Y); dHd = np.array([dth(q) for q in dH])
    G, d, dd = background(x); T, S = einstein(G, d, dd); j, f, s = Jf(x), ff(x), sigma(x); out = []
    for t in rng.integers(M, size=12):                                                      # 12 random phases
        g1 = G + H[t] / lam**2; d1 = d + np.array([k[c] * Hd[t] / lam + dH[c][t] / lam**2 for c in range(4)])
        dd1 = dd + np.array([[k[c] * k[e] * Hdd[t] + (k[c] * dHd[e][t] + k[e] * dHd[c][t]) / lam for e in range(4)] for c in range(4)])
        T1, S1 = einstein(g1, d1, dd1)
        jd = (np.sqrt(-np.linalg.det(G)) * j + Yd[t] * (k @ ell) - ell * (k @ Yd[t])
              + (np.einsum('ba,b->a', dY[:, t], ell) - ell * np.einsum('bb->', dY[:, t])) / lam)  # sg J^a + d_b beta^{ab}
        Jn = jd / np.sqrt(-np.linalg.det(g1))
        e1 = T1 - b * np.outer(Jn, Jn) - (T - b * np.outer(j, j) - b * s * np.outer(f, f))
        e2 = -Jn @ g1 @ Jn - (-j @ G @ j - s * (f @ G @ f)); out.append((abs(e1).max(), abs(e2), abs(S1 - S), abs(T1 - T).max()))
    return np.max(out, 0)


if __name__ == '__main__':
    z = np.zeros(4); G, j, f, s, Ga, GG, ang, span = loop(z, .002)
    check("Lemma 3.1(a): the mean of Gamma is J", abs(Ga.mean(0) - j).max() < 1e-12)
    check("Lemma 3.1(b): g(Gamma,Gamma) is constant", np.ptp(np.einsum('ta,ab,tb->t', Ga, G, Ga)) < 1e-12)
    e = [abs(loop(z, q)[5] - np.outer(j, j) - s * np.outer(f, f)).max() for q in (.008, .004, .002)]
    check("Lemma 3.1(c): the mean of Gamma Gamma tends to J J + sigma f f as delta -> 0", e[2] < .01 and e[0] / e[2] > 3, "errors " + " ".join(f"{q:.1e}" for q in e))
    check("Lemma 3.1(e): the angle between Gamma and J is at most theta_+ - theta_-", ang <= span, f"{ang:.3f} <= {span:.3f}")
    e1 = rng.normal(size=4); e1 /= np.linalg.norm(e1)
    print("mode   rho  lambda  delta   error of (4.3)  error of (4.4)  |R[g'] - R[g]|  |T[g'] - T[g]|"); res = {}
    for mode in (1, 2):
        for rho, lam, de in ((0, 1e2, .002), (0, 1e3, .002), (0, 1e4, .002), (0, 1e6, .004), (0, 1e6, .002), (.1, 1e6, .002), (.01, 1e6, .002), (.001, 1e6, .002)):
            r = res[mode, rho, lam, de] = step(rho * e1, lam, de, mode)
            print(f"{mode:3d}  {rho:5.0e}  {lam:5.0e}  {de}   {r[0]:12.1e}  {r[1]:14.1e}  {r[2]:15.1e}  {r[3]:13.2f}", flush=True)
    for mode in (1, 2):
        q = lambda rho, lam, i: res[mode, rho, lam, .002][i]
        check(f"mode {mode}: |R[g'] - R[g]| falls like 1/lambda at rho = 0", 5 < q(0, 1e2, 2) / q(0, 1e3, 2) < 20 and 5 < q(0, 1e3, 2) / q(0, 1e4, 2) < 20)
        check(f"mode {mode}: the part of the errors of (4.3), (4.4) that depends on lambda falls at least like 1/lambda from 10^2 to 10^3",
              all(q(0, 1e2, i) - q(0, 1e6, i) > 7 * (q(0, 1e3, i) - q(0, 1e6, i)) for i in (0, 1)))
        check(f"mode {mode}: the rest is halved with delta and is below 0.01",
              all(1.7 < res[mode, 0, 1e6, .004][i] / q(0, 1e6, i) < 2.3 and q(0, 1e6, i) < .01 for i in (0, 1)))
        check(f"mode {mode}: the error at rho = 0.1 is larger and falls with rho", q(.1, 1e6, 0) > 3 * q(.01, 1e6, 0))
    check("at rho = 0.1 and lambda = 10^6 the change of R in mode 2 is less than 1/100 of that in mode 1", res[2, .1, 1e6, .002][2] < .01 * res[1, .1, 1e6, .002][2])
    r = step(z, 1e6, .002, 1, -1); check("control: with the wrong sign of H the error of (4.3) is of order one", r[0] > .3, f"{r[0]:.2f}")
    finish()
