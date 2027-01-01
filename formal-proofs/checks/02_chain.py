"""A chain of 1 + 14 steps of the iteration of Section 5 at one point, with 60 digits. It is the limit rho -> 0,
lambda -> infinity, delta -> 0 of the construction: a rank-one term b sigma f f is removed by replacing J by one of the two
points P_+- of (3.2), with the probabilities mu_+-, and T by T + b (P P - J J - sigma f f).
First step: Lemma 5.1(a), then T = (p + tau) g^-1 + kappa_tau J J. Later steps: tau -> tau/9 with the 12 vectors of (5.14).
Laws: dust, p = c eps, radiation, and arbitrary numbers (p, w, n); p, w, n do not change (mode II), and for these exact
operations neither does the trace of T, so the chain is also that of mode I."""
import numpy as np
import mpmath as mp
from report import check, finish

mp.mp.dps = 60
rng = np.random.default_rng(3)
big = lambda A: np.vectorize(mp.mpf, otypes=[object])(np.asarray(A))
to_mp = lambda A: mp.matrix(A.tolist())
to_np = lambda M: np.array(M.tolist(), dtype=object)
eta, one = big(np.diag([-1., 1, 1, 1])), big(np.eye(4))
dot = lambda a, b: a @ eta @ b
sqrt = mp.sqrt
eigmin = lambda A: min(mp.eigsy(to_mp(A), eigvals_only=True))
Hm = big([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]) / 2


def boost(v):
    gm = sqrt(1 + v @ v); L = big(np.eye(4)); L[0, 0] = gm; L[0, 1:] = L[1:, 0] = v; L[1:, 1:] += np.outer(v, v) / (1 + gm)
    return L


def Nkap(p, w, n, tau):                                       # (5.2)
    y = tau / w; N2 = n * n * (1 + 3 * y - y * y)
    return N2, (w + 4 * tau) / N2


def four(A):
    """Lemma 5.1(a): A = sum of 4 terms f f with g(f,f) = tr A/4"""
    Z = to_np(mp.cholesky(to_mp(A))); _, O = mp.eigsy(to_mp(Z.T @ eta @ Z)); F = Z @ to_np(O) @ Hm
    f = [F[:, i] for i in range(4)]; tr = np.trace(eta @ A)
    assert abs(sum(np.outer(v, v) for v in f) - A).max() < 1e-50 and all(abs(dot(v, v) - tr / 4) < 1e-50 for v in f)
    return [(mp.mpf(1), v) for v in f]


def twelve(A, J, zeta, dtau):
    """(5.13), (5.14): A = sum of 12 terms, in the frame of Section 5.4"""
    u = J / sqrt(-dot(J, J)); E = eta + 2 * np.outer(eta @ u, eta @ u); fr = [u]
    i, j, k = big([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]), big([[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]]), None
    k = i @ j                                                 # left multiplication by the imaginary quaternions
    for q in (i, j, k):
        v = q @ u
        for e in fr: v = v - (e @ E @ v) * e
        fr.append(v / sqrt(v @ E @ v))
    U = np.stack([sqrt(zeta) * fr[0], *fr[1:]], 1); Ui = to_np(to_mp(U)**-1); M = Ui @ A @ Ui.T / dtau; tr = np.trace(M)
    out = []
    for a in range(4):
        for c in range(a + 1, 4):
            s = (M[a, a] + M[c, c]) / 2 - tr / 6
            for sg in (1, -1): out.append((dtau * (s + sg * M[a, c]), (U[:, a] + sg * U[:, c]) / sqrt(2)))
    assert abs(sum(c * np.outer(v, v) for c, v in out) - A).max() < 1e-50 * max(1, abs(A).max())
    assert all(c > 0 and dot(v, v) >= .25 and v @ E @ v <= 1.0000001 for c, v in out)       # bounds after (5.14)
    return out


def remove(T, J, b, terms):
    for c, f in terms:                                        # c f f = b sigma f f
        sig = c / b; a = dot(J, f) / dot(f, f); J2 = -dot(J, J); assert dot(f, f) * sig < J2
        r = sqrt(a * a + sig); rp, rm = -a + r, -a - r; mup = -rm / (rp - rm)
        J1 = J + (rp if rng.random() < mup else rm) * f
        T = T + b * (np.outer(J1, J1) - np.outer(J, J)) - c * np.outer(f, f); J = J1
    return T, J


def numbers(name):
    if name == "radiation": p = mp.mpf(rng.uniform(.05, .95)); return p, 4 * p, p**mp.mpf(.75)
    if name == "any p, w, n": return mp.mpf(rng.normal()), mp.mpf(rng.exponential() + .05), mp.mpf(rng.exponential() + .05)
    c = mp.mpf(name); return c, 1 + c, mp.mpf(1)              # p = c eps at eps = 1; n = 1 is a choice of the unit


print("law          largest defect of (5.3)   largest angle/sqrt(tau/w) in the later steps 1, 4, 7, 10, 13   last tau/w")
for name in ("0", "0.1", "0.25", "0.6", "1", "2", "radiation", "any p, w, n"):
    worst, rows = mp.mpf(0), []
    while len(rows) < 12:
        p, w, n = numbers(name); q = big(rng.exponential(.5, size=3) + .02); L = boost(big(rng.normal(size=3) * .6))
        T = L @ np.diag([w - p + sum(q), *(p + q)]) @ L.T     # tr T = 3p - eps, principal pressures p + q_i
        k0 = w / n**2
        J = L @ boost(big(rng.normal(size=3) * .15)) @ one[0] * sqrt((w + rng.uniform(.02, .98) * sum(q)) / k0)
        if eigmin(T - p * eta - k0 * np.outer(J, J)) <= 0: continue                         # (2.3) has to hold
        tau = w / 50
        while True:
            N2, b = Nkap(p, w, n, tau); A = T - (p + tau) * eta - b * np.outer(J, J)
            if eigmin(A) > 0 and np.trace(eta @ A) > 0: break
            tau /= 2
        T, J = remove(T, J, b, four(A)); seq = []
        for step in range(15):
            N2, k = Nkap(p, w, n, tau)
            worst = max(worst, abs(T - (p + tau) * eta - k * np.outer(J, J)).max() / abs(T).max(), abs(-dot(J, J) / N2 - 1))
            if step == 14: break
            t2 = tau / 9; y, y2 = tau / w, t2 / w; zeta = (y - 2 * y2 + 4 * y * y2 + y2**2) / (1 + 3 * y2 - y2**2)
            _, b = Nkap(p, w, n, t2); A = T - (p + t2) * eta - b * np.outer(J, J)
            T1, J1 = remove(T, J, b, twelve(A, J, zeta, tau - t2))
            seq.append(float(mp.acosh(max(-dot(J, J1) / sqrt(dot(J, J) * dot(J1, J1)), 1)) / sqrt(y))); T, J, tau = T1, J1, t2
        rows.append(seq)
    r = np.array(rows).max(0)
    print(f"{('p = ' + name + ' eps') if name[0].isdigit() else name:<14} {float(worst):8.1e}                 ",
          " ".join(f"{v:5.2f}" for v in r[[0, 3, 6, 9, 12]]), f"          {float(tau / w):.0e}", flush=True)
    check(f"{name}: 12 random strict subsolutions, 1 + 14 steps, (5.3) holds to 50 digits", worst < 1e-50)
    check(f"{name}: (5.9), the angle is at most 6 sqrt(tau/w) in every later step", r.max() < 6, f"largest {r.max():.2f}")
finish()
