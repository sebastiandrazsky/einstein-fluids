"""Section 8: mixtures of fluids (random weights, pressures and velocities).
Lemma 8.1 for radiation with rest mass, n = p^(3/4), and Proposition 8.2 for p = K eps^1.6 on the range c_s^2 < 1/3. Two
controls that have to fail: Lemma 8.1 with |J|^(4/3) in place of the minimum, and Proposition 8.2 on the range c_s^2 > 1/3."""
import numpy as np
from scipy.optimize import brentq
from report import check, finish

eta = np.diag([-1., 1, 1, 1]); rng = np.random.default_rng(5)
least = lambda A: np.linalg.eigvalsh(A)[0]


def flows(m, sizes):
    v = rng.normal(size=(m, 3)) * rng.choice(sizes); return np.c_[np.sqrt(1 + (v**2).sum(1)), v]


mn, n_bad, control = 9., 0, 0
for _ in range(40000):
    m = rng.integers(1, 6); w = rng.dirichlet(np.ones(m)); p = rng.exponential(size=m)**3; u = flows(m, [.1, 1, 3]); pm = w @ p
    J = (w * p**.75) @ u; T = 4 * np.einsum('i,i,ia,ib->ab', w, p, u, u) + pm * eta; Jn = np.sqrt(-J @ eta @ J)
    ph = min(pm, Jn**(4 / 3)); sc = abs(T).max() * np.sqrt(ph) + 1e-300
    mn = min(mn, least(np.sqrt(ph) * (T - ph * eta) - 4 * np.outer(J, J)) / sc); n_bad += Jn < ph**.75 * (1 - 1e-12)
    q = Jn**(4 / 3); control += least(np.sqrt(q) * (T - q * eta) - 4 * np.outer(J, J)) / sc < -1e-9
check("Lemma 8.1: both inequalities hold for 40000 random mixtures", mn > -1e-12 and n_bad == 0, f"least relative eigenvalue {mn:.0e}")
check("control: with |J|^(4/3) in place of the minimum the first inequality fails for some mixtures", control > 0, f"{control} of 40000")

g, em = 1.6, (1 / 4.8)**(1 / .6)                                    # c_s^2 = 1/3 at eps = em
for lo, hi, name in ((0, 1, "c_s^2 < 1/3"), (1.2, 6, "c_s^2 > 1/3")):
    bad = used = 0
    for _ in range(4000):
        m = rng.integers(1, 5); w = rng.dirichlet(np.ones(m)); e = em * rng.uniform(lo, hi, size=m); p = e**g; u = flows(m, [.02, .3])
        T = np.einsum('i,i,ia,ib->ab', w, e + p, u, u) + (w @ p) * eta; tr = w @ (3 * p - e); F = lambda x: 3 * x**g - x - tr
        a, b = (1e-12 * em, em) if lo == 0 else (em, 20 * em)
        if F(a) * F(b) > 0: continue
        used += 1; bad += least(T - brentq(F, a, b, xtol=1e-15)**g * eta) < -1e-10
    if lo == 0: check(f"Proposition 8.2, {name}: T - p g^-1 is not negative in any direction", bad == 0 and used > 3000, f"{used} mixtures")
    else: check(f"control, {name}: this fails for some mixtures", bad > 0, f"{bad} of {used}")
finish()
