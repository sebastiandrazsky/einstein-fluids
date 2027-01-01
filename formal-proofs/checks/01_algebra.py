"""Exact algebra (sympy): the two points of the loop (3.2), the fluid with a small turbulent pressure (5.1), (5.2), the
formulas (5.11), (5.12), (5.13), the tensors (6.1) and (9.7), the equations (9.4) to (9.6) of the static ball, and the
numbers in Sections 2 and 8. Equation numbers are those of the paper."""
import random
import sympy as sp
import mpmath as mp
from report import check, finish

zero = lambda e: sp.simplify(e) == 0
R = sp.Rational

# --- (3.2): P_+- = J + r_+- f with the weights mu_+-; a = g(J,f)/f^2
a = sp.symbols("a", real=True)
s, F, NJ = sp.symbols("sigma F NJ", positive=True)            # F = f^2, NJ = |J|^2
root = sp.sqrt(a**2 + s)
rp, rm = -a + root, -a - root
mp_, mm_ = -rm / (rp - rm), rp / (rp - rm)
check("(3.2) means: mu_+ r_+ + mu_- r_- = 0, mu_+ r_+^2 + mu_- r_-^2 = sigma",
      zero(mp_ * rp + mm_ * rm) and zero(mp_ * rp**2 + mm_ * rm**2 - s))
check("Section 3: -g(P,P) = |J|^2 - sigma f^2 at both points",
      all(zero(NJ - F * (r**2 + 2 * a * r) - (NJ - s * F)) for r in (rp, rm)))

# --- (5.1), (5.2)
w, t, n, y, yp = sp.symbols("w tau n y yp", positive=True)
N2 = lambda y: n**2 * (1 + 3 * y - y**2)
kap = lambda y: w * (1 + 4 * y) / N2(y)                       # kappa_tau = (w + 4 tau)/N_tau^2, y = tau/w
X, Y = sp.symbols("X Y")                                      # X = kappa_tau |J|^2, Y = kappa |J|^2
# stress (5.1): (kappa_tau - kappa) J J = (tau + tau^2/w) u u, and the trace condition 4 tau - kappa_tau |J|^2 = -w
sol = sp.solve([X - Y - (t + t**2 / w), 4 * t - X + w], [X, Y])
check("(5.2): kappa_tau N_tau^2 = w + 4 tau and N_tau^2 = n^2 (1 + 3y - y^2) solve (5.1) with the trace condition",
      zero(sol[X] - w - 4 * t) and zero(sol[Y] - (w * (1 + 3 * y - y**2)).subs(y, t / w)))
check("Section 5.2: (kappa_tau - kappa) N_tau^2 = tau + tau^2/w",
      zero((kap(y) - w / n**2) * N2(y) - w * (y + y**2)))

# --- (5.11), (5.12)
D = 1 + 3 * yp - yp**2
check("formula before (5.11): (kappa_tau - kappa_tau') N_tau^2",
      zero((kap(y) - kap(yp)) * N2(y) - w * (y - yp) * (1 + y + yp + 4 * y * yp) / D))
zeta = (y - 2 * yp + 4 * y * yp + yp**2) / D
check("(5.12): 1 + zeta = (1 + y + y' + 4 y y')/(1 + 3y' - y'^2)", zero((1 + y + yp + 4 * y * yp) / D - 1 - zeta))
q = sp.lambdify(y, zeta.subs(yp, y / 9) / y)
vals = [q(i / 1000) for i in range(1, 501)]
check("(5.12): zeta/y lies in [1/2, 2] for y' = y/9 and all tested y in (0, 1/2]", min(vals) >= 0.5 and max(vals) <= 2,
      f"from {min(vals):.3f} to {max(vals):.3f}")

# --- (5.13)
M = sp.Matrix(4, 4, lambda i, j: sp.Symbol(f"m{min(i, j)}{max(i, j)}"))
S = sp.zeros(4)
for i in range(4):
    for j in range(i + 1, 4):
        sij = (M[i, i] + M[j, j]) / 2 - M.trace() / 6
        for sg in (1, -1):
            v = sp.zeros(4, 1); v[i] = 1; v[j] = sg
            S += (sij + sg * M[i, j]) * v * v.T / 2
check("(5.13): every symmetric matrix is the sum of the 12 terms", sp.expand(S - M) == sp.zeros(4))
H = R(1, 2) * sp.Matrix([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]])
d = sp.diag(*sp.symbols("d0:4")); Q = H.T * d * H
check("Lemma 5.1(a): the matrix H is orthogonal and H^T diag(d) H has the constant diagonal tr d/4",
      H * H.T == sp.eye(4) and all(zero(Q[i, i] - d.trace() / 4) for i in range(4)))

# --- symbols of the curvature, exact rational tests: (4.8), (6.1), (9.7)
random.seed(1)
rnd = lambda: R(random.randint(-6, 6), random.randint(2, 7))


def ricci_symbol(g, k, h):
    """the terms with second derivatives in (4.8) if d_c d_d g_ab is replaced by k_c k_d h_ab"""
    gi = g.inv(); K = gi * k; kh = h * K; k2 = (k.T * K)[0]; tr = (gi * h).trace()
    return (k * kh.T + kh * k.T - k2 * h - tr * k * k.T) / 2, gi, k2, tr, (K.T * h * K)[0]


ok1 = ok2 = ok3 = True
for _ in range(20):
    L = sp.Matrix(4, 4, lambda i, j: rnd() / 3 + (1 if i == j else 0))
    if L.det() == 0: continue
    g = L.T * sp.diag(-1, 1, 1, 1) * L; k = sp.Matrix([rnd() for _ in range(4)])
    if (k.T * g.inv() * k)[0] == 0: continue
    P = lambda h: (lambda r: r[4] - r[2] * r[3])(ricci_symbol(g, k, h))       # P_g(k,h) = k^a k^b h_ab - k^2 tr h
    h = sp.Matrix(4, 4, lambda i, j: 0)
    for i in range(4):
        for j in range(i, 4): h[i, j] = h[j, i] = rnd()
    Rc, gi, k2, tr, kk = ricci_symbol(g, k, h)
    ok1 &= (gi * Rc).trace() == P(h)
    ok2 &= P(-g / (3 * k2)) == 1
    # X^{ab} with X^{ab} k_b = 0
    B = sp.Matrix(4, 4, lambda i, j: rnd()); pr = sp.eye(4) - (gi * k) * k.T / k2; Xu = pr * (B + B.T) * pr.T
    Xl = g * Xu * g; Sd = -2 / k2 * (Xl - g * (gi * Xl).trace() / 2)
    Rc = ricci_symbol(g, k, Sd)[0]; G = Rc - g * (gi * Rc).trace() / 2
    ok3 &= gi * G * gi == Xu
check("symbol of the scalar curvature = trace of the symbol in (4.8) (20 random rational metrics)", ok1)
check("(6.1): P_g(k, Theta) = 1", ok2)
check("(9.7): S_g(xi)[S_g^+(X)] = X for X^{ab} xi_b = 0", ok3)

# --- the static ball: (9.4), (9.5), (9.6)
r, th = sp.symbols("r theta", positive=True); x0, ph = sp.symbols("x0 phi")
N = sp.Function("N")(r); psi = sp.Function("psi")(r); x = [x0, r, th, ph]
G = sp.diag(-N**2, psi**4, psi**4 * r**2, psi**4 * r**2 * sp.sin(th)**2); Gi = G.inv()
Ga = [[[sum(Gi[i, l] * (sp.diff(G[l, j], x[k]) + sp.diff(G[l, k], x[j]) - sp.diff(G[j, k], x[l])) for l in range(4)) / 2
        for k in range(4)] for j in range(4)] for i in range(4)]
Ric = lambda b, c: sum(sp.diff(Ga[i][b][c], x[i]) - sp.diff(Ga[i][b][i], x[c])
                       + sum(Ga[i][i][l] * Ga[l][b][c] - Ga[i][c][l] * Ga[l][b][i] for l in range(4)) for i in range(4))
Rd = [sp.simplify(Ric(i, i)) for i in range(4)]; Rs = sum(Gi[i, i] * Rd[i] for i in range(4))
E8 = sp.simplify((Rd[0] - G[0, 0] * Rs / 2) / N**2)                            # 8 pi eps
Sr = sp.simplify((Rd[1] - G[1, 1] * Rs / 2) / psi**4)                          # 8 pi S_r
St = sp.simplify((Rd[2] - G[2, 2] * Rs / 2) / (psi**4 * r**2))                 # 8 pi S_t
lap = lambda f: sp.diff(r**2 * sp.diff(f, r), r) / r**2
check("(9.4), first equation", zero(lap(psi) + R(1, 4) * E8 * psi**5))
check("(9.4), second equation", zero(lap(N * psi) - R(1, 4) * N * psi**5 * (E8 + 2 * Sr + 4 * St)))
check("(9.5)", zero(sp.diff(Sr, r) + (E8 + Sr) * N.diff(r) / N + 2 * sp.diff(r * psi**2, r) / (r * psi**2) * (Sr - St)))
check("(9.6)", zero(psi**4 * Sr - (4 * psi.diff(r)**2 / psi**2 + 4 * psi.diff(r) / (r * psi)
                                   + 2 * N.diff(r) / N * (1 / r + 2 * psi.diff(r) / psi))))
check("Lemma 9.1: (r^2 psi^2 N')' = 4 pi r^2 psi^6 N (eps + S_r + 2 S_t)",
      zero(sp.diff(r**2 * psi**2 * N.diff(r), r) - r**2 * psi**6 * N * (E8 + Sr + 2 * St) / 2))

# --- Section 8.3 and Section 2
e = sp.Symbol("e", positive=True); P = sp.Function("p")(e); c2 = P.diff(e); dt = 3 * c2 - 1
check("Section 8.3: Pi'' = -(c_s^2)'/(3 c_s^2 - 1)^3", zero(sp.diff(P.diff(e) / dt, e) / dt + c2.diff(e) / dt**3))
check("(2.9): dn/n = d eps/(eps + p)", zero(1 / e - P / (e * (e + P)) - 1 / (e + P)))
m = mp.quad(lambda q: mp.sqrt(2.5 + 1.5 * mp.sin(2 * mp.pi * q)), [0, .25, .5, .75, 1])
check("Example 8.3: mean of eps^(1/2) = 1.5419..., 1.01 times it = 1.557..., n(5/2) = 1.5811...",
      str(m)[:6] == "1.5419" and str(1.01 * m)[:5] == "1.557" and str(mp.sqrt(2.5))[:6] == "1.5811")
lo, hi = .15**1.5, .15**.5 * 1.15 / 4
check("comment (4) after Theorem D: both inequalities (2.8) are strict for 0.0582 < N^2 < 0.1113",
      lo < .0582 and hi > .1113, f"exactly for {lo:.5f} < N^2 < {hi:.5f}")
tt, al = sp.symbols("t alpha", positive=True); H_ = al / tt
E, p_ = 3 * H_**2, -(3 * H_**2 + 2 * sp.diff(H_, tt))
v = [sp.nsimplify(sp.simplify(q * tt**2).subs(al, R(3, 5))) for q in (E, p_, E - 3 * p_)]
check("Section 2.7: 8 pi t^2 (E, p, n) = (1.08, 0.12, 0.72), E/n = 1.5, 1.5^2.5 = 2.76",
      v == [R(108, 100), R(12, 100), R(72, 100)] and v[0] / v[2] == R(3, 2) and abs(1.5**2.5 - 2.76) < .005)
finish()
