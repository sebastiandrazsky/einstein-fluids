"""The algebra of Section 6.1 on a random curved metric in four variables (Taylor series, no difference quotients except in
the comparison of L_g h with the scalar curvature itself): L_g, its adjoint, the symbol (6.1), the Hessian (6.3), the
recovery of a function from L_g^* phi along a segment by the system (6.4), the mean of the quadratic term in Lemma 6.4, and
the kernel element t^(-1/2) of the flat radiation universe."""
import numpy as np, sympy as sp
from jets import *
from report import check, finish
rng = np.random.default_rng(11); R4 = range(4)
def S(l):
    r = l[0]
    for x in l[1:]: r = r+x
    return r
def rnd_sym(A, x, base, amp, r):
    c1, c2, c3 = r.normal(size=(4, 4, 4)), r.normal(size=(4, 4, 4, 4)), r.normal(size=(4, 4, 4))
    m = [[None]*4 for _ in R4]
    for a in R4:
        for b in range(a, 4):
            s = T.const(A, base[a, b])
            for i in R4:
                s = s+x[i]*(amp*c1[a, b, i])+x[i]*x[i]*x[i]*(amp*c3[a, b, i])
                for j in R4: s = s+x[i]*x[j]*(amp*c2[a, b, i, j])
            m[a][b] = m[b][a] = s
    return stack(m)
def rnd_fun(A, x, r):
    c = r.normal(size=4); d = r.normal(size=(4, 4)); e = r.normal(size=4)
    return S([x[i]*c[i]+x[i]*x[i]*x[i]*e[i] for i in R4]+[x[i]*x[j]*d[i, j] for i in R4 for j in R4])+.7
def geom(g):
    gi = tinv(g); dg = [[[g[a, b].d(c) for c in R4] for b in R4] for a in R4]
    G = [[[S([gi[a, d]*(dg[d][b][c]+dg[d][c][b]-dg[b][c][d])*.5 for d in R4]) for c in R4] for b in R4] for a in R4]
    Ric = [[S([G[a][b][c].d(a)-G[a][b][a].d(c) for a in R4]+[G[a][a][e]*G[e][b][c]-G[a][c][e]*G[e][b][a] for a in R4 for e in R4]) for c in R4] for b in R4]
    return gi, G, Ric, S([gi[a, b]*Ric[a][b] for a in R4 for b in R4])
def Lop(g, h, geo):
    """div div h - box tr h - <Ric,h>; also the vector field V(f) used in the adjoint identity is built from hu, dhu"""
    gi, G, Ric, Rs = geo
    hu = [[S([gi[a, c]*gi[b, d]*h[c, d] for c in R4 for d in R4]) for b in R4] for a in R4]
    tr = S([gi[a, b]*h[a, b] for a in R4 for b in R4])
    dh = [S([hu[a][b].d(b) for b in R4]+[G[a][b][c]*hu[c][b]+G[b][b][c]*hu[a][c] for b in R4 for c in R4]) for a in R4]     # nabla_b h^{ab}
    div = lambda v: S([v[a].d(a) for a in R4]+[G[a][a][b]*v[b] for a in R4 for b in R4])
    gt = [S([gi[a, b]*tr.d(b) for b in R4]) for a in R4]
    return div(dh)-div(gt)-S([hu[a][b]*Ric[a][b] for a in R4 for b in R4]), hu, tr, dh, gt, div
def Ladj(g, f, geo):
    gi, G, Ric, Rs = geo
    Hs = [[f.d(a).d(b)-S([G[c][a][b]*f.d(c) for c in R4]) for b in R4] for a in R4]
    bx = S([gi[a, b]*Hs[a][b] for a in R4 for b in R4])
    return [[Hs[a][b]-g[a, b]*bx-f*Ric[a][b] for b in R4] for a in R4], bx, Hs
eta = np.diag([-1., 1, 1, 1])
A = Alg(4); x0 = np.array([.1, -.05, .08, .03]); x = T.var(A, x0)
g = rnd_sym(A, x, eta, .1, np.random.default_rng(1)); h = rnd_sym(A, x, np.zeros((4, 4)), .5, np.random.default_rng(2)); f = rnd_fun(A, x, np.random.default_rng(3))
geo = geom(g); Lh, hu, tr, dh, gt, div = Lop(g, h, geo)
ep = 1e-4; Rp, Rm = geom(g+h*ep)[3].v, geom(g-h*ep)[3].v
check('L_g h is the derivative of the scalar curvature in the direction h', abs(Lh.v-(Rp-Rm)/2/ep) < 1e-6*abs(Lh.v), f'{Lh.v:.6f}, difference {abs(Lh.v-(Rp-Rm)/2/ep):.0e}')
Ls, bx, Hs = Ladj(g, f, geo); gi = geo[0]
V = [f*(dh[a]-gt[a])-S([hu[a][b]*f.d(b) for b in R4])+tr*S([gi[a, b]*f.d(b) for b in R4]) for a in R4]
q = abs((f*Lh-S([Ls[a][b]*hu[a][b] for a in R4 for b in R4])-div(V)).v); check('phi L_g h - <L_g^* phi, h> is a divergence', q < 1e-10, f'{q:.0e}')
trq = S([gi[a, b]*Ls[a][b] for a in R4 for b in R4])
q = max(abs((Hs[a][b]-Ls[a][b]+g[a, b]*trq*(1/3)-f*(geo[2][a][b]-g[a, b]*geo[3]*(1/3))).v) for a in R4 for b in R4); check('(6.3): the Hessian of phi from q = L_g^* phi and phi', q < 1e-10, f'{q:.0e}')
# symbol
k = rng.normal(size=4); gv = g.v; giv = np.linalg.inv(gv); ku = giv@k; k2 = k@ku; Th = -gv/(3*k2)
check('(6.1): P_g(k, Theta) = 1', abs(ku@Th@ku-k2*np.trace(giv@Th)-1) < 1e-12)
for sgn in [1, -1, 0]:
    nk = np.array([1., 1, 0, 0]) if sgn == 0 else (np.array([.2, 1, .3, 0]) if sgn == 1 else np.array([1., .2, 0, .3]))
    M = np.outer(nk, nk)-(nk@eta@nk)*eta; check(f'the symbol of L_g^* is not zero at a covector with k^2 = {nk@eta@nk:.3f}', np.abs(M).max() > .1)
# recovery along a segment
def field(pt):
    B = Alg(3); X = T.var(B, pt); gg = rnd_sym(B, X, eta, .1, np.random.default_rng(1)); ff = rnd_fun(B, X, np.random.default_rng(3)); gg_ = geom(gg)
    q, _, _ = Ladj(gg, ff, gg_); gi_ = gg_[0].v; q = np.array([[q[a][b].v for b in R4] for a in R4]); Ric = np.array([[gg_[2][a][b].v for b in R4] for a in R4])
    return ff.v, np.array([ff.d(a).v for a in R4]), np.array([[[gg_[1][c][a][b].v for b in R4] for a in R4] for c in R4]), Ric-gg.v*gg_[3].v/3, q-gg.v*np.trace(gi_@q)/3
xa, y = np.array([-.1, .05, .0, .1]), np.array([.12, -.1, .1, -.05]); d = y-xa
def rhs(s, F):
    _, _, Gm, P, qt = field(xa+s*d)
    return np.concatenate([[d@F[1:]], np.einsum('cab,a,c->b', Gm, d, F[1:])+F[0]*(d@P)+d@qt])
f0, df0, *_ = field(xa); F = np.concatenate([[f0], df0]); n = 40; H = 1/n
for i in range(n):
    s = i*H; a1 = rhs(s, F); a2 = rhs(s+H/2, F+H/2*a1); a3 = rhs(s+H/2, F+H/2*a2); a4 = rhs(s+H, F+H*a3); F = F+H/6*(a1+2*a2+2*a3+a4)
q = max(abs(F[0]-field(y)[0]), abs(F[1:]-field(y)[1]).max()); check('(6.4): phi and its gradient at y from their values at x_0 and L_g^* phi on the segment (Runge-Kutta, 40 steps)', q < 1e-7, f'{q:.0e}')
# quadratic term: plane wave with S k = 0, tr S = 0
A2 = Alg(2); z = T.var(A2, np.zeros(4)); k = np.array([0., 0, 0, 1.3])
def R2(Smat, ph):
    def Rs(e):
        c, s = np.cos(ph), np.sin(ph); th = z[3]*k[3]; w = (th*(-s)+th*th*(-c/2)+c)*e
        return geom(stack([[w*Smat[a, b]+eta[a, b] for b in R4] for a in R4]))[3].v
    e = 1e-3; return (Rs(e)+Rs(-e)-2*Rs(0.))/2/e/e
for nm, Sm in [('uu+ee', np.diag([1., 1, 0, 0])), ('ue+eu', np.array([[0, 1., 0, 0], [1, 0, 0, 0], [0]*4, [0]*4])), ('ee-e\'e\'', np.diag([0., 1, -1, 0]))]:
    m = np.mean([R2(Sm, p) for p in np.arange(16)*2*np.pi/16]); S2 = np.trace(eta@Sm@eta@Sm)
    check(f'Lemma 6.4: the mean of Q(h,h) for h = S cos(k x), S = {nm}, is -(1/8) k^2 S_ab S^ab', abs(m+k@k*S2/8) < 1e-5, f'{m:.6f}, {-k@k*S2/8:.6f}')
# flat radiation universe
t = sp.symbols('t', positive=True); X = [t]+list(sp.symbols('x1:4')); gg = sp.diag(-1, t, t, t); gI = gg.inv(); ff = 1/sp.sqrt(t)
Gm = [[[sum(gI[a, e]*(sp.diff(gg[e, b], X[c])+sp.diff(gg[e, c], X[b])-sp.diff(gg[b, c], X[e])) for e in R4)/2 for c in R4] for b in R4] for a in R4]
Rc = sp.Matrix(4, 4, lambda b, c: sp.simplify(sum(sp.diff(Gm[a][b][c], X[a])-sp.diff(Gm[a][b][a], X[c])+sum(Gm[a][a][e]*Gm[e][b][c]-Gm[a][c][e]*Gm[e][b][a] for e in R4) for a in R4)))
Hf = sp.Matrix(4, 4, lambda a, b: sp.diff(ff, X[a], X[b])-sum(Gm[c][a][b]*sp.diff(ff, X[c]) for c in R4)); bxf = sum(gI[a, a]*Hf[a, a] for a in R4)
check('flat radiation universe -dt^2 + t|dx|^2: L_g^* t^(-1/2) = 0', sp.simplify(Hf-gg*bxf-ff*Rc) == sp.zeros(4))
finish()
