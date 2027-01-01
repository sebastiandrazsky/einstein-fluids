"""The correction of the scalar curvature in mode II (Sections 6.2 and 6.4 to 6.6) in one variable x = x^3. The background is
a curved metric with R = 0 that depends on x^3 only; then the segments of Lemma 6.1 are intervals, and all operators of the
text can be computed exactly up to rounding: S, R and G of Lemmas 6.1 and 6.2, the term B of (6.11), the fixed point of
Lemma 6.6. One step of Proposition 4.2 in mode II with k = dx^3, and a second, faster one on top of its result.
Checks: e = R e + L_g S e, L_g G e = e; the scalar curvature is again 0; the size of the correction; the error of (4.3).
What remains of R is the rounding error of the second derivatives (Fourier series). The number of points is GRID
(environment, default 16384); the second step with lambda >= 320 needs 16384."""
import os
import numpy as np
from scipy.integrate import solve_ivp
from scipy.interpolate import make_interp_spline
from scipy.special import i0
from report import check, finish
PI = np.pi; N = int(os.environ.get('GRID', 2**14)); X0, Ln = -1.5, 3.; x = X0+Ln*np.arange(N)/N; dx = Ln/N; kf = 2j*PI*np.fft.fftfreq(N, dx); kf[N//2] = 0
D = lambda u: np.fft.ifft(np.fft.fft(u, axis=0)*kf.reshape((-1,)+(1,)*(u.ndim-1)), axis=0).real
def cum(u):                                            # int_{-inf}^x u for u with compact support (spectral)
    uh = np.fft.fft(u); m = uh[0].real/N; v = np.zeros(N, complex); v[1:] = np.where(kf[1:] != 0, uh[1:]/np.where(kf[1:] == 0, 1, kf[1:]), 0)
    w = np.fft.ifft(v).real+m*(x-X0); return w-w[0]
def bump(c, r):
    s = (x-c)/r; o = np.zeros(N); i = abs(s) < 1; o[i] = np.exp(1-1/(1-s[i]**2)); return o
def curv(g, g1, g2):
    """Ricci, scalar, Gamma^3_33 for metrics that depend on x^3 only; complex arithmetic allowed"""
    gi = np.linalg.inv(g); n = len(g); d1 = np.zeros((n, 4, 4, 4), g.dtype); d1[:, 3] = g1
    Gl = .5*(np.einsum('nbac->nabc', d1)+np.einsum('ncab->nabc', d1)-d1); Gu = np.einsum('nad,ndbc->nabc', gi, Gl)
    d2 = np.zeros((n, 4, 4, 4, 4), g.dtype); d2[:, 3, 3] = g2
    R = .5*(np.einsum('nbcad->nabcd', d2)+np.einsum('nadbc->nabcd', d2)-np.einsum('nacbd->nabcd', d2)-np.einsum('nbdac->nabcd', d2))
    R = R+np.einsum('nebc,nead->nabcd', Gl, Gu)-np.einsum('nebd,neac->nabcd', Gl, Gu)
    Ric = np.einsum('nac,nabcd->nbd', gi, R); return Ric, np.einsum('nab,nab->n', gi, Ric), Gu[:, 3], gi
def scal(j): return curv(*j)[1]
def Tup(j):
    Ric, Rs, _, gi = curv(*j); G = Ric-.5*Rs[:, None, None]*j[0]; return gi@G@gi.transpose(0, 2, 1)/(8*PI)
add = lambda j, h: (j[0]+h, j[1]+D(h), j[2]+D(D(h)))
def background():
    """diag(-A^2,B^2,C^2,1) with R=0 (C from an ODE), then x^i -> x^i + s_i(x)"""
    sn = lambda c, w, p: (lambda y: (c*np.sin(w*y+p), c*w*np.cos(w*y+p), -c*w*w*np.sin(w*y+p))); a = sn(.35, 1.5, .4); b = sn(-.4, 1.2, 1.2)
    def cof(y): a0, a1, a2 = a(y); b0, b1, b2 = b(y); return a1+b1, a2+a1*a1+b2+b1*b1+a1*b1
    f = lambda y, c: [c[1], -c[1]*cof(y)[0]-c[0]*cof(y)[1]]
    so = lambda y1, te: solve_ivp(f, (0., y1), [1., .1], method='DOP853', t_eval=te, rtol=1e-13, atol=1e-14).y
    c = np.concatenate([so(x[0], x[x < 0][::-1])[:, ::-1], so(x[-1], x[x >= 0])], 1); c2 = np.array(f(x, c)[1]); assert c[0].min() > .2
    def sq(e, s): e0, e1, e2 = e(x); v = s*np.exp(2*e0); return v, 2*e1*v, (2*e2+4*e1*e1)*v
    dg = [np.zeros((N, 4, 4)) for _ in range(3)]
    for i, t in enumerate([sq(a, -1), sq(b, 1), (c[0]**2, 2*c[0]*c[1], 2*c[1]**2+2*c[0]*c2), (np.ones(N), 0*x, 0*x)]):
        for m in range(3): dg[m][:, i, i] = t[m]
    P = [np.zeros((N, 4, 4)) for _ in range(3)]; P[0][:] = np.eye(4)
    for i, (am, om) in enumerate([(.2, 1.1), (.15, 1.9), (-.1, 2.3)]): P[0][:, i, 3], P[1][:, i, 3], P[2][:, i, 3] = am*np.sin(om*x), am*om*np.cos(om*x), -am*om**2*np.sin(om*x)
    t = lambda M: M.transpose(0, 2, 1); M3 = lambda i, j, k: t(P[i])@dg[j]@P[k]
    return M3(0, 0, 0), M3(1, 0, 0)+M3(0, 1, 0)+M3(0, 0, 1), M3(2, 0, 0)+M3(0, 2, 0)+M3(0, 0, 2)+2*(M3(1, 1, 0)+M3(1, 0, 1)+M3(0, 1, 1))
class Green:
    """the operators S, R, G of Lemmas 6.1 and 6.2 on D = (-1,1); eta is the function phi_0 of the text, a bump in B_0"""
    def __init__(s, j, hs=None, ce=.1, re=.5, cb=0., rb=.95):
        s.j = j; g = j[0]; Ric, Rs, G3, s.gi = curv(*j); Gab = G3; G3 = Gab[:, 3, 3]; s.sq = np.sqrt(-np.linalg.det(g)); s.g33 = g[:, 3, 3]
        P = Ric[:, 3, 3]-Rs*s.g33/3; sp = make_interp_spline(x, np.stack([P, G3], 1), k=7); mid = sp(x[:-1]+dx/2)
        Mx = lambda p, q, F: np.stack([F[1], p*F[0]+q*F[1]]); F = np.eye(2); s.Ph = np.zeros((N, 2, 2)); s.Ph[0] = F
        for i in range(N-1):
            a = Mx(P[i], G3[i], F); b = Mx(*mid[i], F+dx/2*a); c = Mx(*mid[i], F+dx/2*b); e = Mx(P[i+1], G3[i+1], F+dx*c); F = F+dx/6*(a+2*b+2*c+e); s.Ph[i+1] = F
        s.Ps = np.linalg.inv(s.Ph); eta = bump(ce, re); eta /= eta.sum()*dx; s.Ne = cum(eta); s.eta = eta
        s.t = [(eta*s.Ps[:, m, 0]-D(eta*s.Ps[:, m, 1]))/s.sq for m in range(2)]
        s.hs = []                                      # finite-rank part: h_i = cut-off times L* f_i, f_1, f_2 the solutions of the 33-equation
        for m in range(2):
            f, f1 = s.Ph[:, 0, m], s.Ph[:, 1, m]; Hs = -Gab*f1[:, None, None]; Hs[:, 3, 3] += P*f+G3*f1
            q = Hs-np.einsum('nab,nab->n', s.gi, Hs)[:, None, None]*g-f[:, None, None]*Ric; s.hs.append(bump(cb, rb)[:, None, None]*q)
        if hs is not None: s.hs = hs                   # any smooth h_i with nonsingular moments will do
        s.Lh = [s.L(h) for h in s.hs]; s.m = np.array([s.mom(e) for e in s.Lh]); s.hc = [h-s.S(e) for h, e in zip(s.hs, s.Lh)]
    def L(s, h): g, g1, g2 = s.j; ep = 1e-30; h1 = D(h); return scal((g+1j*ep*h, g1+1j*ep*h1, g2+1j*ep*D(h1))).imag/ep
    def mom(s, e): return np.array([(e*s.sq*s.Ph[:, 0, m]).sum()*dx for m in range(2)])
    def S(s, e):
        k = 0
        for m in range(2):
            c = cum(e*s.sq*s.Ph[:, 0, m]); k = k+s.Ps[:, m, 1]*(s.Ne*(c[-1]-c)-(1-s.Ne)*c)
        k = k/s.sq; up = np.zeros((N, 4, 4)); up[:, 3, 3] = k; up -= (s.g33*k/3)[:, None, None]*s.gi
        return s.j[0]@up@s.j[0].transpose(0, 2, 1)
    def R(s, e): m = s.mom(e); return m[0]*s.t[0]+m[1]*s.t[1]
    def G(s, e, rc=None): c = np.linalg.solve(s.m.T, s.mom(e)) if rc is None else np.linalg.lstsq(s.m.T, s.mom(e), rcond=rc)[0]; return s.S(e)+c[0]*s.hc[0]+c[1]*s.hc[1]
sup = lambda u: abs(u).max()
def step(j, frj, J3, fsp, chi, q0, b, lam, useB=True, nt=64, verbose=True, hs=None):
    """one oscillation with k=dx^3 (J^3, f^3 of size J3 model the O(rho) errors) and the exact correction of the scalar curvature"""
    gr = Green(j, hs); g = j[0]; sq = gr.sq; J = frj/sq[:, None]; J[:, 3] += J3/sq; f = fsp.copy(); f[:, 3] += J3
    ip = lambda a, c: np.einsum('nab,na,nb->n', g, a, c)
    nJ = np.sqrt(-ip(J, J)); u = J/nJ[:, None]; e = f+ip(f, u)[:, None]*u; e /= np.sqrt(ip(e, e))[:, None]
    th = np.arange(nt)/nt; q = (q0*chi)[:, None]*np.cos(2*PI*th); m = nJ/i0(q0*chi)
    Gam = m[:, None, None]*(np.cosh(q)[..., None]*u[:, None]+np.sinh(q)[..., None]*e[:, None])       # (x,theta,a): mean J, constant length
    GG = np.einsum('nta,ntb->ntab', Gam, Gam); mean = GG.mean(1); Xl = np.einsum('nac,ntcd,ndb->ntab', g, b*(GG-mean[:, None]), g)
    kk = np.fft.fftfreq(nt, 1/nt); w = np.zeros((nt, 3), complex); w[1:, 1], w[1:, 2] = 1/(2j*PI*kk[1:]), 1/(2j*PI*kk[1:])**2; w[nt//2] = 0; ph = np.exp(2j*PI*lam*x[:, None]*kk)
    ev = lambda F, p: np.einsum('nk...,nk,k->n...', np.fft.fft(F, axis=1)/nt, ph, w[:, p] if p else np.ones(nt)).real
    ku = gr.gi[:, :, 3]; k2 = gr.gi[:, 3, 3]; Th = -g/(3*k2)[:, None, None]
    H = -16*PI/k2[:, None, None]*ev(Xl, 2); H = H-np.einsum('na,nab,nb->n', ku, H, ku)[:, None, None]*Th
    j1 = add(j, H/lam**2); Y = sq[:, None]*ev(Gam-J[:, None], 1); jd = sq[:, None]*J+D(Y)/lam; jd[:, 3] = sq*J[:, 3]                # beta^{a3}
    def B(h):
        if not useB: return 0*h
        hu = gr.gi@h@gr.gi; Hk = np.einsum('nab,nb->na', H, ku)
        z = -2*np.einsum('nc,nc->n', hu[:, 3], Hk)+hu[:, 3, 3]*np.einsum('nab,nab->n', gr.gi, H)+k2*np.einsum('nab,nab->n', hu, H)
        return -z[:, None, None]*Th/lam**2
    R1 = scal(j1); R0 = scal(j); err = R1-R0; h = 0*g; hist = []
    for it in range(60):
        tot = scal(add(j1, h+B(h))); hist.append(sup(tot-R0)); N_ = tot-R1-gr.L(h); hn = -gr.G(err+N_); d = sup(D(D(hn-h))); h = hn
        if hist[-1] > 1e3 or (it > 5 and hist[-1] > .7*hist[-2]): break           # divergence, or rounding level
    hh = h+B(h); j2 = add(j1, hh); J2 = jd/np.sqrt(-np.linalg.det(j2[0]))[:, None]; T0, T2 = Tup(j), Tup(j2)
    oo = lambda a: np.einsum('na,nb->nab', a, a); E = T2-b*oo(J2)-(T0-b*mean); in_ = chi > 0
    if verbose: print(f'  lam={lam:5.0f} rho={J3:6.0e}: |R1-R0|={sup(err):.2e}  C2 of correction={sup(D(D(hh))):.2e}  C0={sup(hh):.1e}  |R2-R0|={hist[-1]:.1e} after {len(hist)-1:2d} its (ratio {(hist[4]/hist[1])**(1/3) if len(hist) > 4 else 0:.3f})  error of (4.3)={sup(E):.2e}  |T2-T0|={sup(T2-T0):.2f}  support ok={sup(hh[abs(x) > 1.02]):.0e}')
    return j2, jd, dict(before=sup(err), after=hist[-1], corr=sup(D(D(hh))), e43=sup(E), dT=sup(T2-T0), out=sup(hh[abs(x) > 1.02]))
if __name__ == '__main__':
    j = background(); print('background: |R| =', f'{sup(scal(j)):.0e}', ' |T| =', f'{sup(Tup(j)):.3f}')
    gr = Green(j); e = bump(.2, .6)*np.sin(9*x+.3)
    q = sup(e-gr.R(e)-gr.L(gr.S(e))); check('Lemma 6.1(a): e = R e + L_g S e', q < 1e-6, f'{q:.0e}, |e| = 1, |R e| = {sup(gr.R(e)):.2f}')
    q = sup(e-gr.L(gr.G(e))); check('Lemma 6.2: L_g G e = e', q < 1e-3, f'{q:.0e}')
    q = np.linalg.svd(gr.m)[1]; check('the kernel of L_g^* on D is 0', q[1] > .1, f'singular values {q[0]:.3f} {q[1]:.3f}')
    fr = np.stack([1.5+.1*np.sin(x), .3*np.cos(x), .1*x, 0*x], 1); f = np.stack([.1+.05*x, 1+0*x, .3*x, 0*x], 1); chi = bump(0, .7); r = {}
    print('one step, b = 0.05; rho is the size of k(J), k(f)')
    for rho in (0., 1e-2):
        for lam in (20, 40, 80, 160): r[rho, lam] = step(j, fr, rho, f, chi, .8, .05, lam)[2]
    print('second step on the result of a first one (lambda = 20)'); j2, jd, _ = step(j, fr, 0., f, chi, .8, .05, 20)
    f2 = np.stack([.2*x, .3+0*x, 1+0*x, 0*x], 1)
    for lam in (80, 160, 320, 640): r[2, lam] = step(j2, jd, 0., f2, bump(.1, .6), .4, .05, lam, hs=gr.hs)[2]
    for s, l0, l1, name in ((0., 20, 160, 'first step, rho = 0'), (1e-2, 20, 160, 'first step, rho = 0.01'), (2, 80, 640, 'second step')):
        a, b = r[s, l0], r[s, l1]
        check(f'{name}: the correction removes the change of R (at least by the factor 1000)', all(v['after'] < 1e-3*v['before'] for q, v in r.items() if q[0] == s))
        check(f'{name}: change of R before the correction and size of the correction in C^2 fall at least like lambda^(-0.95)', all(a[q]/b[q] > 8**.95 for q in ('before', 'corr')))
        check(f'{name}: the correction has its support in D', max(v['out'] for q, v in r.items() if q[0] == s) < 1e-12)
    check('rho = 0: the error of (4.3) falls like 1/lambda, in both steps', all(6 < r[s, l]['e43']/r[s, 8*l]['e43'] < 10 for s, l in ((0., 20), (2, 80))))
    check('rho = 0.01: the error of (4.3) has a part of size rho', 1e-3 < r[1e-2, 160]['e43'] < 1e-2)
    finish()
