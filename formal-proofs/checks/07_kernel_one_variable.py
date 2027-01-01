"""Lemma 6.4 and Proposition 6.5 in one variable x = x^3. The metric g = X(-dt^2+dy^2+dz^2) + dx^2, X = x+3, has R = 0 and
the kernel element phi = X^(-1/2) of L_g^*. Two solutions v of L_g v = 0 with disjoint supports and opposite signs of
<Q(v,v), phi>, then the deformation of second order with R = 0, and the kernel of the new metric. The smallest singular value
of the matrix of moments is 0 exactly if there is a kernel; after the deformation it is about 0.0028 a^2."""
import os; os.environ.setdefault('GRID', '8192')
from importlib import import_module
globals().update(vars(import_module('06_correction_one_variable')))
X = x+3.; e4 = np.diag([-1., 1, 1, 0]); I3 = np.diag([0., 0, 0, 1])
j = (X[:, None, None]*e4+I3, np.repeat(e4[None], N, 0), np.zeros((N, 4, 4))); f = X**-.5
gr = Green(j); sq = gr.sq; pair = lambda e, w: (e*w*sq).sum()*dx
sv = np.linalg.svd(gr.m)[1]; check('R[g] = 0 and the kernel has dimension 1', sup(scal(j)) < 1e-14 and sv[1] < 1e-12*sv[0], f'singular values {sv[0]:.3f} {sv[1]:.0e}')
c = np.linalg.svd(gr.m)[2][-1]; fk = gr.Ph[:, 0]@c; q = np.ptp(fk/f)/abs(fk/f).max(); check('it is spanned by X^(-1/2)', q < 1e-10, f'{q:.0e}')
def wave(S, c0, r0, mu):
    v = (bump(c0, r0)*np.cos(2*PI*mu*x)/mu)[:, None, None]*S*X[:, None, None]
    g_ = np.random.default_rng(int(10+10*c0)).normal(size=(4, 4)); v = v+(bump(c0, r0)*np.sin(2*PI*5*x+1)/30)[:, None, None]*(g_+g_.T)     # generic part, L of it is not 0
    global L0; L0 = sup(gr.L(v)); loc = Green(j, ce=c0, re=.8*r0, cb=c0, rb=r0); v = v-loc.G(loc.L(v), 1e-7); q = sup(gr.L(v)); check('a wave v with L_g v = 0', q < 1e-5*L0, f'|L_g v| = {L0:.2f} before the correction, {q:.0e} after'); return v
S1 = np.zeros((4, 4)); S1[0, 1] = S1[1, 0] = 1.; S2 = np.diag([0., 1, -1, 0]); vs = [wave(S1, -.45, .4, 12), wave(S2, .45, .4, 12)]
def Q(v): e = 1e-3; z = lambda t: scal(add(j, t*v)); return (z(e)+z(-e)-2*z(0.))/2/e/e
q = [pair(Q(v), f) for v in vs]
check('Lemma 6.4: <Q(v,v), phi> has both signs', q[0] > 1 and q[1] < -1, f'{q[0]:.3f} {q[1]:.3f}'); check('the supports of the two waves are disjoint', max(sup(vs[0][x > .05]), sup(vs[1][x < -.05])) < 1e-11)
cl = [1/abs(q[0])**.5, 1/abs(q[1])**.5]; nrm = max(sup(D(D(cl[l]*vs[l]))) for l in (0, 1)); cl = [a/nrm for a in cl]
ef = bump(0, .9); ef = ef/pair(ef, f)
def solve(a, xx):
    v = a*(cl[0]*(1+xx)**.5*vs[0]+cl[1]*(1-xx)**.5*vs[1]); r = 0*x
    for it in range(12):
        h = v+gr.G(r, 1e-7); Nh = scal(add(j, h))-gr.L(h); r = -(Nh-pair(Nh, f)*ef)
    return h, pair(Nh, f)
print('   a     x      |h|_C2   |R| after    |R| for a*sum c v alone   sing. values of the kernel matrix   smallest/a^2')
rat = []
for a in (.8, .4, .2, .1):
    x0, x1 = 0., .02; F0, F1 = solve(a, x0)[1], solve(a, x1)[1]
    for it in range(6):
        if abs(F1-F0) < 1e-15: break
        x0, x1, F0 = x1, x1-F1*(x1-x0)/(F1-F0), F1; h, F1 = solve(a, x1)
    jn = add(j, h); sv = np.linalg.svd(Green(jn, hs=None).m)[1]
    print(f'{a:5.2f} {x1:8.1e} {sup(D(D(h))):8.3f} {sup(scal(jn)):10.1e} {sup(scal(add(j, a*(cl[0]*vs[0]+cl[1]*vs[1])))):14.2e} {sv[0]:22.4f} {sv[1]:12.3e} {sv[1]/a**2:16.4f}   support {sup(h[abs(x) > 1.02]):.0e}'); rat.append((sup(scal(jn)), sv[1]/a**2, sup(h[abs(x) > 1.02])))
check('Proposition 6.5: R = 0 again after the deformation, support in B', max(r[0] for r in rat) < 1e-7 and max(r[2] for r in rat) < 1e-12)
check('Proposition 6.5: the kernel is 0; the smallest singular value is proportional to a^2', min(r[1] for r in rat) > .002 and np.ptp([r[1] for r in rat]) < 2e-4)
finish()
