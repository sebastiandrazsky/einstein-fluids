"""diagram.py [FILE]: the figure of the paper, a conformal diagram of the axis of rotation, computed from a data file (default data/m030a.json).
Needs numpy, scipy, mpmath, matplotlib and LaTeX.  Ordinary floating point; no proof uses it.  Writes diagram.pdf next to this file.

Every point of the half axis gets two labels, one for its ingoing and one for its outgoing light ray.  Each ray is followed through shell, gap and star; an outgoing ray through the
centre of the star comes from an ingoing one on the other side.  The labels are smooth null coordinates, so light rays have exactly 45 degrees.  Apart from this the two functions are free;
knots.json fixes them such that the picture is legible.  labels.json holds the text.
Metric: exact outside and in the gap; in the shell the averaged metric g of CONDITIONS.md; in the star the limit of constant density."""
import os, sys
import numpy as np
from numpy.polynomial import chebyshev as CH
from scipy.optimize import brentq
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'reference'))
import json, verify_mp as vm, mpmath as mp

FN = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'data', 'm030a.json')
d = vm.read(FN); S = vm.Sol(d); K = {k: float(mp.mpf(x.split('/')[0]) / mp.mpf((x + '/1').split('/')[1])) for k, x in json.load(open(FN))['constants'].items()}
m = d['m']; rb = np.sqrt(d['b0'])
taub = K['tau_b']; vs, ra, rc, vc, v1 = (K[k] * m for k in ('v_star', 'r_a', 'r_c', 'v_c', 'v_1'))

# ---- boundaries at the axis (c=1): r and v as functions of tau
N = 40
nodes = (1 + np.cos(np.pi * (np.arange(N) + .5) / N)) / 2
fit = lambda y: CH.chebfit(2 * nodes - 1, y, N - 1)
def boundary(s):
    e = [S.emb(s, t, 1) for t in map(float, nodes)]
    a, b = fit([float(x[0]) for x in e]), fit([float(x[1]) for x in e])
    return (lambda t: CH.chebval(2 * np.asarray(t) - 1, a)), (lambda t: CH.chebval(2 * np.asarray(t) - 1, b))
Ro, Vo = boundary('o'); Ri, Vi = boundary('i')
# ---- slopes drho/dtau of the two light rays of the axis in the shell
n = 22
g1 = (1 + np.cos(np.pi * (np.arange(n) + .5) / n)) / 2
out, inn = np.zeros((n, n)), np.zeros((n, n))
mp.mp.dps = 50
for i, t in enumerate(g1):
    for j, u in enumerate(g1):
        g = S.metric([mp.mpf(t), mp.mpf(10) ** -9, mp.mpf(0), mp.mpf(rb + (1 - rb) * u)])
        A, B, E = (float(g[p, q]) for p, q in ((0, 0), (0, 3), (3, 3)))
        D = np.sqrt(B * B - A * E); out[i, j], inn[i, j] = (-B + D) / E, (-B - D) / E
V2 = np.linalg.inv(CH.chebvander(2 * g1 - 1, n - 1))
Co, Ci = V2 @ out @ V2.T, V2 @ inn @ V2.T
slope = lambda C, t, p: CH.chebval2d(2 * t - 1, 2 * (p - rb) / (1 - rb) - 1, C)
# ---- star (constant density): r=x a(eta), a=m eta^2/2, eta decreases into the future
F0 = lambda s: s ** 3 / 3 - s * s / 2 + s - np.log(1 + s)
vst = lambda r: vs - 4 * m * (F0(np.sqrt(r / (2 * m))) - F0(1.))
eta = lambda r: np.sqrt(2 * r / m)
rad = lambda e: m * e * e / 2
ea, va, qq = eta(ra), vst(ra), .97
U = lambda v, r: v - 2 * r - 4 * m * np.log(np.abs(r / (2 * m) - 1))
Uo = lambda v, r: v - 2 * (r + 2 * np.log(np.abs(r - 1)) - 2 / (r - 1))
wo0 = Vo(0) - Ro(0); ri0, vi0 = Ri(0), Vi(0)

# ---- two null coordinates, smooth across all boundaries
# a light ray that crosses the gap is described by v (ingoing) or by c=eta+x (outgoing) of the star, continued along its surface v=v*(r) into the past,
# a ray that crosses the outside by v (ingoing) or Uo=v-2r* (outgoing); X_in and X_out are increasing functions of these numbers, with a common tangent where one takes over
def c_of_U(v, r):
    if abs(r - 2 * m) < 1e-9: return eta(2 * m) + 1
    u = U(v, r)
    if r > 2 * m: return eta(brentq(lambda z: U(vst(z), z) - u, 2 * m * (1 + 1e-14), 1e4)) + 1
    return eta(brentq(lambda z: U(vst(z), z) - u, 1e-9, 2 * m * (1 - 1e-14))) + 1
def run(C, t, p, sgn, n=400):
    """light ray in the shell to the past (sgn -1) or future (sgn +1): (side, time) where it leaves the shell, or (None, rho) at tau=0 or 1"""
    h = (-t if sgn < 0 else 1 - t) / n
    if h == 0: return None, p
    for _ in range(n):
        k1 = slope(C, t, p); k2 = slope(C, t + h / 2, p + h / 2 * k1); k3 = slope(C, t + h / 2, p + h / 2 * k2); k4 = slope(C, t + h, p + h * k3)
        q = p + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        if q > 1 + 1e-12 or q < rb - 1e-12:
            e = 1. if q > 1 else rb
            return ('o' if q > 1 else 'i'), t + h * (e - p) / (q - p)
        t, p = t + h, q
    return None, p
D = lambda f, x, h=1e-4: (f(x + h) - f(x)) / h
# ingoing rays that cross S_0 in the shell are described by rho there: dv/drho at the two ends
dvi = D(Vi, 0.) / -slope(Ci, 0., rb); dvo = D(Vo, 0.) / -slope(Ci, 0., 1.)
Uo_of = lambda t: Uo(Vo(t), Ro(t))
Uo_Ui = lambda t: Uo_of(run(Co, t, rb, 1)[1])                   # ray from Sigma_i at the time t, its Uo at Sigma_o
cB = c_of_U(Vi(0.), Ri(0.)); uB = Uo_Ui(0.); sB = D(Uo_Ui, 0.) / D(lambda t: c_of_U(Vi(t), Ri(t)), 0.)
tN = brentq(lambda t: Ro(t) - 1, 0, 1)
k_, z_ = run(Co, tN, 1., -1); cH = c_of_U(Vi(z_), Ri(z_)); k_, z1_ = run(Co, 1., 1., -1); cL = c_of_U(Vi(z1_), Ri(z1_))
print('c: S_0 centre %.4f surface %.4f / %.4f; horizon %.4f, last ray %.4f, r=2m %.4f; cB %.4f uB %.3f' % (ea + qq, ea - 1, ea + 1, cH, cL, eta(2 * m) + 1, cB, uB))
from scipy.interpolate import PchipInterpolator, CubicHermiteSpline
GK = json.load(open(os.path.join(HERE, 'knots.json')))
vc_ = lambda c: vst(rad(c + 1.))
kn = sorted([(float(vc_(c)), -g) for c, g in GK['star']] + [tuple(x) for x in GK['gap']])
Av = PchipInterpolator([x for x, y in kn], [y for x, y in kn])
G = lambda c: -float(Av(vc_(c)))
ZI, ZO = GK['ZI'], GK['ZO']
# ingoing: X_in=Av(v) in the gap, a cubic in rho for the rays through the shell part of S_0, a function of v outside that tends to ZI
gA = GK['XA']; kz = GK['kz']; kA = kz / dvo; v0 = Vo(0.)
Xin_z = CubicHermiteSpline([rb, 1.], [float(Av(Vi(0.))), gA], [float(Av.derivative()(Vi(0.))) * dvi, kz])
Xin_v = lambda v: gA + (ZI - gA) * (1 - 1 / (1 + kA * (v - v0) / (ZI - gA) / GK['pI']) ** GK['pI'])
# outgoing: X_out=G(c) for c<=cB, before it a function of Uo that tends to ZO
gB = G(cB); kB = -D(G, cB) / sB
Xout_u = lambda u: gB + (ZO - gB) * (1 - 1 / (1 + kB * (uB - u) / (ZO - gB) / GK['pO']) ** GK['pO'])
Xout_c = lambda c: G(c)
in_star = lambda e, x: -G(e - x)
def in_gap(v):
    if v <= Vi(0.): return float(Av(v))
    return in_shell(brentq(lambda t: Vi(t) - v, 0, 1), rb)
def in_shell(t, p):
    k, z = run(Ci, t, p, -1) if t > 0 else (None, p)
    if k == 'o': return Xin_v(Vo(z))
    return float(Xin_z(z))
in_out = lambda v: Xin_v(v)
out_star = lambda e, x: Xout_c(e + x)
def out_gap(v, r): return Xout_c(c_of_U(v, r))
def out_shell(t, p):
    k, z = run(Co, t, p, -1) if t > 0 else (None, p)
    if k == 'i': return out_gap(Vi(z), Ri(z))
    return Xout_u(Uo_of(run(Co, 0., z, 1)[1]) if z < 1 - 1e-12 else Uo_of(0.))
def out_out(v, r):
    if abs(r - 1) < 1e-9: return out_shell(tN, 1.)
    u = Uo(v, r)
    if r > 1:
        if u <= uB: return Xout_u(u)
        return out_shell(brentq(lambda t: Uo_of(t) - u, 0, tN - 1e-12), 1.)
    f = lambda t: Uo_of(t) - u
    return out_shell(brentq(f, tN + 1e-9, 1), 1.) if f(1) > 0 else out_shell(1., 1.)
pt = {'star': lambda e, x: (out_star(e, x), in_star(e, x)), 'gap': lambda v, r: (out_gap(v, r), in_gap(v)),
      'shell': lambda t, p: (out_shell(t, p), in_shell(t, p)), 'out': lambda v, r: (out_out(v, r), in_out(v))}
def curve(kind, A, B):
    z = np.array([pt[kind](float(a), float(b)) for a, b in zip(A, B)]); o, i = z[:, 0], z[:, 1]
    return (i + o) / 2, (i - o) / 2
L = lambda a, b, k=60: np.linspace(a, b, k)
hi = lambda r: r - m * m / (2 * (r - m)); ho = lambda r: r - 1 / r
mid = lambda t: .5 * (max(wh(t)) + min(wh(t)))
def wh(t):
    e = [S.emb('i', float(t), c / 8) for c in range(9)]
    return [float(x[1]) - hi(float(x[0])) for x in e]
def level(t, r_out=None):
    """a level of the time function: star, gap and shell"""
    wi = Vi(t) - hi(Ri(t)); rs = brentq(lambda r: wi + hi(r) - vst(r), m * 1.0001, Ri(t)); wb = mid(t)
    W = lambda r: vst(r) - hi(r); es = []
    for x in L(0, 1, 40): es.append(eta(brentq(lambda r: W(r) - wb - x * x * (wi - wb), m * 1.0001, ra)))
    c = [curve('star', es, L(0, 1, 40)), curve('gap', wi + hi(L(rs, Ri(t))), L(rs, Ri(t))), curve('shell', 0 * L(0, 1) + t, L(rb, 1))]
    return np.concatenate([a[0] for a in c]), np.concatenate([a[1] for a in c])
join = lambda *c: (np.concatenate([a[0] for a in c]), np.concatenate([a[1] for a in c]))
far = lambda w, r0: (lambda r: curve('out', w + r, r))(r0 / (1 - L(0, .9995, 120)))

T1 = level(1.)
surf_star = curve('star', eta(np.linspace(ra, .62 * m, 90)), 0 * L(0, 1, 90) + 1)
si = curve('shell', L(0, 1, 90), 0 * L(0, 1, 90) + rb); so = curve('shell', L(0, 1, 120), 0 * L(0, 1, 120) + 1)
# S_b
rd = brentq(lambda r: v1 + (r - 2 * m) * 60 - vst(r), 1.5 * m, 2 * m)
xs = L(1, 0, 40)
q2 = L(rc, 2 * m, 40); q3 = L(2 * m, rd, 40)
e = L(0, 1, 40)
Sb = join(curve('star', 0 * xs + eta(rd), 1 - xs), curve('gap', (v1 + (q3 - 2 * m) * 60)[::-1], q3[::-1]), curve('gap', (v1 + (q2 - 2 * m) * (vc - v1) / (rc - 2 * m))[::-1], q2[::-1]),
          curve('gap', (vc + (Vi(taub) - vc) * e), rc + (Ri(taub) - rc) * e), curve('shell', 0 * e + taub, L(rb, 1, 40)), far(Vo(taub) - Ro(taub), Ro(taub)))
# S_f
tf = .9; T = 4.15
lf = level(tf); rr = L(Ro(tf), 1, 30); w0 = Vo(tf) - ho(Ro(tf)); s = (rr - rr[0]) / (1 - rr[0]); s = s * s * (3 - 2 * s)
Sf = join(lf, curve('out', ho(rr) + w0 + s * (T + 1 - w0), rr), far(T, 1.))
vi_ = Vi(brentq(lambda t: Ri(t) - 2 * m, 0, 1))
seg = lambda a, b: curve('gap', L(a, b, 30), 0 * L(a, b, 30) + 2 * m)
first, second = seg(vs, vc), seg(vc, vi_)
xH = out_shell(tN, 1.); iN = in_out(Vo(tN))
S0 = join(curve('star', ea + qq * (1 - L(0, 1)), L(0, 1)), curve('gap', va + (Vi(0.) - va) * L(0, 1), ra + (Ri(0.) - ra) * L(0, 1)), curve('shell', 0 * L(0, 1), L(rb, 1)), far(wo0, Ro(0.)))
print('tau_N %.4f ; v_i %.3f  r_d/m %.4f' % (tN, vi_, rd / m))

import matplotlib
matplotlib.use('pdf')
import matplotlib.pyplot as plt
plt.rcParams.update({'text.usetex': True, 'text.latex.preamble': r'\usepackage{lmodern}\usepackage{amsmath,amssymb,mathrsfs}', 'font.family': 'serif', 'font.size': 9})
fig, ax = plt.subplots(figsize=(6.1, 4.6)); ax.set_aspect('equal'); ax.axis('off')
k = len(T1[0]); i1, i2 = 40, 100
fill = lambda x, y, c: ax.fill(x, y, color=c, lw=0, zorder=1)
xs_, ys_ = T1[0], T1[1]
P2 = lambda o, i: ((o + i) / 2, (i - o) / 2)
j = np.argmax(surf_star[1] >= ys_[i1]) or len(surf_star[1])
fill(np.r_[S0[0][:60], surf_star[0][:j], xs_[:i1][::-1]], np.r_[S0[1][:60], surf_star[1][:j], ys_[:i1][::-1]], '#d8c7a3')
fill(np.r_[si[0], xs_[i2:], so[0][::-1], S0[0][120:180][::-1]], np.r_[si[1], ys_[i2:], so[1][::-1], S0[1][120:180][::-1]], '#dcdcd9')
ax.plot(surf_star[0][:j], surf_star[1][:j], color='#6b5426', lw=1); ax.plot(*si, color='#444', lw=1); ax.plot(*so, color='#444', lw=1)
ax.plot([0, 0], [S0[1][0], ys_[0]], color='#444', lw=.8, ls=(0, (6, 2)))
ax.plot(xs_, ys_, color='#444', lw=.9, ls=(0, (1, 1.5)))
lo = out_shell(1., 1.); ax.plot(*np.array([P2(lo, in_out(Vo(1.))), P2(lo, ZI)]).T, color='#444', lw=.9, ls=(0, (1, 1.5)))
ax.plot(*np.array([P2(xH, ZI), P2(ZO, ZI)]).T, color='k', lw=1)
ax.plot(*S0, color='#1b7f5c', lw=1.2); ax.plot(*Sb, color='#1b7f5c', lw=1.2); ax.plot(*Sf, color='#1b7f5c', lw=1.2)
ax.plot(*first, color='#c2410c', lw=3, solid_capstyle='butt', zorder=5); ax.plot(*second, color='#c2410c', lw=1.3, zorder=5)
ax.plot(*np.array([P2(xH, iN), P2(xH, ZI)]).T, color='#1d4ed8', lw=3, solid_capstyle='butt', zorder=5)
ax.plot(*np.array([P2(xH, -xH), P2(xH, iN)]).T, color='#1d4ed8', lw=1, ls=(0, (4, 2)), zorder=4)
for x, y, t, o, *to in json.load(open(os.path.join(HERE, 'labels.json'))):
    ax.text(x, y, t, zorder=9, **o)
    if to: ax.plot([to[0][0], to[0][2]], [to[0][1], to[0][3]], color='#555', lw=.5, zorder=8)
fig.savefig(os.path.join(HERE, 'diagram.pdf'), bbox_inches='tight', pad_inches=.03)
