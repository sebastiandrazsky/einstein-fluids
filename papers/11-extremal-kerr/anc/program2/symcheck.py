"""Exact (sympy) checks.  (A) the metric of CONDITIONS.md, Section 1, written in (t,l=ln|x|,c,phi) is the form stated at the top of geom.h, for arbitrary functions;
(B) its components in the two charts of the sphere are the ones programmed in metricjets; (C) the formulas of base1 (repeated literally) are the metric induced by the
embedding into Kerr (mass M, parameter a), and the metric (A) restricted to |x|=const with these six functions is this induced metric.  So the metrics agree at both surfaces."""
import sympy as sp
ok = True

def say(n, e):
    global ok
    z = sp.simplify(sp.expand(e)) == 0
    ok = ok and z
    print(n, 'identical' if z else 'DIFFERENT', flush=True)
# (A)
A, Bm, Bp, C, D, Ep, F, G, Hm, Hp, sg, c = sp.symbols('A Bm Bp C D Ep F G Hm Hp sg c')
dt, dl, dc, dp = sp.symbols('dt dl dc dp')
ds = 2 * sg * dl
s, q = (sg * (1 - c), sg * c)
w1 = ((1 - c) * ds - sg * dc) / 2
w2 = (c * ds + sg * dc) / 2
w3 = s * dp
v = 1 / sg
D_ = v * D
F_ = v * (F - D_)
G_ = v * (G - D_)
E_ = v * Ep - q * (F_ - 2 * G_)
B1, B2 = (v * (Bp + Bm) / 2, v * (Bp - Bm) / 2)
H_, I_ = (v ** 2 * (Hp + Hm) / 2, v ** 2 * (Hp - Hm) / 2)
g1 = A * dt ** 2 + 2 * dt * (B1 * w1 + B2 * w2 + v * C * w3) + D_ * (w1 ** 2 / s + s * dp ** 2) + E_ * w2 ** 2 / q + F_ * w1 ** 2 + 2 * G_ * w1 * w2 + 2 * H_ * w1 * w3 + 2 * I_ * w2 * w3
om = (1 - c) * dp
b = (Bp + (1 - 2 * c) * Bm) / 2
Q = (Hp + (1 - 2 * c) * Hm) / 2
P = (Ep - D + sg * (G - F)) / 2
gl = c * (Ep - D) + sg * ((1 - 2 * c) * F + 2 * c * G)
form = lambda dc, sph, dco2, om: A * dt ** 2 + 2 * b * dt * dl - Bm * dt * dc + 2 * C * dt * om + gl * dl ** 2 + 2 * P * dl * dc + 2 * Q * dl * om + D * sph + (Ep - D) * dco2 - Hm * dc * om
say('(A) metric in (t,l,c,phi)', g1 - form(dc, dc ** 2 / (4 * c * (1 - c)) + (1 - c) * dp ** 2, dc ** 2 / (4 * c), om))
# (B) chart 0: y2=phi,y3=mu ; chart 1: y2=eta,y3=xi
mu, xi, et, d2, d3 = sp.symbols('mu xi eta d2 d3', real=True)
S2 = 1 - mu ** 2
W = lambda g00, g01, g02, g03, g11, g12, g13, g22, g23, g33: g00 * dt ** 2 + 2 * g01 * dt * dl + 2 * g02 * dt * d2 + 2 * g03 * dt * d3 + g11 * dl ** 2 + 2 * g12 * dl * d2 + 2 * g13 * dl * d3 + g22 * d2 ** 2 + 2 * g23 * d2 * d3 + g33 * d3 ** 2
say('(B) chart 0', (form(2 * mu * d3, d3 ** 2 / S2 + S2 * d2 ** 2, d3 ** 2, S2 * d2) - W(A, b, S2 * C, -mu * Bm, gl, S2 * Q, 2 * mu * P, S2 * D, -mu * S2 * Hm, Ep + mu ** 2 / S2 * D)).subs(c, mu ** 2))
cc = 1 - xi ** 2 - et ** 2
r = xi * d3 + et * d2
say('(B) chart 1', (form(-2 * r, d2 ** 2 + d3 ** 2 + r ** 2 / c, r ** 2 / c, xi * d2 - et * d3) - W(A, b, et * Bm + xi * C, xi * Bm - et * C, gl, xi * Q - 2 * et * P, -2 * xi * P - et * Q, D + et * (et * Ep / c) + 2 * et * xi * Hm, et * (xi * Ep / c) + xi * xi * Hm - et * et * Hm, D + xi * xi * Ep / c - 2 * et * xi * Hm)).subs(c, cc))
# (C)
R, Rt, Rq, Vt, Vq, m, mt, mq, Ft, Fq, a, M, z, S = sp.symbols('R Rt Rq Vt Vq m mt mq Ft Fq a M z S')
Q = z ** 2
S2 = 1 - Q
red = lambda e: sp.rem(sp.expand(sp.numer(sp.together(e))), S ** 2 - S2, S)
QS = Q * S2
mm = m * m
Y = 1 - 2 * Q * m - QS * mm
Z = 1 + S2 * m - 2 * Q * m + 2 * QS * mq
ze = m + 2 * Q * mq + Q * mm
s2Y = S2 * Y
R2 = a * a + R * R
Sg = R2 - a * a * s2Y
w = 2 * M * R / Sg
Bb = R2 + a * a * w * s2Y
gvv = w - 1
k1 = -a * w * Y
k2 = -a * Y
k3 = Y * Bb
bA = gvv * Vt ** 2 + 2 * Vt * Rt + S2 * (2 * k1 * Vt * Ft + 2 * k2 * Rt * Ft + k3 * Ft ** 2 + Sg * Q * mt ** 2 / Y)
bC = k1 * Vt + k2 * Rt + k3 * Ft
BB = -2 * (gvv * Vt * Vq + Vt * Rq + Rt * Vq + S2 * (k1 * (Vt * Fq + Ft * Vq) + k2 * (Rt * Fq + Ft * Rq) + k3 * Ft * Fq)) - Sg * Z * mt / Y
LL = -2 * (k1 * Vq + k2 * Rq + k3 * Fq)
brk = 4 * (gvv * Vq ** 2 + 2 * Vq * Rq + S2 * (2 * k1 * Vq * Fq + 2 * k2 * Rq * Fq + k3 * Fq ** 2))
X = R2 * ze * (Z + Y) / Y - a * a * Z ** 2 - a * a * w * Y ** 2
EE = k3 + X + Q * brk
# coordinates v,r,cos th_K,phi_K; qh=dc/dtheta
u = z * (1 + S2 * m)
s2 = 1 - u ** 2
Sig = R * R + a * a * u * u
Wk = 2 * M * R / Sig
g = sp.Matrix([[Wk - 1, 1, 0, -a * Wk * s2], [1, 0, 0, -a * s2], [0, 0, Sig / s2, 0], [-a * Wk * s2, -a * s2, 0, s2 * (R * R + a * a + a * a * Wk * s2)]])
qh = -2 * z * S
uh = -S * (1 + S2 * m) + z * (-m + S2 * mq) * qh
T = [sp.Matrix([Vt, Rt, z * S2 * mt, Ft]), sp.Matrix([Vq * qh, Rq * qh, uh, Fq * qh]), sp.Matrix([0, 0, 0, 1 / S])]
ip = lambda i, j: (T[i].T * g * T[j])[0]
o = red(s2 - S2 * Y) == 0
ok = ok and o
print('(C) sin^2 th_K=sin^2 th Y', 'identical' if o else 'DIFFERENT')
# (A) at dl=0 in the frame d_t, d_theta (dc=qh), d_phi/S (om=S): A; -Bm qh/2; C S; D+(E'-D)S^2; -Hm qh S/2; D
h = {(0, 0): bA, (0, 1): -BB * qh / 2, (0, 2): bC * S, (1, 1): k3 + (EE - k3) * S ** 2, (1, 2): -LL * qh * S / 2, (2, 2): k3}
for (i, j), e in h.items():
    z0 = red(e - ip(i, j)) == 0
    ok = ok and z0
    print('(C) h', i, j, 'identical' if z0 else 'DIFFERENT', flush=True)
print('symcheck', 'PASSED' if ok else 'FAILED')
raise SystemExit(0 if ok else 1)
