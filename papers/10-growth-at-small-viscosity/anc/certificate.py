"""Certified lower bounds for the growth rate of waves on the layer B = erf.

What is proved.  Let Gamma(kappa) be the growth rate per wave number of the
linearised Euler equation at the profile B(Y) = erf(Y), and
    K  = -B''/B = 2 Y B'/B,
    Kr = K B^2/(B^2 + gamma^2),     Ki = K gamma B/(B^2 + gamma^2).
For f even in H^1 and g odd in H^2, both real, put
    rho = g'' - (kappa^2 - Kr) g + Ki f,
    F   = int_0^oo f'^2 + (kappa^2 - Kr) f^2 + 2 Ki f g
                   - g'^2 - (kappa^2 - Kr) g^2 + rho^2/kappa^2  dY.
Criterion (a lemma of the paper):  F < 0  implies  Gamma(kappa) > gamma.

The program does this for kappa_j = 0.02 + 6e-5 j, j = 0, ..., 12116:
  1. In floating point it chooses a number gamma_j = n_j/10^8 and test functions
     f, g.  Any choice is allowed in the criterion, so nothing has to be proved
     about this step.
  2. In ball arithmetic (library arb, through python-flint) it encloses F and
     checks that the enclosure is negative.
  3. Since Gamma decreases (a theorem of the paper), with kappa_{-1} = 0 and
     q = kappa_m,
        (1/q) int_0^q kappa Gamma(kappa) d kappa
            >= (1/(2q)) sum_{j<=m} gamma_j (kappa_j^2 - kappa_{j-1}^2).
     The right side is computed in exact rational arithmetic.

The test functions are polynomials of degree 7 on the intervals between the
nodes, with equal values and derivatives up to order 3 at the nodes, and
multiples of exp(-kappa Y) for Y >= 6.

Usage:  python certificate.py [number of processes]
Output: points.json (the integers n_j), and the text stored in certificate.log
"""
import json
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

import flint
import numpy as np
from flint import acb, acb_poly, arb, ctx, fmpq
from scipy.special import erf

ctx.prec = 64

NODES = [0, .05, .1, .15, .2, .25, .3, .35, .4, .5, .6, .7, .8, .9, 1., 1.2,
         1.4, 1.6, 1.8, 2., 2.3, 2.6, 3., 3.5, 4., 5., 6.]
Y_MAX = 6.0
COUNT = 12117                 # number of points kappa_j
BLOCK = 303                   # points per task


def kappa(j):
    """kappa_j as a pair (numerator, denominator)"""
    return 20000 + 60*j, 10**6


# ---------------------------------------------------------------------------
# 1. Floating point: choice of gamma_j and of the test functions
# ---------------------------------------------------------------------------
STEP = 0.0025
N_STEPS = int(round(Y_MAX/STEP))
C = 2/np.sqrt(np.pi)
_y = np.linspace(Y_MAX, 0, 2*N_STEPS + 1)
_B = erf(_y)
_B2 = -2*_y*C*np.exp(-_y**2)
NODE_STEP = [int(round((Y_MAX - y)/STEP)) for y in NODES]


def shoot(k, g, keep=False):
    """Runge-Kutta from Y = 6 to 0 for psi'' = (k^2 + B''/(B - i g)) psi with
    psi = 1, psi' = -k at Y = 6.  Returns Re(psi'(0) conj psi(0))/|psi(0)|^2,
    which changes its sign at g = Gamma(k), or the values at the nodes."""
    p = np.ones_like(k) + 0j
    d = -k + 0j
    k2 = k*k
    out = {0: (p, d)}
    h = -STEP
    for i in range(N_STEPS):
        a, b, c = (k2 + _B2[2*i + m]/(_B[2*i + m] - 1j*g) for m in range(3))
        k1p, k1d = d, a*p
        k2p, k2d = d + h/2*k1d, b*(p + h/2*k1p)
        k3p, k3d = d + h/2*k2d, b*(p + h/2*k2p)
        k4p, k4d = d + h*k3d, c*(p + h*k3p)
        p = p + h/6*(k1p + 2*k2p + 2*k3p + k4p)
        d = d + h/6*(k1d + 2*k2d + 2*k3d + k4d)
        if keep and i + 1 in NODE_STEP:
            out[i + 1] = (p, d)
    return out if keep else (d*np.conj(p)).real/abs(p)**2


def gamma_float(k):
    """floating-point value of Gamma(k): bisection, then the secant method"""
    lo = np.full_like(k, 1e-3)
    hi = np.full_like(k, 1.01)
    for _ in range(12):
        m = (lo + hi)/2
        s = shoot(k, m) > 0
        lo = np.where(s, m, lo)
        hi = np.where(s, hi, m)
    x0, x1 = lo, hi
    f0, f1 = shoot(k, x0), shoot(k, x1)
    for _ in range(6):
        with np.errstate(all='ignore'):
            x2 = np.where(abs(f1 - f0) > 1e-15, x1 - f1*(x1 - x0)/(f1 - f0), x1)
        x0, f0, x1, f1 = x1, f1, x2, shoot(k, x2)
    return x1


def node_data(k, g):
    """values and three derivatives of f + i g at the nodes, f(0) = 1"""
    o = shoot(k, g, True)
    p0 = o[N_STEPS][0]
    data = []
    for y, i in zip(NODES, NODE_STEP):
        p, d = o[i][0]/p0, o[i][1]/p0
        B = erf(y)
        B1 = C*np.exp(-y*y)
        B2 = -2*y*B1
        B3 = (4*y*y - 2)*B1
        b = B - 1j*g
        W = B2/b
        W1 = B3/b - B2*B1/b**2
        data.append((p, d, (k*k + W)*p, W1*p + (k*k + W)*d))
    return data


# ---------------------------------------------------------------------------
# 2. Ball arithmetic: enclosure of F
# ---------------------------------------------------------------------------
def exact(x):
    """a double is a dyadic number, so this conversion is exact"""
    return arb(float(x))


def hermite(u, v, h):
    """The polynomial of degree 7 in t with the derivatives u[0..3] at t = 0 and
    v[0..3] at t = h.  It is c(t) + t^4 e(t - h), where e is the Taylor
    polynomial of (v - c) t^-4 at t = h."""
    c = [u[0], u[1], u[2]/2, u[3]/6]
    r = [v[0] - (c[0] + h*(c[1] + h*(c[2] + h*c[3]))),
         v[1] - (c[1] + h*(2*c[2] + 3*h*c[3])),
         v[2] - (2*c[2] + 6*h*c[3]),
         v[3] - 6*c[3]]
    r = [r[0], r[1], r[2]/2, r[3]/6]
    w = [1/h**4, -4/h**5, 10/h**6, -20/h**7]      # Taylor coefficients of t^-4
    e = [sum(r[i]*w[m - i] for i in range(m + 1)) for m in range(4)]
    s = acb_poly([-h, 1])
    tail = acb_poly([e[3]])
    for m in (2, 1, 0):
        tail = acb_poly([e[m]]) + s*tail
    return acb_poly(c) + acb_poly([0, 0, 0, 0, 1])*tail


TWO_OVER_SQRT_PI = 2/arb.pi().sqrt()


def functional(kq, gq, data):
    """enclosure of F; kq, gq rational, data = values at the nodes (doubles)"""
    k = arb(kq)
    mu = k*k
    g = arb(gq)
    g2 = g*g
    total = acb(0)
    last = len(NODES) - 2
    for j in range(last + 1):
        y0, y1 = exact(NODES[j]), exact(NODES[j + 1])
        h = y1 - y0                               # exact for these nodes
        f0 = [exact(z.real) for z in data[j]]
        f1 = [exact(z.real) for z in data[j + 1]]
        g0 = [exact(z.imag) for z in data[j]]
        g1 = [exact(z.imag) for z in data[j + 1]]
        if j == last:                             # continue as exp(-kappa Y)
            f1 = [f1[0], -k*f1[0], mu*f1[0], -k*mu*f1[0]]
            g1 = [g1[0], -k*g1[0], mu*g1[0], -k*mu*g1[0]]
        if j == 0:
            g0[0] = arb(0)                        # g is odd: g(0) = 0
        pf, pg = hermite(f0, f1, h), hermite(g0, g1, h)
        df, dg = pf.derivative(), pg.derivative()
        ddg = dg.derivative()

        def integrand(z, _):
            y = z + y0
            B = y.erf()
            r = 2*y*TWO_OVER_SQRT_PI*(-y*y).exp()/(B*B + g2)
            Kr, Ki = r*B, r*g
            m = mu - Kr
            F_, G_, dF, dG = pf(z), pg(z), df(z), dg(z)
            rho = ddg(z) - m*G_ + Ki*F_
            return (dF*dF - dG*dG + m*(F_*F_ - G_*G_) + 2*Ki*F_*G_
                    + rho*rho/mu)

        total += acb.integral(integrand, acb(0), acb(h),
                              abs_tol=arb(2)**-44, rel_tol=arb(2)**-40)
    # Y >= 6: f = a exp(-kappa (Y-6)), g = b exp(-kappa (Y-6)).
    # The terms without Kr, Ki give kappa (a^2 - b^2).  As 0 <= Kr, Ki <= K,
    # the others are at most s^2 int K + s^2 sup K int K / kappa^2, s = |a|+|b|,
    # with int_6^oo K <= I and sup_[6,oo) K <= 12 I.
    a, b = exact(data[-1][0].real), exact(data[-1][0].imag)
    s = abs(a) + abs(b)
    I = TWO_OVER_SQRT_PI*(-arb(36)).exp()/arb(6).erf()
    err = s*s*I + s*s*12*I*I/mu
    return total.real + k*(a*a - b*b) + arb(0, 1)*err.upper()


def certified(kq, gq, data):
    """True only if the whole enclosure of F is negative"""
    return bool(functional(kq, gq, data) < 0)


# ---------------------------------------------------------------------------
# 3. All points, and the exact sum
# ---------------------------------------------------------------------------
def task(c):
    js = range(c*BLOCK, min(COUNT, (c + 1)*BLOCK))
    k = np.array([kappa(j)[0]/kappa(j)[1] for j in js])
    g = gamma_float(k)
    data = node_data(k, g)
    out = []
    for i, j in enumerate(js):
        here = [tuple(z[i] for z in s) for s in data]
        for margin in (3e-6, 1e-5, 3e-5):
            n = int(np.floor((g[i] - margin)*10**8))
            ok = certified(fmpq(*kappa(j)), fmpq(n, 10**8), here)
            if ok:
                break
        out.append((n, ok))
    return out


def self_test():
    """six values of kappa; claims gamma < Gamma that are true by a small
    margin, and claims that are false by a small margin"""
    k = np.array([.02, .1, .3, .5, .747, .95])
    g = gamma_float(k)
    data = node_data(k, g)
    good = bad = 0
    for i in range(len(k)):
        here = [tuple(z[i] for z in s) for s in data]
        kq = fmpq(int(round(k[i]*10**6)), 10**6)
        for margin in (1e-5, 3e-6):
            gq = fmpq(int(np.floor((g[i] - margin)*10**8)), 10**8)
            good += certified(kq, gq, here)
        for margin in (1e-5, 3e-6):
            gq = fmpq(int(np.ceil((g[i] + margin)*10**8)), 10**8)
            bad += certified(kq, gq, here)
    print('self-test: %d of 12 true claims certified, %d of 12 false claims'
          ' certified' % (good, bad))
    assert good == 12 and bad == 0


def best_mean(ns):
    """largest lower bound for (1/q) int_0^q G over q = kappa_m, and this q"""
    total = before = Fraction(0)
    best = (Fraction(0), None)
    for j, n in enumerate(ns):
        k = Fraction(*kappa(j))
        total += Fraction(n, 10**8)*(k*k - before*before)/2
        before = k
        best = max(best, (total/k, k))
    return best


if __name__ == '__main__':
    start = time.time()
    processes = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    print('python-flint %s, precision %d bits' % (flint.__version__, ctx.prec))
    self_test()
    with Pool(processes) as pool:
        result = sum(pool.map(task, range((COUNT + BLOCK - 1)//BLOCK),
                              chunksize=1), [])
    assert len(result) == COUNT
    failed = [j for j, r in enumerate(result) if not r[1]]
    print('points: %d, not certified: %d' % (COUNT, len(failed)))
    assert not failed
    ns = [r[0] for r in result]
    with open('points.json', 'w') as f:
        json.dump({'kappa_j': '(20000 + 60 j)/10^6', 'gamma_j': 'n[j]/10^8',
                   'n': ns}, f)
    mean, q = best_mean(ns)
    print('q = %s, lower bound for the mean of G on [0, q]: %.9f'
          % (q, float(mean)))
    print('mean > 0.1658: %s' % (mean > Fraction(1658, 10000)))
    print('1/mean^2 < 36.38: %s, 1/mean^2 < 36.4: %s'
          % (1/mean**2 < Fraction(3638, 100), 1/mean**2 < Fraction(364, 10)))
    print('time: %.0f s with %d processes' % (time.time() - start, processes))
