"""export.py FILE out.txt
Exact conversion (Python fractions) of a data file (../CONDITIONS.md, Section 2) into monomial coefficients.
All floating point numbers of the solution are read as the dyadic rationals which they are.  Every coefficient is written as a ball
(midpoint, radius) in hexadecimal doubles with an exactly checked radius.  The only irrational number is rb=sqrt(b0); it is enclosed.
Own derivation: polynomials in (t,u,c), t=tau, u=(|x|-rb)/(1-rb), c=z^2/|x|^2."""
import sys, os, json, math
from fractions import Fraction as Fr
# names here and in the data files
CON = (('taub', 'tau_b'), ('vs', 'v_star'), ('ra', 'r_a'), ('rc', 'r_c'), ('vc', 'v_c'), ('v1', 'v_1'))
# data file -> dictionary of integers, doubles and the list X

def read(fn):
    z = json.load(open(fn))
    h = float.fromhex
    d = {k: int(v) for k, v in z['degrees'].items()}
    d.update({k: h(v) for k, v in z['parameters'].items()})
    d['X'] = [h(x) for x in z['X']]
    d['constants'] = z['constants']
    return d
# constants of a data file as strings; "x m" means x times the (exact) mass m

def consts(fn):
    c = json.load(open(fn))['constants']
    return {a: c[b] + ('' if a == 'taub' else ' m') for a, b in CON}
# numbers of cells in tau, u and p of the mode signal

def cells(fn):
    return [str(x) for x in json.load(open(fn))['settings']['program2']['signal_cells']]
# writes a (changed) object as a data file; used by the tests with falsified data

def dump(d, fn):
    json.dump(dict(degrees={k: int(d[k]) for k in ('nr', 'nc', 'nt', 'nqo', 'nqi', 'nte', 'ntw', 'nqs', 'tri')}, parameters={k: float(d[k]).hex() for k in ('a', 'm', 'R0', 'R1', 'r0', 'r1', 'b0', 'Ascale')}, constants=d['constants'], X=[float(x).hex() for x in d['X']]), open(fn, 'w'))

def ball(x):
    m = float(x)
    d = abs(x - Fr(m))
    if d == 0:
        return (m, 0.0)
    r = float(d)
    while Fr(r) < d:
        r = math.nextafter(r, math.inf)
    return (m, r)

def ball2(lo, hi):
    m = float((lo + hi) / 2)
    d = max(hi - Fr(m), Fr(m) - lo)
    r = float(d)
    while Fr(r) < d:
        r = math.nextafter(r, math.inf)
    assert Fr(m) - Fr(r) <= lo and hi <= Fr(m) + Fr(r)
    return (m, r)
# exact enclosure of sqrt of a rational

def sqrtball(x):
    N = 1 << 120
    k = math.isqrt(x.numerator * N * N // x.denominator)
    lo, hi = (Fr(k, N), Fr(k + 1, N))
    assert lo * lo <= x <= hi * hi
    return (lo, hi)

def pm(a, b):
    o = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                o[i + j] += x * y
    return o
# polynomials in X=2x-1 by a three term recurrence

def rec(n, f):
    X = [Fr(-1), Fr(2)]
    p = [[Fr(1)], X[:]]
    for k in range(1, n):
        u = pm(X, p[k])
        q = p[k - 1] + [Fr(0)] * (len(u) - len(p[k - 1]))
        p.append([f(k, x, y) for x, y in zip(u, q)])
    return p[:n]
leg = lambda n: rec(n, lambda k, x, y: (Fr(2 * k + 1) * x - k * y) / (k + 1))
cheb = lambda n: rec(n, lambda k, x, y: 2 * x - y)
# polynomial in (t,u,c) as a dictionary

class P3:

    def __init__(s, d=None):
        s.d = dict(d) if d else {}

    def add(s, o, w=Fr(1)):
        for k, v in o.d.items():
            s.d[k] = s.d.get(k, Fr(0)) + w * v
        return s

    def mul(s, o):
        r = P3()
        for (a, b, c), v in s.d.items():
            for (e, f, g), w in o.d.items():
                k = (a + e, b + f, c + g)
                r.d[k] = r.d.get(k, Fr(0)) + v * w
        return r

    def diff(s, ax):
        r = P3()
        for k, v in s.d.items():
            if k[ax]:
                l = list(k)
                l[ax] -= 1
                r.d[tuple(l)] = v * k[ax]
        return r
    # coefficients in the powers of (t-h,u-h,c-h), exact

    def about(s, h):
        d = s.d
        for ax in range(3):
            e = {}
            for k, v in d.items():
                for j in range(k[ax] + 1):
                    l = k[:ax] + (j,) + k[ax + 1:]
                    e[l] = e.get(l, Fr(0)) + v * math.comb(k[ax], j) * h ** (k[ax] - j)
            d = e
        return P3(d)
    # u -> x

    def at_u(s, x):
        r = P3()
        for (a, b, c), v in s.d.items():
            k = (a, 0, c)
            r.d[k] = r.d.get(k, Fr(0)) + v * Fr(x) ** b
        return r

    def ev(s, t, x, q):
        return sum((v * t ** a * x ** b * q ** c for (a, b, c), v in s.d.items()))
# A,Bm,C,D,E',Hm : tangential components, they carry the factor 4u(1-u) and the boundary values
TANG = (0, 1, 3, 4, 5, 8)

class Sol:
    """comp[k], k=A,Bm,Bp,C,D,E',F,G,Hm,Hp: polynomial parts; side[0]=outer, side[1]=inner: a,M,emb[R,V,m,Phi],nuS,omS; nu,om"""

    def __init__(self, fn):
        d = read(fn)
        self.d = d
        self.fn = fn
        F = lambda x: Fr(float(x))
        nr, nc, nt, nqo, nqi, nte, ntw, nqs = [int(d[k]) for k in ('nr', 'nc', 'nt', 'nqo', 'nqi', 'nte', 'ntw', 'nqs')]
        self.a, self.m, R0, R1, r0, r1, self.b0, As = [F(d[k]) for k in ('a', 'm', 'R0', 'R1', 'r0', 'r1', 'b0', 'Ascale')]
        self.R = (R0, R1, r0, r1)
        ij = [(i, j) for j in range(nc + 1) for i in range(nr + 1) if not d['tri'] or i * (nc + 1) + j * max(nr, 1) <= max(nr, 1) * (nc + 1)]
        nb = len(ij)
        X = [F(x) for x in d['X']]
        pos = [0]
        self.deg = dict(nr=nr, nc=nc, nt=nt, nqo=nqo, nqi=nqi, nte=nte, ntw=ntw, nqs=nqs, nb=nb, nx=len(X))

        def take(k):
            r = X[pos[0]:pos[0] + k]
            pos[0] += k
            return r
        L = leg(max(nr + 1, nc + 1, nqo, nqi, nqs))
        T = cheb(max(nt, nte, ntw, 1))
        one = [Fr(1)]
        r = [R0, R1 - R0]
        r2 = pm(r, r)
        LL = [P3({(0, i, j): x * y for i, x in enumerate(L[a]) for j, y in enumerate(L[b]) if x * y}) for a, b in ij]
        bub = P3({(0, 1, 0): Fr(4), (0, 2, 0): Fr(-4)})
        # w(t) sum c_n T_n

        def tser(c, w):
            o = [Fr(0)] * max((len(T[k]) for k in range(len(c))))
            for k, x in enumerate(c):
                for i, y in enumerate(T[k]):
                    o[i] += x * y
            return pm(o, w)
        self.comp = []
        for k in range(10):
            c = take(nb * nt)
            w = [As * x for x in r] if k == 0 else r if k < 4 else r2
            p = P3()
            for b in range(nb):
                p.add(P3({(i, 0, 0): v for i, v in enumerate(tser(c[b * nt:(b + 1) * nt], w))}).mul(LL[b]))
            self.comp.append(p.mul(bub) if k in TANG else p)
        self.side = []
        for nq, A, B, a, M in ((nqo, R0, R1, self.a, Fr(1)), (nqi, r0, r1, Fr(0), self.m)):
            emb = []
            for f in range(4):
                p = P3()
                w = [Fr(0), Fr(4), Fr(-4)] if f == 0 else one
                for l in range(nq):
                    p.add(P3({(i, 0, j): v * y for i, v in enumerate(tser(take(nte), w)) for j, y in enumerate(L[l])}))
                if f == 0:
                    p.add(P3({(0, 0, 0): A, (1, 0, 0): B - A}))
                emb.append(p)
            self.side.append(dict(a=a, M=M, emb=emb))
        # sum over spatial basis functions, with time dependence

        def cur(n):
            return take(n * ntw)
        self.nu = P3()
        for b, x in enumerate(take(nb)):
            self.nu.add(LL[b], x)
        self.om = P3()
        c = cur(nb)
        for b in range(nb):
            if ntw:
                self.om.add(P3({(i, 0, 0): v for i, v in enumerate(tser(c[b * ntw:(b + 1) * ntw], one))}).mul(LL[b]))
        for S in self.side:
            S['nuS'] = P3()
            S['omS'] = P3()
            for l, x in enumerate(take(nqs)):
                S['nuS'].add(P3({(0, 0, j): x * y for j, y in enumerate(L[l])}))
            c = cur(nqs)
            for l in range(nqs):
                if ntw:
                    S['omS'].add(P3({(i, 0, j): v * y for i, v in enumerate(tser(c[l * ntw:(l + 1) * ntw], one)) for j, y in enumerate(L[l])}))
        assert pos[0] == len(X)

def constants(sol, over):
    c = consts(sol.fn)
    assert set(over) <= set(c)
    c.update(over)
    f = lambda s: Fr(s.split()[0]) * (sol.m if s.split()[1:] == ['m'] else 1)
    return {k: f(v) for k, v in c.items()}

def write(sol, out, over={}):
    L = ['center ' + 0.5.hex()]
    pb = lambda b: '%s %s' % tuple((float(x).hex() for x in b))
    w = sqrtball(sol.b0)
    L.append(pb(ball2(*w)))

    def put(p, name):
        d = {k: v for k, v in p.about(Fr(1, 2)).d.items() if v}
        n = [max([k[i] for k in d], default=0) + 1 for i in range(3)]
        L.append(f'{name} {n[0]} {n[1]} {n[2]}')
        for a in range(n[0]):
            for b in range(n[1]):
                L.append(' '.join((pb(ball(d.get((a, b, c), Fr(0)))) for c in range(n[2]))))
    for k in range(10):
        put(sol.comp[k], f'comp{k}')
    put(sol.nu, 'nu')
    put(sol.om, 'om')
    for i, S in enumerate(sol.side):
        L.append(pb(ball(S['a'])))
        L.append(pb(ball(S['M'])))
        for f in range(4):
            put(S['emb'][f], f'emb{i}{f}')
        put(S['nuS'], f'nuS{i}')
        put(S['omS'], f'omS{i}')
        for k in range(10):
            put(sol.comp[k].at_u(1 - i), f'val{i}{k}')
            put(sol.comp[k].diff(1).at_u(1 - i), f'du{i}{k}')
    c = constants(sol, over)
    assert Fr(float(c['taub'])) == c['taub']
    L.append(float(c['taub']).hex())
    L += [pb(ball(c[k])) for k in ('vs', 'ra', 'rc', 'vc', 'v1')]
    open(out, 'w').write('\n'.join(L) + '\n')
if __name__ == '__main__':
    s = Sol(sys.argv[1])
    write(s, sys.argv[2])
    print('a =', s.a, 'm =', s.m, '=', float(s.m), 'b0 =', float(s.b0), 'R0,R1,r0,r1 =', *[float(x) for x in s.R], s.deg)
