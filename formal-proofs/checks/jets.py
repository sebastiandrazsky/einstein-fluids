"""Truncated Taylor series in 4 variables: derivatives of composite expressions without difference quotients."""
import numpy as np, itertools, math
class Alg:
    def __init__(s, order, nv=4):
        s.o, s.nv = order, nv
        s.mon = [m for m in itertools.product(range(order+1), repeat=nv) if sum(m) <= order]
        s.mon.sort(key=lambda m: (sum(m), m)); s.ix = {m: i for i, m in enumerate(s.mon)}; s.M = len(s.mon)
        a, b, c = [], [], []
        for i, m in enumerate(s.mon):
            for j, n in enumerate(s.mon):
                k = tuple(x+y for x, y in zip(m, n))
                if k in s.ix: a.append(i); b.append(j); c.append(s.ix[k])
        s.P = np.zeros((s.M, len(a))); s.P[c, np.arange(len(a))] = 1; s.a, s.b = np.array(a), np.array(b)
        s.dt = []
        for v in range(nv):
            D = np.zeros((s.M, s.M))
            for i, m in enumerate(s.mon):
                if m[v] > 0:
                    n = list(m); n[v] -= 1; D[s.ix[tuple(n)], i] = m[v]
            s.dt.append(D)
class T:
    """coefficient array c[..., M]"""
    __array_priority__ = 100
    def __init__(s, A, c): s.A, s.c = A, c
    @staticmethod
    def const(A, v):
        v = np.asarray(v); c = np.zeros(v.shape+(A.M,), dtype=v.dtype if v.dtype.kind == 'c' else float); c[..., 0] = v; return T(A, c)
    @staticmethod
    def var(A, x0):
        r = []
        for v in range(A.nv):
            c = np.zeros(A.M); c[0] = x0[v]; m = [0]*A.nv; m[v] = 1; c[A.ix[tuple(m)]] = 1; r.append(T(A, c))
        return r
    def L(s, o): return o if isinstance(o, T) else T.const(s.A, o)
    def __add__(s, o): return T(s.A, s.c+s.L(o).c)
    __radd__ = __add__
    def __neg__(s): return T(s.A, -s.c)
    def __sub__(s, o): return T(s.A, s.c-s.L(o).c)
    def __rsub__(s, o): return T(s.A, s.L(o).c-s.c)
    def __mul__(s, o):
        if not isinstance(o, T): return T(s.A, s.c*np.asarray(o)[..., None])
        return T(s.A, (s.c[..., s.A.a]*o.c[..., s.A.b]) @ s.A.P.T)
    __rmul__ = __mul__
    def comp(s, ders):
        """ders = list f^(k)(value)/k!"""
        h = T(s.A, s.c.copy()); h.c[..., 0] = 0
        r = T.const(s.A, ders[-1])
        for d in ders[-2::-1]: r = r*h + T.const(s.A, d)
        return r
    def exp(s):
        e = np.exp(s.c[..., 0]); return s.comp([e/math.factorial(k) for k in range(s.A.o+1)])
    def pow(s, p):
        v = s.c[..., 0]; r = []; f = 1.
        for k in range(s.A.o+1): r.append(f*v**(p-k)); f = f*(p-k)/(k+1)
        return s.comp(r)
    def inv(s): return s.pow(-1)
    def sqrt(s): return s.pow(.5)
    def log(s):
        v = s.c[..., 0]; return s.comp([np.log(v)]+[(-1)**(k+1)/k/v**k for k in range(1, s.A.o+1)])
    def d(s, v): return T(s.A, s.c @ s.A.dt[v].T)
    def __getitem__(s, i): return T(s.A, s.c[i])
    def sum(s, ax): return T(s.A, s.c.sum(ax))
    @property
    def v(s): return s.c[..., 0]
def stack(l):
    A = next(x.A for x in np.ravel(np.array(l, dtype=object)) if isinstance(x, T))
    def rec(l): return np.stack([rec(x) if isinstance(x, (list, tuple)) else (x.c if isinstance(x, T) else T.const(A, x).c) for x in l])
    return T(A, rec(l))
def tinv(g):
    """inverse of a 4x4 jet matrix by Newton iteration"""
    A = g.A; X = T.const(A, np.linalg.inv(g.v))
    I = T.const(A, np.eye(4))
    for _ in range(A.o+1):
        X = mm(X, I*2 - mm(g, X))
    return X
def mm(a, b): return stack([[sum((a[i, k]*b[k, j] for k in range(1, 4)), a[i, 0]*b[0, j]) for j in range(4)] for i in range(4)])
