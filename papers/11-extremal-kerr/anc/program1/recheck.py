"""recheck.py FILE [slabs of 64, default 3 17 30 58]: the box test of cert.cpp driven by another program.  The subdivision is done here in exact rational arithmetic (fractions), every centre and half width is checked to be
a double, and the exact volumes of the accepted boxes are added; so the claim 'closed boxes that cover the closed set' does not depend on the driver inside cert.cpp.  Body and both layers."""
import sys
from fractions import Fraction as Q
from certlib import *

def fl(x):
    y = float(x)
    assert Q(y) == x
    return y

def body(L, i, N=64):
    st = [(Q(2 * i + 1, 2 * N), Q(1, 2 * N), Q(2 * a + 1, 16), Q(1, 16), Q(2 * b + 1, 16), Q(1, 16)) for a in range(8) for b in range(8)]
    vol = Q(0)
    n = ev = 0
    while st:
        b = st.pop()
        s, w, _ = L.slack(0, fl(b[0]), fl(b[2]), fl(b[4]), fl(b[1]), fl(b[3]), fl(b[5]))
        ev += 1
        if s > 0:
            vol += 8 * b[1] * b[3] * b[5]
            n += 1
            continue
        h = [b[1], b[3], b[5]]
        k = int(np.argmax(w)) if np.isfinite(w).all() and s == s and (s != -1) and (w.max() > 0) else max(range(3), key=lambda j: h[j])
        assert h[k] > Q(1, 2 ** 30)
        for sg in (-1, 1):
            c = list(b)
            c[2 * k + 1] = h[k] / 2
            c[2 * k] += sg * h[k] / 2
            st.append(tuple(c))
    return (n, ev, vol == Q(1, N))

def layer(L, sd, i, N=64):
    st = [(Q(2 * i + 1, 2 * N), Q(1, 2 * N), Q(2 * b + 1, 32), Q(1, 32)) for b in range(16)]
    vol = Q(0)
    n = ev = 0
    while st:
        b = st.pop()
        s, w, _ = L.slack2(0, sd, fl(b[0]), fl(b[2]), fl(b[1]), fl(b[3]))
        ev += 1
        if s > 0:
            vol += 4 * b[1] * b[3]
            n += 1
            continue
        k = (0 if w[0] > w[1] else 1) if np.isfinite(w).all() and s == s and (s != -1) else 0 if b[1] > b[3] else 1
        assert b[2 * k + 1] > Q(1, 2 ** 30)
        for sg in (-1, 1):
            c = list(b)
            c[2 * k + 1] = b[2 * k + 1] / 2
            c[2 * k] += sg * b[2 * k + 1] / 2
            st.append(tuple(c))
    return (n, ev, vol == Q(1, N))
if __name__ == '__main__':
    L = Lib()
    L.set(load(sys.argv[1]))
    ok = True
    for i in [int(x) for x in sys.argv[2:]] or [3, 17, 30, 58]:
        r = [body(L, i), layer(L, 0, i), layer(L, 1, i)]
        ok &= all((x[2] for x in r))
        print('slab', i, 'body, outer, inner: (boxes, evaluations, exact volume)', r, flush=True)
    print('ALL ACCEPTED' if ok else 'NOT ALL')
    sys.exit(0 if ok else 1)
