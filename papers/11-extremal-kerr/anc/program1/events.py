"""events.py FILE ...: certified enclosures (outward rounded, interval arithmetic of cert.cpp, function ranges) for the events of the history (first slice, tau_b, the inner boundary at r=2m, the outer boundary at r=1), and for the late slices:
numbers tau_f<1, T0, T1 with R_o<1 on [tau_f,1], max w^_o(tau_f)-1<T0 and T1<min w^_o(1)-1.  The slices S_f(T) exist for T>=T0.  For T0<T<=T1 such a slice lies in {t^<1}, so in the domain of dependence of the first slice;
if T0>=T1 (files m490, m501) this is not shown.  Exit code 1 only if no T0 is found."""
import sys, math
from fractions import Fraction as Q
from certlib import *
from certify import build
dn = lambda q, n=4: f'{math.floor(Q(q) * 10 ** n) / 10 ** n:.{n}f}'
hi = lambda q, n=4: f'{math.ceil(Q(q) * 10 ** n) / 10 ** n:.{n}f}'
iv = lambda a, n=4: f'[{dn(a[0], n)},{hi(a[1], n)}]'
d = 2.0 ** (-20)

def main(fn):
    build()
    L = Lib()
    o = load(fn)
    L.set(o)
    ch = choices(o)
    L.setchoice(ch)
    m = Q(float(o[1][1]))
    g = lambda sd, a, b, nt=1, nx=64: L.ranges(sd, a, b, 0.0, 1.0, nt, nx)
    N = 512
    at = lambda sd, t: g(sd, max(t - d, 0.0), min(t + d, 1.0))
    tb = float(ch['taub'])
    print(fn.split('/')[-1], 'm =', float(m))
    ro, ri = (at(0, 0.0)['R'], at(1, 0.0)['R'])
    print('  first slice: shell from r =', iv(ri), 'to', iv(ro))
    a, b = (at(0, tb), at(1, tb))
    print(f"  tau_b={tb}: R_i/m in {iv([Q(x) / m for x in b['R']])}, V_i/m in {iv([Q(x) / m for x in b['V']])}, R_o in {iv(a['R'])}")
    I = [g(1, k / N, (k + 1) / N) for k in range(N)]
    k0 = next((k for k in range(N) if not Q(I[k]['R'][0]) > 2 * m))
    k1 = N - next((j for j in range(N) if not Q(I[N - 1 - j]['R'][1]) < 2 * m))
    V = [min((Q(I[k]['V'][0]) for k in range(k0, k1))), max((Q(I[k]['V'][1]) for k in range(k0, k1)))]
    print(f"  inner boundary passes r=2m: tau in [{k0 / N:.6f},{k1 / N:.6f}], v in {iv(V)}, so v_i >= {dn(V[0])} = {dn(V[0] / m, 2)} m; length of the tube v_i-v* >= {dn(V[0] / m - ch['vstar'], 2)} m; r=2m outermost on slices for v_c-v* = {float(ch['vc'] - ch['vstar']):.2f} m")
    lo, hi_ = (9000000000.0, -9000000000.0)
    t0 = t1 = None
    W = [9000000000.0, -9000000000.0]
    O = [[L.ranges(0, k / N, (k + 1) / N, j / 32, (j + 1) / 32, 2, 4) for j in range(32)] for k in range(N)]
    for k in range(N):
        for z in O[k]:
            if z['R'][0] <= 1 <= z['R'][1]:
                lo = min(lo, z['V'][0])
                hi_ = max(hi_, z['V'][1])
                W = [min(W[0], z['w'][0]), max(W[1], z['w'][1])]
                t0 = k if t0 is None else t0
                t1 = k + 1
    print(f'  outer boundary passes r=1: tau in [{t0 / N:.6f},{t1 / N:.6f}], v in {iv((lo, hi_))}, v-r in {iv(W)}')
    R1 = [max((z['R'][1] for z in O[k])) for k in range(N)]
    best = None
    for kf in range(N - 1, 0, -1):
        if max(R1[kf - 1:]) >= 1:
            break
        x = max((z['what'][1] for z in (L.ranges(0, kf / N - d, kf / N + d, j / 32, (j + 1) / 32) for j in range(32))))
        best = (x, kf) if best is None or x < best[0] else best
    y = min((z['what'][0] for z in (L.ranges(0, 1 - d, 1.0, j / 32, (j + 1) / 32) for j in range(32))))
    if best is None:
        print('  no tau_f found')
        return False
    T0, T1 = (hi(Q(best[0]) - 1, 3), dn(Q(y) - 1, 3))
    print(f'  late slices: tau_f={best[1] / N:.6f}, R_o<1 from then on; S_f(T) exists for T>=T0={T0}; T1={T1};', 'for T0<T<=T1 it lies in {t^<1}' if Q(T0) < Q(T1) else 'T0>=T1, so it is not shown that one lies in {t^<1}', flush=True)
    return True
if __name__ == '__main__':
    sys.exit(0 if all([main(f) for f in sys.argv[1:]]) else 1)
