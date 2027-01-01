"""horizon_check.py FILE [T1 T2 ...]: how far the event horizon in the gap can be from r=2m (U(v,r)=v-2r-4m ln(r/2m-1)).
Proved here: every radial signal that leaves the inner boundary at the time T (a dyadic number) reaches the outer boundary while R_o>1 (M13 with T in place of tau_b; earlier signals arrive earlier), and
U(V_i,R_i)>=U_L on the inner boundary at the time T.  Hence (argument in the paper) the event horizon in the gap lies in 2m<=r<=2m(1+x), v-2r-4m ln x=U_L, for v<min V_i(T).  The largest T of the list that works is used.
The printed x is rounded upwards (exact comparison of the printed decimal with the root), V_i, U_L and R_o downwards, R_i upwards."""
import sys
from fractions import Fraction as Q
from certify import *
import mpmath as mp, math

def up(x, n=3):
    """decimal with n digits, not smaller than the exact mpf x>0"""
    q = Q(*(lambda s, a, e, b: ((-1) ** s * int(a) * 2 ** max(e, 0), 2 ** max(-e, 0)))(*mp.mpf(x)._mpf_))
    k = math.floor(math.log10(float(q))) - n + 1
    c = math.ceil(q / Q(10) ** k)
    s = f'{c}e{k}'
    assert Q(s) >= q
    return f'{Q(s).numerator / Q(s).denominator:.{n - 1}e}' if Q(f'{Q(s).numerator / Q(s).denominator:.{n - 1}e}') >= q else s
dn = lambda q, n=4: f'{math.floor(Q(q) * 10 ** n) / 10 ** n:.{n}f}'
hi = lambda q, n=4: f'{math.ceil(Q(q) * 10 ** n) / 10 ** n:.{n}f}'
build()
fn = sys.argv[1]
Ts = [Q(x) for x in sys.argv[2:]] or [Q(k, 256) for k in range(100, 20, -1)]
L = Lib()
o = load(fn)
L.set(o)
ch = choices(o)
L.setchoice(ch)
m = Q(float(o[1][1]))
mp.mp.dps = 40
F = lambda q: mp.mpf(q.numerator) / q.denominator
for T in Ts:
    t = float(T)
    assert Q(t) == T
    z = all_signals(L, o, t)
    if z['code']:
        continue
    d = 2.0 ** (-20)
    e = L.ranges(1, t - d, t + d)
    Rh, Vl = (Q(e['R'][1]), Q(e['V'][0]))
    assert Q(e['R'][0]) > 2 * m
    UL = F(Vl - 2 * Rh) - 4 * F(m) * mp.log(F(Rh / (2 * m) - 1)) - mp.mpf(10) ** (-12)
    print(f"T={T}={t:.5f}: signals arrive by tau={z['tau_e_at_most']}, R_o>={dn(z['R_o_at_least_until_then'])} until then; R_i<={hi(Rh / m)}m, V_i>={dn(Vl / m)}m, U_L>={mp.nstr(mp.floor(UL / F(m) * 10 ** 4) / 10 ** 4, 8)}m ; v*={ch['vstar']} m", flush=True)
    for k in (0, 2, 5, 10, 15, 20, 30, 40):
        v = F(ch['vstar'] * m + k * m)
        f = lambda y: v - 4 * F(m) * (1 + mp.exp(y)) - 4 * F(m) * y - UL
        y = mp.findroot(f, (mp.mpf(-60), mp.mpf(3)), solver='anderson')
        x = mp.exp(y) * (1 + mp.mpf(10) ** (-6))
        assert v - 4 * F(m) * (1 + x) - 4 * F(m) * mp.log(x) < UL
        print(f'  v=v*+{k}m: event horizon in the gap in 2m <= r <= 2m(1+x), x={up(x)}' if v < F(Vl) else f'  v=v*+{k}m: after V_i(T), no statement')
    break
else:
    print('no T of the list works')
    sys.exit(1)
