"""horizon_bound.py cert_binary FILE workdir: certified upper bound for the radius of the event horizon in the gap (not one of the conditions M1 to M16).
(1) mode "signal" with the cells given in the data file prints the largest start T for which it proves: from every point of the inner surface with tau<=T a signal reaches the outer surface, while r>r_+ on all of it.
(2) mode "boundary" with taub=T, a value vs' for which U(va,ra)>=UL, and vc=vT: the line "M14 U(V_i,R_i)(taub,c)-U(va,ra)>0" proves U>UL on the inner surface at tau=T, and the line "M15 V_i(taub,c)-vc>0" proves V_i>vT there.
U=v-2r-4m ln(r/2m-1).  UL and vT come from sampled values, with a reserve; only the two lines count.
Conclusion (with M7, M10): U increases along the inner surface at fixed Kerr angle, so the outgoing radial light ray from a point of the gap with r>2m, U<=UL meets the inner surface at tau<T, and the point is
visible from infinity.  So at an advanced time v<vT every point of the gap with r>=2m(1+x), v-2r-4m ln x=UL, lies outside the event horizon; the spheres r<2m are trapped.  The script prints x, rounded upwards, for some v."""
import sys, os, re, json, subprocess, math, mpmath as mp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'reference'))
import export as E, verify_mp as V
from fractions import Fraction as Fr
binf, sol, wd = sys.argv[1:4]
os.makedirs(wd, exist_ok=True)
K = E.consts(sol)
s = V.Sol(V.read(sol))
F = mp.mpf
m = s.m
q = lambda x: F(Fr(x.split()[0]).numerator) / Fr(x.split()[0]).denominator
G = lambda x: x ** 3 / 3 - x * x / 2 + x - mp.log(1 + x)
U = lambda v, r: v - 2 * r - 4 * m * mp.log(r / (2 * m) - 1)
vs, ra = (q(K['vs']) * m, q(K['ra']) * m)
dv = -4 * m * (G(mp.sqrt(ra / (2 * m))) - G(F(1)))
f = os.path.join(wd, 'hb.txt')
E.write(E.Sol(sol), f)
o = subprocess.run([binf, 'signal', f, *E.cells(sol), 'm13'], capture_output=True, text=True).stdout
print(o.strip(), flush=True)
ok = 'signal OK' in o and 'FAIL' not in o
T = Fr(float(re.search('every point with tau<=([\\d.e+-]+)', o).group(1))) if ok else Fr(0)
# U(va',ra)>=UL
ui = min((U(v, r) for r, v in (s.emb('i', F(T.numerator) / T.denominator, F(j) / 64)[:2] for j in range(65))))
UL = mp.floor((ui / m - F('.002')) * 1000) / 1000 * m
vT = Fr(int(mp.floor((min((s.emb('i', F(T.numerator) / T.denominator, F(j) / 64)[1] for j in range(65))) / m - F('.002')) * 1000)), 1000)
v2 = (UL - U(dv, ra)) / m
v2 = Fr(int(mp.ceil(v2 * 10 ** 9)), 10 ** 9)
E.write(E.Sol(sol), f, {'taub': str(T), 'vs': f'{v2} m', 'vc': f'{vT} m'})
assert U(F(v2.numerator) / v2.denominator * m + dv, ra) >= UL
o = subprocess.run([binf, 'boundary', f], capture_output=True, text=True).stdout
l = [x for x in o.split('\n') if 'M14 U(V_i,R_i)(taub,c)-U(va,ra)' in x or 'M14 R_i(taub,c)-2m' in x or 'M15 V_i(taub,c)-vc>0' in x]
ok = ok and len(l) == 3 and all((': OK' in x for x in l))
print('\n'.join(l))
os.remove(f)
if not ok:
    print('horizon bound FAILED')
    sys.exit(1)
print(f'certified: every point of the inner surface with tau<={float(T)} has a signal to infinity, and U/m>{mp.nstr(UL / m, 8)}, v/m>{float(vT)} on it at tau={float(T)}')

def up(x, n=3):
    """decimal with n digits that is not smaller than the exact number x>0"""
    sg, a, e, _ = mp.mpf(x)._mpf_
    q = (-1) ** sg * Fr(int(a)) * Fr(2) ** int(e)
    k = math.floor(math.log10(float(q))) - n + 1
    c = math.ceil(q / Fr(10) ** k)
    t = Fr(c) * Fr(10) ** k
    s = f'{float(t):.{n - 1}e}'
    assert Fr(s) == t >= q
    return s
# root of v-2r-4m ln x=UL, r=2m(1+x): decreasing in x

def x_of(v):
    g = lambda x: v - 4 * m * (1 + x) - 4 * m * mp.log(x) - UL
    lo, hi = (F(10) ** (-60), F(10) ** 3)
    assert g(lo) > 0 > g(hi)
    for _ in range(300):
        c = mp.sqrt(lo * hi)
        lo, hi = (c, hi) if g(c) > 0 else (lo, c)
    return hi * (1 + F(10) ** (-6))
v1, vc, rc = (q(K['v1']), q(K['vc']), q(K['rc']))
for n, v in [('v=v_* (star crosses r=2m)', vs / m)] + [(f'v=v_*+{k}m', vs / m + k) for k in (2, 5, 10, 15, 20, 30, 40, 50)]:
    # the light rays must meet the inner surface before tau=T
    if not v < F(vT.numerator) / vT.denominator:
        continue
    x = x_of(v * m)
    print(f'  {n}: v/m={float(v):.3f}: event horizon in 2m <= r < 2m(1+x), x={up(x)}')
# on S_b: the straight line from (2m,v1) to (rc,vc)
g = lambda r: U((v1 + (r / m - 2) / (rc - 2) * (vc - v1)) * m, r) - UL
lo, hi = (2 * m * (1 + F(10) ** (-50)), rc * m)
if g(hi) < 0:
    for _ in range(300):
        c = 2 * m * (1 + mp.sqrt((lo / (2 * m) - 1) * (hi / (2 * m) - 1)))
        lo, hi = (c, hi) if g(c) > 0 else (lo, c)
    print(f'  on S_b: event horizon in 2m <= r < 2m(1+x), x={up((hi / (2 * m) - 1) * (1 + F(10) ** (-6)))}')
else:
    print('  on S_b: the bound does not lie on the straight part of the slice')
print('horizon bound OK')
