"""Repeats the last step of certificate.py from the stored file points.json.

Only the standard library and exact rational arithmetic are used.  With
kappa_j = (20000 + 60 j)/10^6, gamma_j = n_j/10^8 and kappa_{-1} = 0 it finds
the largest value over m of
    (1/(2 kappa_m)) sum_{j<=m} gamma_j (kappa_j^2 - kappa_{j-1}^2).

Usage:  python check_sum.py
"""
import json
from fractions import Fraction

with open('points.json') as f:
    n = json.load(f)['n']
k = [Fraction(0)] + [Fraction(20000 + 60*j, 10**6) for j in range(len(n))]
partial, values = Fraction(0), []
for j in range(len(n)):
    partial += Fraction(n[j], 10**8)*(k[j + 1]**2 - k[j]**2)
    values.append(partial/(2*k[j + 1]))
best = max(values)
m = values.index(best)
print('points:', len(n), ' gamma_j decreasing:',
      all(a > b for a, b in zip(n, n[1:])))
print('m = %d, q = kappa_m = %s, bound = %.9f' % (m, k[m + 1], float(best)))
print('bound > 0.1658:', best > Fraction(1658, 10000))
print('1/bound^2 < 36.38:', 1/best**2 < Fraction(3638, 100))
