"""innertest.py binary N seed [bug]: random polynomial matrices and scalars, many of which stop to be positive in a part of the cube, are given to the test with inner halving of cert.cpp (innertest.cpp).  Whatever it accepts is
evaluated in exact rational arithmetic at the corners and at 16 random points of the cube, with the remainder at its worst for the scalar and for the diagonal: the matrix must be positive definite and the scalar positive.
PASSED: no accepted case is wrong, and at least a tenth of the accepted cases needed halving.  With "bug" the binary contains a falsified copy of cert.cpp (the second half of an inner box is left out), and PASSED means that the error was seen."""
import sys, random, subprocess
from fractions import Fraction as Q
binf, N, seed = (sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
bug = len(sys.argv) > 4
R = random.Random(seed)

def pos(M):
    M = [r[:] for r in M]
    n = len(M)
    for i in range(n):
        if not M[i][i] > 0:
            return False
        for j in range(i + 1, n):
            f = M[j][i] / M[i][i]
            for k in range(i, n):
                M[j][k] -= f * M[i][k]
    return True
first = subprocess.run([binf], input='', capture_output=True, text=True).stdout.split('\n')
IX = []
for l, V in zip(first, (3, 2)):
    x = list(map(int, l.split()))
    IX.append([tuple(x[1 + V * i:1 + V * i + V]) for i in range(x[0])])
cases = []
text = []
for it in range(N):
    w = it % 2
    ix = IX[w]
    k = 4 if w else 5
    G = [[R.gauss(0, 1) for _ in range(k)] for _ in range(k)]
    d = R.uniform(0.05, 1)
    t = R.uniform(0.02, 0.5)
    m = {}
    for i in range(k):
        for j in range(i, k):
            m[i, j] = [sum((G[i][l] * G[j][l] for l in range(k))) + (d if i == j else 0)] + [R.uniform(-1, 1) * t / sum(e) ** 2 for e in ix[1:]] + [R.choice([0, 1e-06, 0.001]) * R.random()]
    s = [1.0] + [R.uniform(-1, 1) * R.uniform(0, 1.2) / sum(e) ** 2 if R.random() < 0.4 else 0.0 for e in ix[1:]] + [R.choice([0, 1e-06, 0.01]) * R.random()]
    cases.append((w, k, m, s))
    text.append(str(w) + ' ' + ' '.join((x.hex() for q in [*m.values(), s] for x in q)))
out = subprocess.run([binf], input='\n'.join(text) + '\n', capture_output=True, text=True).stdout.split('\n')[2:]
acc = wrong = halved = 0
ref = 0
for (w, k, m, s), l in zip(cases, out):
    ok, tests = map(int, l.split())
    if not ok:
        ref += 1
        continue
    acc += 1
    halved += tests > 1
    V = 2 if w else 3
    ix = IX[w]
    bad = False
    for z in range((1 << V) + 16):
        p = [Q(1 if z >> a & 1 else -1) for a in range(V)] if z < 1 << V else [Q(R.randint(-64, 64), 64) for _ in range(V)]
        mon = []
        for e in ix:
            q = Q(1)
            for a in range(V):
                q *= p[a] ** e[a]
            mon.append(q)
        val = lambda c, sg: sum((Q(a) * b for a, b in zip(c, mon) if a), Q(0)) + sg * Q(c[-1])
        M = [[None] * k for _ in range(k)]
        for (i, j), c in m.items():
            M[i][j] = M[j][i] = val(c, -1 if i == j else 0)
        if not val(s, -1) > 0 or not pos(M):
            bad = True
            break
    wrong += bad
ok = len(out) >= N and (wrong > 0 if bug else wrong == 0 and halved * 10 >= acc) and (acc > 0)
print(f'innertest cases {N} accepted {acc} (with halving {halved}) refused {ref} accepted although not positive {wrong}' + (' (falsified program)' if bug else ''))
print('innertest', 'PASSED' if ok else 'FAILED')
sys.exit(not ok)
