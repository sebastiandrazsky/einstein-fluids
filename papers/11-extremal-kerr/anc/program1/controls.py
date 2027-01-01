"""controls.py FILE [tmp=DIR]: negative controls.
A. Falsified data: the file with one group of coefficients changed must be refused by the box test, on the part named here (an honest refusal: a box whose centre value has the wrong sign, or the recursion limit).
   The wrong inner masses are 3/2, 7/6 and 5/6 of the true one.
C. Falsified geometry of M6 to M16 (data with the shell displaced or bent) and falsified constants: must be refused by the job of certify.py named here.
D. Falsified statements about single numbers: r1=2m, R1=1, m=1 or a different from 1 by one unit in the last place must make exact_statements of certify.py false; constants for which one of M11 to M16 is false must be refused.
B. Falsified formulas: one text change in cert.cpp at a time, compiled apart, must be seen by the containment test against the 50-digit values of verify_mp.py (certtest.py), and the unchanged program must pass the same test.
Exit code 1 if a control is not caught."""
import sys, copy, tempfile
from fractions import Fraction as Q
from certlib import *
import certtest as C, certify
from certify import build, SRC
# name, old text, new text, test that should see it
MUT = [
    ('trace term 1/2 R g', 'Ric[a][b]-0.5*(R*g[a][b])', 'Ric[a][b]-0.25*(R*g[a][b])', 'body'),
    ('sign of the curvature term', 's=s+Gl[e][b][c]*Gu[e][a][d]-Gl[e][b][d]*Gu[e][a][c]', 's=s-Gl[e][b][c]*Gu[e][a][d]+Gl[e][b][d]*Gu[e][a][c]', 'body'),
    ('one second derivative', 'dd[b][c][a][d]+dd[a][d][b][c]-dd[a][c][b][d]-dd[b][d][a][c]', 'dd[b][c][a][d]+dd[a][d][b][c]-dd[a][c][b][d]+dd[b][d][a][c]', 'body'),
    ('current: x*om', 'T j2=p.x*om', 'T j2=p.rho*om', 'body'),
    ('bubble 4u(1-u)', 'T b0=4.0*(u*(T(1.0)-u))', 'T b0=2.0*(u*(T(1.0)-u))', 'body'),
    ('weight of the inner side', 'T w=sd?T(1.0)-p.u:p.u;', 'T w=sd?p.u:p.u;', 'body'),
    ("chain rule u''", 'u2=(-0.25)*(i3*il)', 'u2=(0.25)*(i3*il)', 'body'),
    ('coefficient Hp-Hm', 'W[9]=0.5*((H[9]-H[8])*v2)', 'W[9]=0.5*((H[8]-H[9])*v2)', 'body'),
    ('w=2Mr/Sigma', 'w=(2.0*M)*(R*iS)', 'w=(1.0*M)*(R*iS)', 'body'),
    ('mass of the inner side', 'S.sd[1]={dg[4],0.0,pr[1]', 'S.sd[1]={dg[4],0.0,pr[0]', 'inner'),
    ('spin sign in Kerr-Schild (layer)', 'T H=(2.0*Q.M)*(r2*r)*iW,l[4]={T(1.0),(r*x0+a*y0)*ia,(r*y0-a*x0)*ia,z0*ir}', 'T H=(2.0*Q.M)*(r2*r)*iW,l[4]={T(1.0),(r*x0-a*y0)*ia,(r*y0+a*x0)*ia,z0*ir}', 'outer'),
    ('direction of the normal', 'sg=sd?1.0:-1.0', 'sg=sd?-1.0:1.0', 'layers'),
    ('direction of the inner normal only', 'sg=sd?1.0:-1.0', 'sg=-1.0', 'inner'),
    ('sign of K', 'K[a][b]=K[b][a]=-(in*s)', 'K[a][b]=K[b][a]=in*s', 'layers'),
    ('l*phi rotation', 'ry=nx*sn+ny*cs;U me[4]={V-R', 'ry=ny*cs-nx*sn;U me[4]={V-R', 'outer'),
    ('expansion: Christoffel sign (Kerr, gap)', 'y=y-C[k][j]*v', 'y=y+C[k][j]*v', 'cuts'),
    ('expansion: other null direction', 'T al=(sqrt(ds)-tr)*inv(tt)', 'T al=-1.0*(sqrt(ds)+tr)*inv(tt)', 'cuts'),
    ('expansion: second derivatives left out', 'y=y-l[k]*me[k].c[IX[1+a][1+b]]', 'y=y+l[k]*me[k].c[IX[1+a][1+b]]', 'cuts'),
    ('spin of the rescaled Kerr metric', 'A.c[0]=scale(Q.a,p)', 'A.c[0]=T(Q.a)', 'cuts'),
    ('shell spheres: curvature 1/rho', 'if(A==B)hh=hh+p.ir', 'if(A==B)hh=hh-p.ir', 'spheres'),
    ('signal speed: other root', 'out[1]=(sqrt(b*b-a*c)-b)*inv(a)', 'out[1]=(sqrt(b*b-a*c)+b)*inv(a)', 'spheres'),
    ('signal speed: no rotation', 'c=g[0][0]-ty*ty*yy', 'c=g[0][0]', 'spheres'),
    ('D_s f: slip term', 'k=2.0*(c*(s2*e[2][1]))', 'k=-2.0*(c*(s2*e[2][1]))', 'boundary'),
    ('M8: 1/R', 'wh=e[1][0]-R+i;', 'wh=e[1][0]-R-i;', 'boundary'),
    ('star: F(s)', 'th*(s2*s)-0.5*s2+s-log', 'th*(s2*s)+0.5*s2+s-log', 'boundary'),
    ('logarithm', 'co[k]=(k%2?1.0:-1.0)/k', 'co[k]=(k%2?1.0:-1.0)/(k+1)', 'boundary'),
    ('remainder of a product left out', 'o.r=(t+a.r*sb+b.r*sa', 'o.r=(a.r*sb+b.r*sa', 'any'),
    ('remainder of 1/a left out', 'double rem=ipow(rho,K+1)/(1-rho)*(1+1e-12);', 'double rem=0;', 'any'),
    ('remainder of sqrt halved', 'double rem=std::fabs(co[K+1])*ipow', 'double rem=0.5*std::fabs(co[K+1])*ipow', 'elem'),
    ('remainder of log left out', 'double rem=ipow(rho,K+1)/((K+1)*(1-rho))', 'double rem=0*ipow(rho,K+1)/((K+1)*(1-rho))', 'elem'),
]

def groups(o):
    nr, nc, nt, nqo, nqi, nte, ntw, nqs, tri = map(int, o[0])
    nb = sum((1 for j in range(nc + 1) for i in range(nr + 1) if not tri or i * (nc + 1) + j * max(nr, 1) <= max(nr, 1) * (nc + 1)))
    n = [10 * nb * nt, 4 * nqo * nte, 4 * nqi * nte, nb, nb * ntw, nqs, nqs * ntw, nqs, nqs * ntw]
    c = np.concatenate([[0], np.cumsum(n)])
    assert c[-1] == len(o[2])
    return dict(zip(('P', 'Eo', 'Ei', 'nu', 'om', 'nuSo', 'omSo', 'nuSi', 'omSi'), (slice(int(a), int(b)) for a, b in zip(c, c[1:]))))

def falsified(o):
    g = groups(o)
    z = []

    def f(name, part, fn):
        q = (o[0].copy(), o[1].copy(), o[2].copy())
        fn(q)
        z.append((name, part, q))

    def sc(k, s):
        return lambda q: q[2].__setitem__(g[k], q[2][g[k]] * s)
    f('nu reversed (current into the past)', 'body', sc('nu', -1))
    f('nu*1.3 (current too long)', 'body', sc('nu', 1.3))
    f('nu*0.7 (current too short)', 'body', sc('nu', 0.7))
    f('omega reversed', 'body', sc('om', -1))
    f('P*1.2', 'body', sc('P', 1.2))
    f('P*0.8', 'body', sc('P', 0.8))
    f('outer nu*0.7', 'outer', sc('nuSo', 0.7))
    f('outer nu*1.5', 'outer', sc('nuSo', 1.5))
    f('outer omega reversed', 'outer', sc('omSo', -1))
    f('inner nu*0.7', 'inner', sc('nuSi', 0.7))
    f('inner nu*1.5', 'inner', sc('nuSi', 1.5))
    f('inner omega+0.5', 'inner', lambda q: q[2].__setitem__(g['omSi'].start, q[2][g['omSi'].start] + 0.5))

    def par(i, v):
        return lambda q: q[1].__setitem__(i, v)
    f('outer mass-spin: a=0.9 with unchanged coefficients', 'body', par(0, 0.9))
    m = float(o[1][1])
    f(f'inner mass {1.5 * m:.4f} (3/2 of the true one)', 'inner', par(1, 1.5 * m))
    f(f'inner mass {m * 7 / 6:.4f} (7/6 of the true one)', 'inner', par(1, m * 7 / 6))
    f(f'inner mass {m * 5 / 6:.4f} (5/6 of the true one)', 'inner', par(1, m * 5 / 6))
    f('a=-1', 'outer', par(0, -1.0))
    f('R1=1.05', 'outer', par(3, 1.05))
    return z

def refused(L, q, part, N=16):
    L.set(q)
    r = []
    for i in range(N):
        k, z = L.volume(0, i / N, (i + 1) / N, np_=8, maxdepth=14) if part == 'body' else L.layer(0, 0 if part == 'outer' else 1, i / N, (i + 1) / N, 16, 30)
        if k:
            return (k, [round(float(x), 4) for x in z[4:7]], i)
    return (0, None, None)

def numbers(L, o, ch):
    """D"""
    z = []
    m = float(o[1][1])
    for name, i, v, key in (('r1=2m', PAR.index('r1'), 2 * m, 'r1<2m (M6)'), ('r1=2m(1+2^-52)', PAR.index('r1'), 2 * m * (1 + 2.0 ** (-52)), 'r1<2m (M6)'), ('R1=1', PAR.index('R1'), 1.0, 'R1<1 (M6)'), ('m=1', PAR.index('m'), 1.0, '0<m<1'), ('a=1-2^-53', PAR.index('a'), 1 - 2.0 ** (-53), 'a=1')):
        q = (o[0], o[1].copy(), o[2])
        q[1][i] = v
        e = certify.exact_statements(q)
        z.append((name, not e[key], 0 if e[key] else 'exact comparison'))
    L.set(o)
    L.setchoice(ch)
    r = lambda t, sd=1: L.ranges(sd, *((0.0, 2.0 ** (-20)) if t == 0 else (t - 2.0 ** (-20), t)))
    tb = float(ch['taub'])
    R0 = r(0.0)['R'][0] / m
    Rb, Vb = (r(tb)['R'], r(tb)['V'])
    ti = next((i / 256 for i in range(1, 257) if r(i / 256)['R'][1] < 2 * m))
    to = next((i / 256 for i in range(1, 257) if r(i / 256, 0)['R'][1] < 1))
    q = lambda x: Q(round(x * 1000), 1000)
    for name, part, new in (('M11 star outside: v*=V_i(1)+20m', 'M6 M7 M9a M11 inner surface', dict(vstar=q(r(1.0)['V'][1] / m) + 20)), ('M13 signals from tau_b at which R_o<1', 'M13 signals', dict(taub=to)), ('M14 r_a=r_i(0)+m/100', 'M14 tau=0', dict(ra=q(R0) + Q(1, 100))), ('M14 star much earlier: v*=v*-20m', 'M14 tau=0', dict(vstar=ch['vstar'] - 20)), ('M15 v_c=max V_i(tau_b)+m/100', 'M14 M15 tau_b', dict(vc=q(Vb[1] / m) + Q(1, 100))), ('M15 v_1=v_*', 'M14 M15 tau_b', dict(v1=ch['vstar'])), ('M15 v_1=v_c-2r_c-m/100', 'M14 M15 tau_b', dict(v1=ch['vc'] - 2 * ch['rc'] - Q(1, 100))), ('M15 r_c=max R_i(tau_b)+m/100', 'M14 M15 tau_b', dict(rc=q(Rb[1] / m) + Q(1, 100))), ('M16 tau_b at which R_i<2m', 'M16 R_i>2m up to tau_b', dict(taub=min(ti, 1 - 2.0 ** (-10)))), ('M12(i) v_c=v_c+40m, r_c=2.01m: slice not spacelike', 'M12i gap tau_b', dict(vc=ch['vc'] + 40, rc=Q(201, 100)))):
        c = dict(ch, **new)
        L.setchoice(c)
        m_, args = certify.jobs(64, float(c['taub']))[part][0]
        if m_ == 'signals':
            k = certify.signals(L, o, *args)['code']
        else:
            k = max((int(getattr(L, x)(*a)[0]) for x, a in certify.jobs(64, float(c['taub']))[part]))
        z.append((name, k != 0, k))
    L.setchoice(ch)
    return z

def main(fn, tmp=None):
    tmp = tmp or tempfile.mkdtemp(prefix='controls_')
    os.makedirs(tmp, exist_ok=True)
    o = load(fn)
    L = Lib()
    bad = 0
    out = []
    for name, part, q in falsified(o):
        k, at, i = refused(L, q, part)
        ok = k != 0
        bad += not ok
        out.append(dict(control='data: ' + name, part=part, caught=ok, code=k, at=at))
        print('data   ', f'{name:52s} {part:6s}', f'refused, code {k} at (tau,p,X)={at}' if ok else 'NOT REFUSED', flush=True)
    from certify import jobs, job
    ch0 = choices(o)
    tb0 = float(ch0['taub'])
    J = jobs(64, tb0)
    g = groups(o)
    nqo, nqi, nte = (int(o[0][k]) for k in (3, 4, 5))

    def chg(**k):
        q = dict(ch0)
        q.update(k)
        return q
    # adds dv to the coefficient of L_q(c)T_0 of the function comp of the embedding

    def shift(side, comp, q_, dv):
        q = (o[0].copy(), o[1].copy(), o[2].copy())
        s, n = (g['Eo'], nqo) if side == 'o' else (g['Ei'], nqi)
        q[2][s.start + (comp * n + q_) * nte] += dv
        return q

    def par_(i, v):
        q = (o[0].copy(), o[1].copy(), o[2].copy())
        q[1][i] = v
        return q
    m = float(o[1][1])
    L.set(o)
    va = L.setchoice(ch0)['va'][0]
    low = L.ranges(1, 0.0, 2.0 ** (-20))['V'][1] - va + m / 100
    r = [
        ('V_o bent by 2 L_1(c)', 'M12o Kerr tau=0', shift('o', 1, 1, 2.0), ch0),
        ('V_o bent by 5 L_1(c)', 'M6 M7 M8 outer surface', shift('o', 1, 1, 5.0), ch0),
        ('V_i bent by m L_1(c)', 'M6 M7 M9a M11 inner surface', shift('i', 1, 1, m), ch0),
        ('V_i bent by m L_1(c)', 'M9b spread', shift('i', 1, 1, m), ch0),
        (f'V_i lower by {low / m:.3f} m: below v_a', 'M14 tau=0', shift('i', 1, 0, -low), ch0),
        ('r0=1.95 m', 'M16 R_i>2m up to tau_b', par_(4, 1.95 * m), ch0),
        ('r1=r0+0.1', 'M10 fall of r, inner', par_(5, float(o[1][4]) + 0.1), ch0),
        ('R1=R0+0.1', 'M10 fall of r, outer', par_(3, float(o[1][2]) + 0.1), ch0),
        ('v_c<v_1', 'M14 M15 tau_b', o, chg(vc=ch0['v1'] - Q(1, 100))),
        ('r_c=1.99 m', 'M12i gap tau_b', o, chg(rc=Q(199, 100))),
        ('r_a=r0+0.01 m', 'M14 tau=0', o, chg(ra=Q(float(o[1][4] / m)).limit_denominator(1000) + Q(1, 100))),
        ('v_c later by m/2', 'M14 M15 tau_b', o, chg(vc=ch0['vc'] + Q(1, 2))),
    ]
    for name, part, q, c in r:
        L.set(q)
        L.setchoice(c)
        f = os.path.join(tmp, 'q.json')
        save(f, q, c)
        w = None
        for i, a in enumerate(J[part]):
            z = job((f, part, i, *a, c, None))
            if z['code']:
                w = (z['code'], i, z.get('failed_at'))
                break
        ok = w is not None
        bad += not ok
        out.append(dict(control='geometry: ' + name, part=part, caught=ok, code=w and w[0], at=w and w[2]))
        print('geometry', f'{name:70s} {part:28s}', f'refused, code {w[0]} in job {w[1]}' if ok else 'NOT REFUSED', flush=True)
    for name, ok, k in numbers(L, o, choices(o)):
        bad += not ok
        out.append(dict(control='number: ' + name, caught=ok, code=k))
        print('number ', f'{name:70s}', f'refused, {k}' if ok else 'NOT REFUSED', flush=True)
    src = open(SRC).read()
    so = os.path.join(tmp, 'mut.so')
    old = C.Lib
    for i, (name, a, b, part) in enumerate([('unchanged program', '', '', '')] + MUT):
        f = os.path.join(tmp, f'mut{i}.cpp')
        open(f, 'w').write(replace_once(src, a, b) if a else src)
        so = os.path.join(tmp, f'mut{i}.so')
        build(f, so, ['-w'])
        C.Lib = lambda path=None: Lib(so)
        import io, contextlib
        s = io.StringIO()
        ch = choices(o)
        with contextlib.redirect_stdout(s):
            try:
                n = C.elementary(4) + C.gauss(fn, 1) + C.run(fn, 3, 5) + C.more(fn, ch, ch['taub'], 2, 5)
            except Exception as e:
                n = -1
                print('NOT CONTAINED exception', repr(e)[:80])
        t = [l.split('[')[0].strip() for l in s.getvalue().split('\n') if 'NOT CONTAINED' in l]
        ok = n != 0 if a else n == 0
        bad += not ok
        out.append(dict(control='formula: ' + name, caught=ok, boxes_not_contained=n, seen_in=sorted(set(t))))
        print('formula', f'{name:52s}', ('seen in ' + ', '.join(sorted(set(t))) if n else 'NOT SEEN') if a else f'{n} boxes not contained', flush=True)
    C.Lib = old
    os.makedirs(os.path.join(HERE, 'out'), exist_ok=True)
    json_ = os.path.join(HERE, 'out', 'controls_' + os.path.splitext(os.path.basename(fn))[0] + '.json')
    import json
    json.dump(dict(file=os.path.basename(fn), data_sha256=digest(o), source_sha256=hashlib.sha256(src.encode()).hexdigest(), not_caught=bad, controls=out), open(json_, 'w'), indent=1)
    print('controls', len(out), 'not caught', bad)
    return bad
if __name__ == '__main__':
    sys.exit(1 if main(*[x for x in sys.argv[1:] if '=' not in x], **dict((x.split('=', 1) for x in sys.argv[1:] if '=' in x))) else 0)
