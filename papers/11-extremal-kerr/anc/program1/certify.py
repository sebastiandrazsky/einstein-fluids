"""certify.py FILE [out=DIR] [procs=2] [only=M1,...] [slabs=64] [slabs_M9_spread=64] [signal_step=1/512] [signal_strips=16] [slab_at_tau_b=1/1024]
Program 1: rigorous verification of the conditions M1 to M16 of ../CONDITIONS.md for one data file.  Settings that are not given are taken from the data file (they concern only the work, not the statement).
Finished jobs are kept in DIR/main.json and are used again only for the same data, programs and call.  Exit code 0 only if everything that was asked for is proved.

The notation is that of CONDITIONS.md.  Every double of the data file is taken as the exact binary fraction which it is; rb is the double nearest to sqrt(b0), exact from then on.
The box tests are in cert.cpp (Taylor models with outward error bounds); this file only lists the jobs, runs them and does the exact parts in rational arithmetic.

WHAT EACH CONDITION MEANS HERE (all on closed boxes in (tau,p,X), sin th=2X/(1+X^2), cos th=(1-X^2)/(1+X^2), X in [0,1]; lower half space by the symmetry z->-z)
  M1,M4,M5 body: 5x5 matrix ((T,J),(J,n))>0, |J|^2>n^2, n>0, det g<0, spatial metric >0, g(d_tau,d_tau)<0, -g(J,d_tau)>0.     M2,M3,M4 layers: the same for 3-tensors, S.K+<0, d_tau timelike, current future.
  M6 to M9, M11: functions of (tau,c); second half of M9: on every slab the enclosures give max-min < m.     M10: -D R>0 is proved on ALL of both surfaces (more than asked).
  M12: on slabs of tau around 0 (that is [0,d0], d0=2^-16) and around tau_b ([tau_b-d,tau_b+d], d=slab_at_tau_b): more than asked (tau=0 and tau=tau_b).     M14, M15 on the same slabs.
  M13: for each strip [x,x'] of X a chain of dyadic boxes [t_k,t_k+dt]x[u_k,u_k+1]x[x,x'] with s>sigma_k proved there and u_k+1<=u_k+sigma_k dt/(1-rb) checked in rational arithmetic; the solution cannot
       cross the broken line from above, for any angle, so tau_e<=t_end=tau_E; then R_o>1 on the whole of [0,tau_E].
  M16: R_i>2m on [0,tau_b+d]."""
import sys, json, time, subprocess, platform
from concurrent.futures import ProcessPoolExecutor
from certlib import *

FLAGS = ['-O2', '-std=c++17', '-ffp-contract=off', '-shared', '-fPIC']
SRC = os.path.join(HERE, 'cert.cpp')
MAIN = ('M2 outer layer', 'M3 inner layer', 'M1 M4 M5 body')
D = 2.0**-10
D0 = 2.0**-16
DT = 2.0**-9
STRIPS = 16
SETTINGS = ('slabs', 'slabs_M9_spread', 'signal_step', 'signal_strips', 'slab_at_tau_b')


def sha(f):
    return hashlib.sha256(open(f, 'rb').read()).hexdigest()


def build(src=SRC, out=os.path.join(HERE, 'cert.so'), flags=()):
    cxx = os.environ.get('CXX', 'clang++')
    subprocess.run([cxx, *FLAGS, *flags, src, '-o', out], check=True)
    return cxx + ': ' + subprocess.run([cxx, '--version'], capture_output=True, text=True).stdout.split('\n')[0]


def jobs(N, tb, dt=DT, strips=STRIPS, d=D, spread=None):
    """name of the part -> list of (method, arguments)"""
    slabs = [(i / N, (i + 1) / N) for i in range(N)]
    n = spread or N
    b = (tb - d, tb + d)
    J = {}
    J['M6 M7 M8 outer surface'] = [('layer', (1, 0, *x)) for x in slabs]
    J['M6 M7 M9a M11 inner surface'] = [('layer', (1, 1, *x)) for x in slabs]
    J['M9b spread'] = [('spread', (i / n, (i + 1) / n)) for i in range(n)]
    J['M10 fall of r, outer'] = [('layer', (7, 0, *x)) for x in slabs]
    J['M10 fall of r, inner'] = [('layer', (7, 1, *x)) for x in slabs]
    J['M12s shell tau=0'] = [('volume', (1, 0., D0))]
    J['M12s shell tau_b'] = [('volume', (1, *b))]
    J['M12o Kerr tau=0'] = [('volume', (2, 0., D0))]
    J['M12o Kerr tau_b'] = [('volume', (2, *b))]
    J['M12i gap tau=0'] = [('volume', (3, 0., D0))]
    J['M12i gap tau_b'] = [('volume', (4, *b))]
    J['M13 signals'] = [('signals', (tb, j / strips, (j + 1) / strips, dt)) for j in range(strips)]
    J['M14 tau=0'] = [('layer', (3, 1, 0., D0))]
    J['M14 M15 tau_b'] = [('layer', (4, 1, *b))]
    J['M16 R_i>2m up to tau_b'] = [('layer', (5, 1, 0., tb + d))]
    J['M2 outer layer'] = [('layer', (0, 0, *x)) for x in slabs]
    J['M3 inner layer'] = [('layer', (0, 1, *x)) for x in slabs]
    J['M1 M4 M5 body'] = [('volume', (0, *x)) for x in slabs]
    return J


def signals(L, o, tb, x0, x1, dt):
    """M13 for the polar angles with X in [x0,x1] (the angle is constant along a curve, so every strip has its own broken line)"""
    rb = Q(float(o[1][6]))
    t, u = tb, 0.
    ev = bx = 0
    sl = 1e9
    chain = []
    G = 2.0**20
    while u < 1:
        if t + dt > 1:
            return dict(code=20, evaluations=ev, boxes=bx, slack=sl, failed_at=[t, u, x0, x1], chain=chain)
        # a guess of the speed; it is proved below
        lo = min(L.extra(1, t + a * dt, min(1., u + b * 4 * dt), x)[1, 0] for a in (0, 1) for b in (0, 1) for x in np.linspace(x0, x1, 5))
        if not 0 < lo < math.inf:
            return dict(code=21, evaluations=ev, boxes=bx, slack=sl, failed_at=[t, u, x0, x1], chain=chain)
        for f in (.995, .98, .94, .88, .8):
            sg = math.floor(lo * f * 2**14) / 2**14
            if sg <= 0:
                break
            v = Q(u) + Q(sg) * Q(dt) / (1 - rb)
            w = 1. if v >= 1 else math.floor(v * int(G)) / G
            if not (w > u and Q(w) <= v):
                break
            k, r = L.volume(5, t, t + dt, u, w, x0, x1, speed=sg, np_=1, nx=1)
            ev += int(r[0])
            if k == 0:
                break
        else:
            k = 1
        if sg <= 0 or not w > u or k:
            return dict(code=21, evaluations=ev, boxes=bx, slack=sl, failed_at=[t, u, x0, x1], chain=chain)
        bx += int(r[1])
        sl = min(sl, float(r[2]))
        chain.append([t, u, sg])
        assert Q(t) + Q(dt) == Q(t + dt)
        u = w
        t += dt
    n = 64
    while True:  # R_o>1 on [0,t] for all angles: closed slabs of width t/n
        R = 1e9
        for i in range(n):
            a, b = t * i / n, t * (i + 1) / n
            assert Q(a) == Q(t) * i / n and Q(b) == Q(t) * (i + 1) / n
            R = min(R, L.ranges(0, a, b)['R'][0])
        if R > 1 or n >= 4096:
            break
        n *= 4
    return dict(code=0 if R > 1 else 22, evaluations=ev, boxes=bx, slack=sl, chain=chain, strip=[x0, x1], tau_e_at_most=t, R_o_at_least_until_then=R)


def all_signals(L, o, t, dt=DT, strips=STRIPS):
    """the same for all angles"""
    z = []
    for j in range(strips):
        z.append(signals(L, o, t, j / strips, (j + 1) / strips, dt))
        if z[-1]['code']:
            return z[-1]
    return dict(code=0, tau_e_at_most=max(x['tau_e_at_most'] for x in z), R_o_at_least_until_then=min(x['R_o_at_least_until_then'] for x in z))


def job(a):
    fn, name, i, m, args, ch, lib = a
    L = Lib(lib)
    o = load(fn)
    L.set(o)
    L.setchoice(ch)
    t = time.time()
    if m == 'signals':
        z = signals(L, o, *args)
    elif m == 'spread':
        e = L.ranges(1, *args)['what']
        q = Q(e[1]) - Q(e[0])
        mass = Q(float(o[1][1]))
        z = dict(code=0 if q < mass else 23, evaluations=32, boxes=32, slack=float(1 - q / mass), spread=float(q))
    else:
        k, r = getattr(L, m)(*args)
        z = dict(code=int(k), evaluations=int(r[0]), boxes=int(r[1]), slack=float(r[2]))
        z.update({'half_widths': [float(x) for x in r[4:7]]} if k == 0 else {'failed_at': [float(x) for x in r[4:11]]})
    return dict(part=name, i=i, call=[m, *args], **z, seconds=round(time.time() - t, 2))


def times(L, N=256):
    """times at which the surfaces cross r=2m and r=1, from enclosures of R on slabs of width 1/N"""
    z = {}
    for sd, lev, nm in ((1, Q(L.par[1]) * 2, 'R_i-2m'), (0, Q(1), 'R_o-1')):
        e = [L.ranges(sd, i / N, (i + 1) / N)['R'] for i in range(N)]
        a = next((i for i in range(N) if not Q(e[i][0]) > lev), N)
        b = next((i for i in range(N) if all(Q(x[1]) < lev for x in e[i:])), N)
        z[nm] = dict(positive_on=[0, a / N], negative_on=[b / N, 1] if b < N else None)
    return z


def exact_statements(o):
    a, m, R1, r1, rb = (Q(float(o[1][i])) for i in (0, 1, 3, 5, 6))
    return {'a=1': a == 1, '0<m<1': 0 < m < 1, 'r1<2m (M6)': r1 < 2 * m, 'R1<1 (M6)': R1 < 1, '0<rb<1': 0 < rb < 1}


def main(fn, out=None, procs=2, only=None, lib=None, **kw):
    o = load(fn)
    stored = raw(fn)['settings'].get('program1', {})
    st = {k: kw.pop(k, stored.get(k, v)) for k, v in zip(SETTINGS, (64, None, DT, STRIPS, D))}
    N, spread, strips = int(st['slabs']), int(st['slabs_M9_spread'] or st['slabs']), int(st['signal_strips'])
    dt, d = float(Q(st['signal_step'])), float(Q(st['slab_at_tau_b']))
    assert all(x & (x - 1) == 0 for x in (N, spread, strips)) and all(math.frexp(x)[0] == .5 for x in (dt, d))
    out = out or os.path.join(HERE, 'out', os.path.splitext(os.path.basename(fn))[0])
    os.makedirs(out, exist_ok=True)
    comp = build() if lib is None else 'prebuilt ' + lib
    ch = choices(o)
    ch.update({k: Q(v) for k, v in kw.items()})  # only used by interval.py (da, dm)
    tb = float(ch['taub'])
    L = Lib(lib)
    L.set(o)
    enc = L.setchoice(ch)
    head = dict(file=os.path.basename(fn), file_sha256=sha(fn), data_sha256=digest(o), source_sha256=sha(SRC), driver_sha256=sha(__file__), wrapper_sha256=sha(os.path.join(HERE, 'certlib.py')),
                constants={k: str(Q(v)) for k, v in ch.items()}, compiler=comp, flags=FLAGS, machine=platform.system() + ' ' + platform.machine(), taylor_degree=L.K, N=N,
                slabs_M9_spread=spread, signal_step=str(Q(dt)), signal_strips=strips, slab_at_tau_b=str(Q(d)))
    exact = exact_statements(o)
    print(json.dumps(head, indent=0), '\nexact', exact, flush=True)
    J = {k: v for k, v in jobs(N, tb, dt, strips, d, spread).items() if only is None or any(x in k.split() for x in only.split(','))}
    rec = os.path.join(out, 'main.json')
    old = []
    if os.path.exists(rec):  # a finished job is used again only if data, programs, constants and the call are the same
        z = json.load(open(rec))
        call = {(n, i): json.loads(json.dumps([c[0], *c[1]])) for n, l in J.items() for i, c in enumerate(l)}
        if all(z.get(k) == head[k] for k in ('data_sha256', 'source_sha256', 'driver_sha256', 'wrapper_sha256', 'constants')):
            old = [r for r in z['results'] if r['code'] == 0 and ((r['part'], r['i']) not in call if only and r['part'] not in J else call.get((r['part'], r['i'])) == r['call'])]
    done = {(r['part'], r['i']) for r in old}
    todo = [(fn, n, i, *c, ch, lib) for n, l in J.items() for i, c in enumerate(l) if (n, i) not in done]
    res = old
    t0 = time.time()
    print(f'{len(old)} jobs taken from the stored record, {len(todo)} to do', flush=True)
    with ProcessPoolExecutor(int(procs)) as ex:
        for k, r in enumerate(ex.map(job, todo)):
            res.append(r)
            if r['code']:
                print(r['part'], r['i'], f'NOT PROVED (code {r["code"]}) at {r.get("failed_at")}', f'{time.time()-t0:.0f}s', flush=True)
            elif k % 32 == 0:
                print(f'... {k+1} of {len(todo)} jobs, {time.time()-t0:.0f}s', flush=True)
            if k % 8 == 0 or r['seconds'] > 5:
                json.dump(dict(head, exact=exact, results=res), open(rec, 'w'))
    ok = all(exact.values())
    summ = {}
    for n, l in J.items():
        q = [r for r in res if r['part'] == n]
        good = sorted(r['i'] for r in q if r['code'] == 0) == list(range(len(l)))
        ok &= good
        z = summ[n] = dict(proved=good, jobs=len(l), failed=sum(r['code'] != 0 for r in q), boxes=sum(r['boxes'] for r in q), evaluations=sum(r['evaluations'] for r in q), slack=min(r['slack'] for r in q), cpu_seconds=round(sum(r['seconds'] for r in q), 1))
        line = [f'{n:32s}', 'PROVED    ' if good else 'NOT PROVED', 'boxes', z['boxes'], 'evaluations', z['evaluations'], 'smallest slack %.2e' % z['slack'], 'cpu s', z['cpu_seconds']]
        if n.startswith('M13') and good:
            line.append(f"tau_e<={max(r['tau_e_at_most'] for r in q)}, R_o>={min(r['R_o_at_least_until_then'] for r in q):.4f} until then, {sum(len(r['chain']) for r in q)} steps")
        print(*line)
    tm = times(L) if only is None else None
    json.dump(dict(head, exact=exact, enclosures_of_constants=enc, times=tm, summary=summ, all_proved=ok, wall_seconds=round(time.time() - t0), results=res), open(rec, 'w'))
    print('times', tm)
    print(('ALL CONDITIONS M1 TO M16 ARE PROVED' if only is None else 'ALL CONDITIONS ASKED FOR ARE PROVED') if ok else 'NOT ALL PROVED', 'for', os.path.basename(fn), 'data', head['data_sha256'][:16], 'wall %.0f s' % (time.time() - t0), flush=True)
    return ok


if __name__ == '__main__':
    sys.exit(0 if main(sys.argv[1], **dict(x.split('=', 1) for x in sys.argv[2:])) else 1)
