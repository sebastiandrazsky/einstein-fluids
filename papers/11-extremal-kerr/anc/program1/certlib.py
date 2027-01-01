"""Wrapper of cert.cpp and reader of the data files.  load(file) gives (degrees, parameters, X, constants); all numbers are exact doubles, and b0 is replaced by the double rb nearest to sqrt(b0)."""
import numpy as np, ctypes, os, re, json, hashlib, math
from fractions import Fraction as Q
HERE = os.path.dirname(os.path.abspath(__file__))
D_ = ctypes.POINTER(ctypes.c_double)
I_ = ctypes.POINTER(ctypes.c_int)
cd = ctypes.c_double
ci = ctypes.c_int
DEG = ('nr', 'nc', 'nt', 'nqo', 'nqi', 'nte', 'ntw', 'nqs', 'tri')
PAR = ('a', 'm', 'R0', 'R1', 'r0', 'r1', 'rb', 'Ascale')

def p(a):
    return a.ctypes.data_as(D_)
# names in the data files; tau_b is a number, the others are multiples of the mass m
CON = ('tau_b', 'v_star', 'r_a', 'r_c', 'v_c', 'v_1')

def raw(fn):
    return json.load(open(fn))

def load(fn):
    z = raw(fn)
    h = float.fromhex
    d = {k: h(x) for k, x in z['parameters'].items()}
    d['rb'] = math.sqrt(d['b0'])
    ch = dict(zip(('taub', 'vstar', 'ra', 'rc', 'vc', 'v1'), [Q(z['constants'][k]) for k in CON]))
    ch['taub'] = float(ch['taub'])
    assert Q(ch['taub']) == Q(z['constants']['tau_b'])
    return (np.array([int(z['degrees'][k]) for k in DEG], dtype=np.int32), np.array([d[k] for k in PAR]), np.array([h(x) for x in z['X']], dtype=float), ch)

def save(fn, o, ch):
    """writes an object with (changed) numbers as a data file; used by the negative controls"""
    d = dict(zip(PAR, o[1]))
    b = d.pop('rb') ** 2
    assert math.sqrt(b) == o[1][6]
    d['b0'] = b
    json.dump(dict(name='control', degrees=dict(zip(DEG, map(int, o[0]))), parameters={k: float(x).hex() for k, x in d.items()}, constants=dict(zip(CON, [str(Q(ch[k])) for k in ('taub', 'vstar', 'ra', 'rc', 'vc', 'v1')])), settings={}, X=[float(x).hex() for x in o[2]]), open(fn, 'w'))

def choices(o):
    return dict(o[3])

def replace_once(s, old, new):
    """s with the text old (white space is ignored) replaced by new; old must occur exactly once"""
    hits = list(re.finditer('\\s*'.join((re.escape(c) for c in old if not c.isspace())), s))
    assert len(hits) == 1, (old, len(hits))
    return s[:hits[0].start()] + new + s[hits[0].end():]

def digest(o):
    return hashlib.sha256(','.join(map(str, o[0])).encode() + b'|' + o[1].astype('<f8').tobytes() + b'|' + o[2].astype('<f8').tobytes()).hexdigest()

class Lib:

    def __init__(s, path=None):
        s.L = L = ctypes.CDLL(path or os.path.join(HERE, 'cert.so'))
        L.setsol.argtypes = [I_, D_, D_, ci]
        L.setchoice.argtypes = [D_]
        L.choice.argtypes = [D_]
        L.choice.restype = None
        L.eval_interior.argtypes = [cd] * 6 + [D_, D_]
        L.eval_surface.argtypes = [ci] + [cd] * 4 + [D_]
        L.eval_extra.argtypes = [ci] + [cd] * 6 + [D_]
        L.eval_boundary.argtypes = [ci, ci] + [cd] * 4 + [D_]
        L.certify_volume.argtypes = [ci] + [cd] * 7 + [ci] * 3 + [D_]
        L.certify_surface.argtypes = [ci, ci, cd, cd, ci, ci, D_]
        L.ranges.argtypes = [ci] + [cd] * 4 + [ci, ci, D_]
        L.eval_elem.argtypes = [ci] + [cd] * 3 + [D_]
        L.eval_elem.restype = None
        L.slack_volume.argtypes = [ci] + [cd] * 7 + [D_, I_]
        L.slack_surface.argtypes = [ci, ci] + [cd] * 4 + [D_, I_]
        L.slack_volume.restype = L.slack_surface.restype = cd
        s.NC, s.NI, s.NS, s.K = (L.ncoef(), L.nint(), L.nsurf(), L.degree())
        s.mon = np.array([(a, b, c - a - b) for c in range(s.K + 1) for a in range(c, -1, -1) for b in range(c - a, -1, -1)])
        assert len(s.mon) == s.NC - 1

    def set(s, o):
        if s.L.setsol(o[0].ctypes.data_as(I_), p(o[1]), p(o[2]), len(o[2])):
            raise ValueError('data refused')
        s.par = [float(x) for x in o[1]]

    def setchoice(s, q):
        """numbers v*,r_a,r_c,v_c,v_1 as Fractions times m ; returns their enclosures and that of v_a"""
        z = np.array([float(x) for k in ('vstar', 'ra', 'rc', 'vc', 'v1') for x in (q[k].numerator, q[k].denominator)])
        k = s.L.setchoice(p(z))
        assert k == 0, 'choice refused'
        o = np.zeros(12)
        s.L.choice(p(o))
        return dict(zip(('vstar', 'ra', 'rc', 'vc', 'v1', 'va'), o.reshape(6, 2).tolist()))

    def interior(s, t, u, X, ht=0, hu=0, hX=0):
        a = np.zeros((s.NI, s.NC))
        f = np.zeros((4, 4))
        k = s.L.eval_interior(t, u, X, ht, hu, hX, p(a), p(f))
        return (a if k == 0 else a * np.nan, f)

    def surface(s, sd, t, X, ht=0, hX=0):
        a = np.zeros((s.NS, s.NC))
        s.L.eval_surface(sd, t, X, ht, hX, p(a))
        return a

    def extra(s, kind, t, u, X, ht=0, hu=0, hX=0):
        a = np.zeros((5, s.NC))
        k = s.L.eval_extra(kind, t, u, X, ht, hu, hX, p(a))
        return a if k == 0 else a * np.nan

    def elem(s, op, c0, c1, c2):
        a = np.zeros((1, s.NC))
        s.L.eval_elem(op, c0, c1, c2, p(a))
        return a

    def boundary(s, kind, sd, t, X, ht=0, hX=0):
        a = np.zeros((s.NS, s.NC))
        n = s.L.eval_boundary(kind, sd, t, X, ht, hX, p(a))
        return a[:n]

    def slack(s, kind, *b, speed=0.0):
        w = np.zeros(3)
        k = ci(0)
        v = s.L.slack_volume(kind, speed, *b, p(w), ctypes.byref(k))
        return (v, w, k.value)

    def slack2(s, kind, sd, *b):
        w = np.zeros(3)
        k = ci(0)
        v = s.L.slack_surface(kind, sd, *b, p(w), ctypes.byref(k))
        return (v, w, k.value)

    def volume(s, kind, t0, t1, p0=0.0, p1=1.0, x0=0.0, x1=1.0, speed=0.0, np_=8, nx=8, maxdepth=40):
        r = np.zeros(12)
        k = s.L.certify_volume(kind, t0, t1, p0, p1, x0, x1, speed, np_, nx, maxdepth, p(r))
        return (k, r)

    def layer(s, kind, sd, t0, t1, nx=16, maxdepth=40):
        r = np.zeros(12)
        k = s.L.certify_surface(kind, sd, t0, t1, nx, maxdepth, p(r))
        return (k, r)

    def ranges(s, sd, t0, t1, x0=0.0, x1=1.0, nt=1, nx=32):
        r = np.zeros(8)
        k = s.L.ranges(sd, t0, t1, x0, x1, nt, nx, p(r))
        assert k == 0, 'no enclosure'
        return dict(zip(('R', 'V', 'w', 'what'), r.reshape(4, 2).tolist()))

    def pol(s, o, D):
        return (o[:, :-1] @ np.prod(np.asarray(D)[None, :] ** s.mon, 1), o[:, -1])
