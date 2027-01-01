"""interval.py FILE dm=P/Q [out=DIR] [procs=2] [N=64] [taub= vstar= ...]: the conditions M1 to M16 for ALL m in the closed interval [m0-dm,m0+dm] at once (m0: the double of the file), with the same
coefficients X, a, R0,R1,r0,r1,rb,Ascale, and v*,r_a,r_c,v_c,v_1 the same rational multiples of the variable m.   da=P/Q instead of dm=P/Q: the same for a in [a0-da,a0+da] with m=m0 fixed.
Method: cert_iv.cpp = cert.cpp with one more variable l in [-1,1] in the Taylor models (total degree still <=4), and m=m0+dm*l (or a=a0+da*l).  The boxes are those of (tau,u,X); every box is tested for all l together.
The replacements are the list SUB below, nothing else changes; each must fit exactly, and no other use of a or m may be left.
interval.py test FILE dm=P/Q [N=6] : containment test against 50 digits, with m (or a) at random points and at the ends of the interval."""
import sys, os, json, re
from fractions import Fraction as Q
import certlib, certify
from certlib import *
SRC_IV = os.path.join(HERE, 'cert_iv.cpp')
SO_IV = os.path.join(HERE, 'cert_iv.so')
# old text, new text
SUB = [
    ('NC=(KD+1)*(KD+2)*(KD+3)/6;', 'NC=(KD+1)*(KD+2)*(KD+3)*(KD+4)/24;'),
    ('struct Ind{int e[NC][3],dg[NC],id[KD+1][KD+1][KD+1],', 'struct Ind{int e[NC][4],dg[NC],id[KD+1][KD+1][KD+1][KD+1],'),
    ('for(int b=d-a;b>=0;b--){int c=d-a-b;e[n][0]=a;e[n][1]=b;e[n][2]=c;dg[n]=d;id[a][b][c]=n;n++;}', 'for(int b=d-a;b>=0;b--)for(int c=d-a-b;c>=0;c--){int l=d-a-b-c;e[n][0]=a;e[n][1]=b;e[n][2]=c;e[n][3]=l;dg[n]=d;id[a][b][c][l]=n;n++;}'),
    ('id[e[i][0]+e[j][0]][e[i][1]+e[j][1]][e[i][2]+e[j][2]]:-1', 'id[e[i][0]+e[j][0]][e[i][1]+e[j][1]][e[i][2]+e[j][2]][e[i][3]+e[j][3]]:-1'),
    ('IN.id[j][IN.e[i][1]][IN.e[i][2]]', 'IN.id[j][IN.e[i][1]][IN.e[i][2]][IN.e[i][3]]'),
    ('struct Side{int nq;double a,M,R0,R1,rho;std::vector<double> E,nuS,omS;};', 'struct Side{int nq;double a,M,R0,R1,rho;std::vector<double> E,nuS,omS;double da=0,dM=0;};\nstatic T am(const Side&q){T t(q.a);t.c[4]=q.da;return t;} static T mm(const Side&q){T t(q.M);t.c[4]=q.dM;return t;}'),
    ('// binomials, Chebyshev', 'extern "C" int setiv(double da,double dm){if(!(da>=0&&dm>=0&&std::isfinite(da+dm)&&(da==0||dm==0)))return 1;S.sd[0].da=da;S.sd[1].dM=dm;return 0;}\n// binomials, Chebyshev'),
    ('S.sd[1]={dg[4],0.0,pr[1],pr[4],pr[5],pr[6],{},{},{}}', 'S.sd[1]={dg[4],0.0,pr[1],pr[4],pr[5],pr[6],{},{},{},0,0}'),
    ('S.sd[0]={dg[3],pr[0],1.0,pr[2],pr[3],1.0,{},{},{}}', 'S.sd[0]={dg[3],pr[0],1.0,pr[2],pr[3],1.0,{},{},{},0,0}'),
    ('typedef J2<T> B;', 'typedef J2<T> B;\nstatic B operator*(const T&s,const B&b){B r;for(int i=0;i<6;i++)r.c[i]=s*b.c[i];return r;}\nstatic J3<T> operator*(const T&s,const J3<T>&b){J3<T> r;for(int i=0;i<10;i++)r.c[i]=s*b.c[i];return r;}'),
    ('static void basefn(double a,double M,', 'static void basefn(const T&a,const T&M,'),
    ('a2.c[0]=T(I(a)*I(a));', 'a2.c[0]=a*a;'),
    ('basefn(S.sd[sd].a,S.sd[sd].M,', 'basefn(am(S.sd[sd]),mm(S.sd[sd]),'),
    ('const Side&Q=S.sd[sd];double a=Q.a,sg=', 'const Side&Q=S.sd[sd];const T a=am(Q);double sg='),
    ('asq=T(I(a)*I(a))', 'asq=a*a'),
    ('(2.0*Q.M)*(r2*r)', '(2.0*mm(Q))*(r2*r)'),
    ('(6.0*Q.M)*(r2*dr[k])', '(6.0*mm(Q))*(r2*dr[k])'),
    ('A.c[0]=scale(Q.a,p)', 'A.c[0]=am(Q)*p'),
    ('M=T(Q.M);', 'M=mm(Q);'),
    ('T(2.0*Q.M)', '2.0*mm(Q)'),
    ('T M(S.sd[1].M),i=inv(R-M)', 'T M=mm(S.sd[1]),i=inv(R-M)'),
    ('T(I(S.sd[1].M)*I(S.sd[1].M))', '(mm(S.sd[1])*mm(S.sd[1]))'),
    ('m2(2.0*S.sd[1].M);', 'm2=2.0*mm(S.sd[1]);'),
    ('static struct{I vs,ra,rc,vc,v1,va,m;} CH;', 'static struct{T vs,ra,rc,vc,v1,va,m;} CH;'),
    ('I m(S.sd[1].M);auto f=[&](int k){return I(z[2*k])*m*inv(I(z[2*k+1]));};', 'T m=mm(S.sd[1]);auto f=[&](int k){return m*T(I(z[2*k])*inv(I(z[2*k+1])));};'),
    ('T v=vstar(T(CH.ra));double e=v.r;CH.va=I(dn(v.c[0]-e),up(v.c[0]+e));for(int i=1;i<NC;i++)if(v.c[i]!=0)return 1;return std::isfinite(CH.va.l+CH.va.h)?0:1;', 'CH.va=vstar(CH.ra);const T&v=CH.va;for(int i=1;i<NC;i++)if(v.c[i]!=0&&IN.e[i][3]!=IN.dg[i])return 1;return std::isfinite(v.norm()+v.r)?0:1;'),
    ('I q[6]={CH.vs,CH.ra,CH.rc,CH.vc,CH.v1,CH.va};for(int i=0;i<6;i++){z[2*i]=q[i].l;z[2*i+1]=q[i].h;}', 'T q[6]={CH.vs,CH.ra,CH.rc,CH.vc,CH.v1,CH.va};for(int i=0;i<6;i++){z[2*i]=low(q[i]);z[2*i+1]=-low(-q[i]);}'),
]
# four variables: tau, u, X, l
# a and m as models with the variable l
# the numbers chosen by hand are multiples of m: models with the variable l

def source():
    s = open(os.path.join(HERE, 'cert.cpp')).read()
    for a, b in SUB:
        s = replace_once(s, a, b)
    left = re.findall('(?:Q|sd\\[\\w+\\])\\.(?:a|M)\\b', s)
    assert not left, left
    return s

class LibIV(certlib.Lib):

    def __init__(s, path=None):
        try:
            super().__init__(path or SO_IV)
        except AssertionError:
            # the list of monomials there is for three variables
            pass
        s.mon = np.array([(a, b, c, d - a - b - c) for d in range(s.K + 1) for a in range(d, -1, -1) for b in range(d - a, -1, -1) for c in range(d - a - b, -1, -1)])
        assert len(s.mon) == s.NC - 1
        s.L.setiv.argtypes = [cd, cd]

    def setchoice(s, q):
        da, dm = (float(q.get(k, 0)) for k in ('da', 'dm'))
        assert Q(da) == Q(q.get('da', 0)) and Q(dm) == Q(q.get('dm', 0)), 'da, dm must be doubles'
        assert s.L.setiv(da, dm) == 0, 'one of da, dm must be 0'
        return super().setchoice(q)
_b = certify.build

def build():
    s = source()
    if not os.path.exists(SRC_IV) or open(SRC_IV).read() != s:
        open(SRC_IV, 'w').write(s)
    return _b(SRC_IV, SO_IV)
# done at import, so also in the worker processes
certify.Lib = LibIV
certify.SRC = SRC_IV
certify.build = build

def test(fn, da='0', dm='0', N=6, seed=11, built=False):
    # a box without enclosure (nan) is refused by the certificate, so it is counted, not an error; the gap is sampled near tau=0 only, as in certtest.py
    import random, certtest as C
    F = C.F
    built or build()
    L = LibIV()
    o = load(fn)
    rnd = random.Random(seed)
    bad = none = 0
    mx = {}
    ch = dict(choices(o), da=Q(da), dm=Q(dm))
    L.set(o)
    L.setchoice(ch)
    for it in range(N):
        l = rnd.choice((-1.0, 1.0)) if it % 2 else rnd.uniform(-1, 1)
        s = C.sol50(fn, o)
        s.a += F(l) * F(float(Q(da)))
        s.m += F(l) * F(float(Q(dm)))
        for kind in (None, 0, 1, 'b0', 'b1', 'c3', 'c4', 1.5, 2, 3, 4):
            h = 10 ** rnd.uniform(-3.5, -1.8)
            c = [rnd.random() * 0.96 + 0.02 for _ in range(3)]
            D = [rnd.uniform(-1, 1) for _ in range(3)] if it % 4 else [rnd.choice((-1.0, 1.0)) for _ in range(3)]
            if kind in (3, 'c3'):
                c[0] = 2 ** (-10) * rnd.random()
                h = min(h, 0.002)
            if kind in (4, 'c4'):
                c[0] = float(ch['taub'])
            P = [F(c[i]) + F(h) * F(D[i]) for i in range(3)]
            if kind is None:
                a, Fr = L.interior(*c, h, h, h)
                ref = C.ref_int(s, *P, Fr)
            elif kind in (0, 1):
                D[2] = 0.0
                a = L.surface(kind, c[0], c[1], h, h)
                ref = C.ref_surf(s, kind, P[0], P[1])
            elif isinstance(kind, str):
                D[2] = 0.0
                k = int(kind[1])
                a = L.boundary(0, k, c[0], c[1], h, h) if kind[0] == 'b' else L.boundary(k, 1, c[0], c[1], h, h)
                ref = C.ref_boundary(s, k, P[0], P[1], ch) if kind[0] == 'b' else C.ref_conds(s, k, P[0], P[1], ch)
            else:
                k = int(kind)
                a = L.extra(k, *c, h, h, h)
                ref = C.ref_spheres(s, *P) if k == 1 else C.ref_cuts(s, k, *P, ch)
                if k > 2:
                    ref.pop()
                a = a[:len(ref)]
            if np.isnan(a).any():
                none += 1
                print('no enclosure (box refused)', kind, c, h, l, flush=True)
                continue
            e, r, ok, q = C.compare(L, a, D + [l], ref)
            bad += not ok
            mx[str(kind)] = max(mx.get(str(kind), 0), q)
            if not ok:
                print('NOT CONTAINED', kind, c, h, l, np.where(e > r + 1e-13)[0], flush=True)
    print(fn, f'a={float(o[1][0])}+-{da}, m={float(o[1][1])}+-{dm}: boxes', 11 * N, 'without enclosure', none, 'not contained', bad, 'largest error/radius', {k: round(float(v), 3) for k, v in mx.items()})
    return bad
if __name__ == '__main__':
    if sys.argv[1] == 'test':
        kw = dict((x.split('=', 1) for x in sys.argv[3:]))
        kw['N'] = int(kw.get('N', 6))
        sys.exit(1 if test(sys.argv[2], **kw) else 0)
    fn = sys.argv[1]
    kw = dict((x.split('=', 1) for x in sys.argv[2:]))
    kw.setdefault('da', '0')
    kw.setdefault('dm', '0')
    kw.setdefault('out', os.path.join(HERE, 'out', os.path.splitext(os.path.basename(fn))[0] + '_interval'))
    ok = certify.main(fn, **kw)
    # statements with m that certify.py makes for the single number m0
    o = load(fn)
    a0, m0, r1 = (Q(float(o[1][i])) for i in (0, 1, 5))
    da, dm = (Q(kw['da']), Q(kw['dm']))
    rec = os.path.join(kw['out'], 'main.json')
    z = json.load(open(rec))
    x = [Q(float(r['spread'])) for r in z['results'] if r['part'] == 'M9b spread']
    e = dict(M9b_spread_below_m0_minus_dm=bool(x) and max(x) * (1 + Q(1, 2 ** 40)) < m0 - dm, r1_below_2m=r1 < 2 * (m0 - dm), m_between_0_and_1=0 < m0 - dm and m0 + dm < 1)
    z['interval'] = dict(a=[str(a0 - da), str(a0 + da)], m=[str(m0 - dm), str(m0 + dm)], exact=e)
    z['times'] = 'for m0 only: ' + str(z.get('times'))
    json.dump(z, open(rec, 'w'))
    print('interval', z['interval'], flush=True)
    sys.exit(0 if ok and all(e.values()) else 1)
