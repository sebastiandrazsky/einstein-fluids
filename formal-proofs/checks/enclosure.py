"""Arithmetic with error bounds for 10_singular_sphere.py.

TM:   a polynomial in Chebyshev form on [-1,1]^2 plus a remainder bound e. All rounding errors are bounded by the standard model
      |fl(x op y) - (x op y)| <= u |x op y|, u = 2^-53. Assumed about the library: exp and log of numpy have a relative error of at
      most 8u, and the arithmetic follows the IEEE standard (double precision, rounding to nearest).
I:    intervals with outward rounding (vectors of intervals, one entry for each cell).  Du: an interval with an interval gradient.
Jet:  Taylor series in one direction with entries TM or Du.
Phi_generic: the right sides Phi, Psi of the label equations (4.10) of paper 2, for entries TM, Du or Jet, in the order
      (A, R_+, X, r, m, B, R_-, Y) of sonic.py. They are the formulas of sonic.PhiPsi, written for these types.
Const: a real constant v with an error bound."""
import numpy as np
from sonic import Cheb, AMP, R0, WW
u=2.0**-53; UP=1+1e-11
def l1(p): return float(np.sum(np.abs(p)))*UP
class TM:
    """sum p_ij T_i(x)T_j(y) + remainder, |remainder|<=e on [-1,1]^2; p has fixed shape"""
    __slots__=('p','e')
    def __init__(s,p,e=0.): s.p=np.array(p,float); s.e=float(e)
    def __add__(s,o):
        if isinstance(o,TM): p=s.p+o.p; return TM(p,(s.e+o.e+u*l1(p))*UP)
        p=s.p.copy(); p[0,0]+=o; return TM(p,(s.e+u*(abs(p[0,0])+abs(o)))*UP)
    __radd__=__add__
    def __neg__(s): return TM(-s.p,s.e)
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if isinstance(o,TM):
            P=l1(s.p);Q=l1(o.p); F,nt=cheb_mul(s.p,o.p); n1,n2=s.p.shape; r=F[:n1,:n2].copy(); F[:n1,:n2]=0
            return TM(r,(l1(F)+P*o.e+Q*s.e+s.e*o.e+1.01*nt*u*P*Q)*UP)
        # float constant (treated as exact unless given as Const)
        if isinstance(o,Const): return TM(s.p*o.v,(s.e*(abs(o.v)+o.e)+(u*abs(o.v)+o.e)*l1(s.p))*UP)
        return TM(s.p*o,(s.e*abs(o)+u*abs(o)*l1(s.p))*UP)
    __rmul__=__mul__
    def rng(s):
        rad=(l1(s.p)-abs(s.p[0,0]))*UP+s.e+4*u*abs(s.p[0,0])+1e-300; return s.p[0,0]-rad,s.p[0,0]+rad
    def sup(s): return l1(s.p)+s.e
_mc={}
def _tab(n):
    """T_k T_m=(T_{k+m}+T_{|k-m|})/2: index tables and row matrix"""
    if n not in _mc:
        k,l=np.meshgrid(np.arange(n),np.arange(2*n-1),indexing='ij'); f=lambda i,ok: np.where(ok&(i>=0)&(i<n),i,n)
        S=np.zeros((2*n-1,n*n))
        for i in range(n):
            for j in range(n): S[i+j,i*n+j]+=.5; S[abs(i-j),i*n+j]+=.5
        _mc[n]=(f(l-k,True),f(k-l,True),f(k+l,l>0),S)
    return _mc[n]
def cheb_mul(p,q):
    """all coefficients of the product; every coefficient is a sum in which each term passes through at most
    3+n2+2 n1+4 roundings (zero terms are exact), so the l1 norm of the error is <= nt u |p|_1 |q|_1"""
    n1,n2=p.shape; I1,I2,I3,_=_tab(n2); S=_tab(n1)[3]; qq=np.concatenate([q,np.zeros((n1,1))],1)
    Mj=.5*(qq[:,I1]+qq[:,I2]+qq[:,I3])                      # (j,k,l): T_k q_j -> T_l
    R=(p@Mj.transpose(1,0,2).reshape(n2,-1)).reshape(n1*n1,2*n2-1)      # rows (i,j)
    return S@R,2*n1+n2+10
class Const:
    """real constant v with |true-v|<=e"""
    def __init__(s,v,e=None): s.v=float(v); s.e=4*u*abs(v) if e is None else e
    def __mul__(s,o):
        if isinstance(o,TM): return o*s
        if isinstance(o,Const): v=s.v*o.v; return Const(v,(abs(s.v)*o.e+abs(o.v)*s.e+s.e*o.e+u*abs(v))*UP)
        return Const(s.v*o,(s.e*abs(o)+u*abs(s.v*o))*UP)
    __rmul__=__mul__
_cache={}
def nodes(n):
    if n not in _cache:
        ch=Cheb(n) if n>1 else None
        if n==1: _cache[n]=(np.zeros(1),np.ones((1,1)),np.ones((1,1)),np.zeros((1,1)))
        else:
            D=np.zeros((n,n))
            for k in range(n):
                for j in range(k+1,n,2): D[k,j]=2*j
            D[0]*=.5; _cache[n]=(ch.x,ch.T,ch.Ti,D)
    return _cache[n]
def values(p):
    x1,T1,_,_=nodes(p.shape[0]); x2,T2,_,_=nodes(p.shape[1]); return T1@p@T2.T
def fit(v):
    _,_,I1,_=nodes(v.shape[0]); _,_,I2,_=nodes(v.shape[1]); return I1@v@I2.T
def deriv(t,ax):
    """derivative of the polynomial part (remainder must be handled by the caller); returns TM with rounding error"""
    p=t.p if isinstance(t,TM) else t; D=nodes(p.shape[ax])[3]
    q=D@p if ax==0 else p@D.T; r=D@np.abs(p) if ax==0 else np.abs(p)@D.T
    return TM(q,(p.shape[ax]+2)*u*l1(r))
def center(p):
    x=np.array([1.,0,-1,0]*(max(p.shape)//4+1)); return float(x[:p.shape[0]]@p@x[:p.shape[1]]),4*max(p.shape)**2*u*l1(p)
def low(t): return t.rng()[0]
def tinv(t):
    q=TM(fit(1/values(t.p))); d=(t*q-1.).sup(); assert d<.5; return TM(q.p,l1(q.p)*d/(1-d)*UP)
    # |q-1/g|=|1-g q|/|g|, 1/|g|<=|q|/(1-d)
def tsqrt(t):
    q=TM(fit(np.sqrt(values(t.p)))); d=(q*q-t).sup(); lo=low(q); assert lo>0; return TM(q.p,d/lo*UP)
def texp(t):
    pp=TM(t.p); q=TM(fit(np.exp(values(t.p)))); d=0.
    for ax in (0,1):
        if t.p.shape[ax]>1: d+=(deriv(q,ax)-deriv(pp,ax)*q).sup()
    lo,hi=pp.rng(); c0,e0=center(t.p); q0,eq=center(q.p); r0=abs(q0-np.exp(c0))+eq+np.exp(c0)*(8*u+1.1*e0)   # error at the centre
    # h=q e^{-p}: |h-1|<=|q0-e^{c0}|e^{-c0}+d sup e^{-p}
    err=np.exp(hi)*(r0*np.exp(-c0)+d*np.exp(-lo))*1.0000001
    return TM(q.p,(err+np.exp(hi)*np.expm1(t.e)*1.0000001)*UP)
def tlog(t):
    pp=TM(t.p); q=TM(fit(np.log(values(t.p)))); d=0.; lo=low(pp); assert lo>0
    for ax in (0,1):
        if t.p.shape[ax]>1: d+=(deriv(q,ax)*pp-deriv(pp,ax)).sup()
    c0,e0=center(t.p); q0,eq=center(q.p)
    return TM(q.p,(abs(q0-np.log(c0))+eq+8*u*(1+abs(np.log(c0)))+1.1*e0/c0+d/lo+t.e/(lo-t.e))*UP)
# ---- interval numbers with derivatives (vector of cells) for the Lipschitz matrices -----------------------------
dn=lambda x: np.nextafter(x,-np.inf); up=lambda x: np.nextafter(x,np.inf)
class I:
    __slots__=('l','h')
    def __init__(s,l,h=None): s.l=np.asarray(l,float); s.h=s.l if h is None else np.asarray(h,float)
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I(dn(s.l+o.l),up(s.h+o.h))
    __radd__=__add__
    def __neg__(s): return I(-s.h,-s.l)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(o)))
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if isinstance(o,Const): o=I(o.v-o.e*1.01,o.v+o.e*1.01)
        o=o if isinstance(o,I) else I(o); q=np.array(np.broadcast_arrays(s.l*o.l,s.l*o.h,s.h*o.l,s.h*o.h)); return I(dn(q.min(0)),up(q.max(0)))
    __rmul__=__mul__
    def inv(s): assert np.all(s.l>0); return I(dn(1/s.h),up(1/s.l))
    def exp(s): return I(np.exp(s.l)*(1-1e-15),np.exp(s.h)*(1+1e-15))
    def sqrt(s): assert np.all(s.l>0); return I(dn(np.sqrt(s.l)),up(np.sqrt(s.h)))
    def mag(s): return np.maximum(abs(s.l),abs(s.h))
class Du:
    """interval value and interval gradient (8 components, list; None=0)"""
    def __init__(s,v,g): s.v=v; s.g=g
    def _un(s,v,f): return Du(v,[None if x is None else x*f for x in s.g])
    def __add__(s,o):
        if not isinstance(o,Du): return Du(s.v+o,s.g)
        return Du(s.v+o.v,[b if a is None else (a if b is None else a+b) for a,b in zip(s.g,o.g)])
    __radd__=__add__
    def __neg__(s): return Du(-s.v,[None if x is None else -x for x in s.g])
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if not isinstance(o,Du): return s._un(s.v*o,o)
        a=[None if x is None else x*o.v for x in s.g]; b=[None if x is None else x*s.v for x in o.g]
        return Du(s.v*o.v,[y if x is None else (x if y is None else x+y) for x,y in zip(a,b)])
    __rmul__=__mul__
class Jet:
    """truncated Taylor series in one direction: x.c[k]=d^k x/k!, entries TM or Du"""
    def __init__(s,c): s.c=list(c)
    def __add__(s,o):
        if isinstance(o,Jet): return Jet([a+b for a,b in zip(s.c,o.c)])
        return Jet([s.c[0]+o]+s.c[1:])
    __radd__=__add__
    def __neg__(s): return Jet([-a for a in s.c])
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if not isinstance(o,Jet): return Jet([a*o for a in s.c])
        r=[]
        for k in range(min(len(s.c),len(o.c))):
            t=s.c[0]*o.c[k]
            for i in range(1,k+1): t=t+s.c[i]*o.c[k-i]
            r.append(t)
        return Jet(r)
    __rmul__=__mul__
def jinv(x):
    q=[ginv(x.c[0])]
    for k in range(1,len(x.c)):
        t=x.c[1]*q[k-1]
        for i in range(2,k+1): t=t+x.c[i]*q[k-i]
        q.append(-(q[0]*t))
    return Jet(q)
def jexp(x):
    e=[gexp(x.c[0])]
    for k in range(1,len(x.c)):
        t=x.c[1]*e[k-1]
        for i in range(2,k+1): t=t+x.c[i]*e[k-i]*float(i)
        e.append(t if k==1 else t*Const(1/k))
    return Jet(e)
def jsqrt(x):
    q=[gsqrt(x.c[0])]; h=ginv(q[0])*.5
    for k in range(1,len(x.c)):
        t=x.c[k]
        for i in range(1,k): t=t-q[i]*q[k-i]
        q.append(t*h)
    return Jet(q)
def jlog(x):
    l=[tlog(x.c[0])]; ia=ginv(x.c[0])
    for k in range(1,len(x.c)):
        t=x.c[k]
        for i in range(1,k): t=t-l[i]*x.c[k-i]*Const(i/k)
        l.append(t*ia)
    return Jet(l)
def ginv(x):
    if isinstance(x,TM): return tinv(x)
    if isinstance(x,Jet): return jinv(x)
    r=x.v.inv(); return x._un(r,-(r*r))
def gexp(x):
    if isinstance(x,TM): return texp(x)
    if isinstance(x,Jet): return jexp(x)
    r=x.v.exp(); return x._un(r,r)
def gsqrt(x):
    if isinstance(x,TM): return tsqrt(x)
    if isinstance(x,Jet): return jsqrt(x)
    r=x.v.sqrt(); return x._un(r,r.inv()*.5)
c_=Const(1/np.sqrt(3.)); c2_=Const(2/np.sqrt(3.)); c4_=Const(4/np.sqrt(3.)); P4=Const(4*np.pi); P43=Const(4*np.pi/3)
def F_grad(Rp,Rm,r,m,grad=True):
    psi=(Rp+Rm)*.5; ep=gexp(psi); em=gexp(-psi); sh=(ep-em)*.5; ch=(ep+em)*.5; E=gexp((Rp-Rm)*c2_)     # 4c l = 2c (Rp-Rm) = (2/sqrt3)(Rp-Rm)
    ir=ginv(r); mr=m*ir; f=1.-mr*2.; s=gsqrt(f); is_=ginv(s); mr2=mr*ir; rE=r*E; al=mr2+rE*P43; be=mr2-rE*P4
    out=[]; k=sh*ir*s*c2_
    for sg in (1.,-1.):
        core=ch*al+sh*be*c_*sg; F=-(core*is_)-k*sg
        if not grad: out.append((F,)); continue
        Fpsi=-((sh*al+ch*be*c_*sg)*is_)-ch*ir*s*c2_*sg
        Fl=-((ch*P43-sh*(c_*P4)*sg)*rE*c4_*is_)
        is3=is_*is_*is_; mr3=mr2*ir
        Fr=-((ch*(E*P43-mr3*2.)+sh*(-(E*P4)-mr3*2.)*c_*sg)*is_)+core*is3*mr2-sh*c2_*sg*(mr2*ir*is_-s*ir*ir)
        Fm=-((ch+sh*c_*sg)*ir*ir*is_)-core*is3*ir+sh*c2_*sg*is_*ir*ir
        out.append((F,(Fpsi+Fl)*.5,(Fpsi-Fl)*.5,Fr,Fm))
    return out[0],out[1],s*sh,s*ch,E
def Phi_generic(Z):
    A,Rp,X,r,m,B,Rm,Y=Z
    Fp,Fq,U,G,E=F_grad(Rp,Rm,r,m); ir=ginv(r)
    AFq=A*Fq[0]; BFp=B*Fp[0]; la2=X-AFq; lb2=BFp-Y; hAB=U*ir*2.*A*B      # la2=2 l_a, lb2=2 l_b
    M2=c_; N2=Const(.5/np.sqrt(3.))                                        # M/2, N/2
    Ab=-(lb2*A*M2)-la2*B*N2-hAB; Ba=-(lb2*A*N2)-la2*B*M2-hAB
    cG=G*c_; ra=A*(U-cG); rb=B*(U+cG); r2E=r*r*E; q1=U*Const(4*np.pi/3); q2=cG*P4
    ma=-(r2E*A*(q1+q2)); mb=r2E*B*(q2-q1)
    Xb=Ba*Fp[0]+B*(Fp[1]*X+Fp[2]*AFq+Fp[3]*ra+Fp[4]*ma)
    Ya=Ab*Fq[0]+A*(Fq[1]*BFp+Fq[2]*Y+Fq[3]*rb+Fq[4]*mb)
    return [Ab,BFp,Xb,rb,mb,Ba,AFq,Ya]
def lipschitz(lo,hi):
    """lo,hi: (8,ncell). returns sup |dPhi_i/dZ_j| (8,8,ncell)"""
    nc=lo.shape[1]; Z=[Du(I(lo[k],hi[k]),[I(np.ones(nc)) if j==k else None for j in range(8)]) for k in range(8)]
    P=Phi_generic(Z); L=np.zeros((8,8,nc))
    for i in range(8):
        for j in range(8):
            if P[i].g[j] is not None: L[i,j]=P[i].g[j].mag()
    return L

# ---- the data on t = 0 and the closed form of the solution in the static regions ------------------------------
def lin(lo,hi,n,shape='x'):
    """TM of the coordinate itself, x or y direction"""
    p=np.zeros((n,1)) if shape=='x' else np.zeros((1,n)); p[0,0]=.5*(lo+hi);
    if shape=='x': p[1,0]=.5*(hi-lo)
    else: p[0,1]=.5*(hi-lo)
    return TM(p,4*u*max(abs(lo),abs(hi)))
def bump_tm(lo,hi,n):
    """1D TMs of beta(z) and beta'(z)=-2 z h, h=beta/(1-z^2)^2 on r in [lo,hi]"""
    zl,zh=(lo-R0)/WW,(hi-R0)/WW; flip=zl<-1e-9 and zh<1e-9
    if flip: zl,zh=-zh,-zl
    z=TM(lin(zl,zh,n).p,1e-15)                      # rounding of the edges is absorbed here
    if min(abs(zl),abs(zh))<.75:      # else 2z^2>1, needed in the comparison argument below
        v=tinv(1.-z*z); g=texp(1.-v); h=v*v*g
    else:
        x=nodes(n)[0]; zz=.5*(zl+zh)+.5*(zh-zl)*x; q=np.maximum(1-zz*zz,0)
        with np.errstate(all='ignore'): gv=np.where(q>1e-12,np.exp(1-1/np.where(q>0,q,1)),0.); hv=np.where(q>1e-12,gv/np.where(q>0,q,1)**2,0.)
        g=TM(fit(gv[:,None])); h=TM(fit(hv[:,None])); s2=2/(zh-zl); y=TM(z.p); w=1.-y*y; w2=w*w; z0=zl-1e-14
        r1=(w2*(deriv(g,0)*s2)+y*g*2.).sup(); r2=(w2*(deriv(h,0)*s2)-y*(1.-y*y*2.)*h*2.).sup()
        q0=1-zl*zl; g0=np.exp(1-1/q0); h0=g0/q0**2; e0=lambda t: abs(np.sum(t.p[:,0]*(-1.)**np.arange(n)))
        e1=abs(np.sum(g.p[:,0]*(-1.)**np.arange(n))-g0)+1e-13; e2=abs(np.sum(h.p[:,0]*(-1.)**np.arange(n))-h0)+1e-12
        g=TM(g.p,(e1+r1/(2*z0))*UP+1e-13); h=TM(h.p,(e2+r2/(2*z0*(2*z0*z0-1)))*UP+1e-12)
    # the additions 1e-13, 1e-12 absorb: rounding of g0,h0 (relative <1e-13) and the shift 1e-15 of z (|beta'|<2.3, |h'|<30)
    bp=-(TM(z.p,1e-15)*h*2.)
    if flip:
        sg=((-1.)**np.arange(n))[:,None]; g=TM(g.p*sg,g.e); bp=TM(-bp.p*sg,bp.e)
    return g,bp
def data_tm(lo,hi,n):
    """V0,W0 on t=0 as 1D TMs in r"""
    r=lin(lo,hi,n); b,bp=bump_tm(lo,hi,n); psi=b*AMP; dpsi=bp*Const(AMP/WW)
    ep=texp(psi); em=texp(-psi); sh=(ep-em)*.5; ch=(ep+em)*.5; q=1.+sh*sh*Const(4/3.); ir=tinv(r)
    s34=Const(np.sqrt(3)/4); l=(Const(np.log(3/(56*np.pi)),1e-14).v-tlog(r)*2.-tlog(q)); l=TM(l.p,l.e+1e-14)*s34
    dl=(-(ir*2.)-sh*ch*dpsi*tinv(q)*Const(8/3.))*s34; m=r*Const(3/14.)
    Rp=psi+l; Rm=psi-l; Fp,Fq,U,G,E=F_grad(Rp,Rm,r,m,grad=False); k=Const(7/4*np.sqrt(3)/2)      # 1/(2 c f), f=4/7
    A=(G+U*c_)*k; B=(G-U*c_)*k; X=B*Fp[0]-dpsi-dl; Y=dpsi-dl+A*Fq[0]
    return [A,Rp,X,r,m],[B,Rm,Y]
def static_tm(alo,ahi,blo,bhi,na,nb):
    """closed form in the static regions: sqrt r=(sqrt b+sqrt(-a))/2, on [alo,ahi]x[blo,bhi] (one of them a point)"""
    a=TM(np.full((1,1),-alo)) if na==1 else -lin(alo,ahi,na,'x'); b=TM(np.full((1,1),blo)) if nb==1 else lin(blo,bhi,nb,'y')
    if na==1: a=TM(np.pad(a.p,((0,0),(0,nb-1)))) ;
    if nb==1: b=TM(np.pad(b.p,((0,na-1),(0,0))))
    sa=tsqrt(a); sb=tsqrt(b); S=sa+sb; r=S*S*.25; k=Const(np.sqrt(21)/8)     # 1/(4 c sqrt f), c sqrt f=2/sqrt21
    ia=tinv(sa); ib=tinv(sb); ra=-(S*ia)*.25; rb=S*ib*.25; A=S*ia*k; B=S*ib*k; ir=tinv(r)
    l=TM(TM(-(tlog(r)*2.).p,(tlog(r)*2.).e).p,(tlog(r)*2.).e)+float(np.log(3/(56*np.pi))); l=TM(l.p,l.e+1e-14)*Const(np.sqrt(3)/4)
    lr=-(ir*Const(np.sqrt(3)/2)); m=r*Const(3/14.); return [A,l,lr*ra,r,m],[B,-l,-(lr*rb)]
def edge_vals(p,ax,side):
    """restriction of a 2D polynomial to an edge, as (n,1) or (1,n) coefficient array"""
    sg=(np.ones if side>0 else (lambda k:(-1.)**np.arange(k)))(p.shape[ax]); return (sg@p)[None,:] if ax==0 else (p@sg)[:,None]
def polyval_err(p): return 8*p.shape[0]**2*u*l1(p)

NV=18                       # unknowns of the second system: V, V_a, V_aa/2 (5 each), W (3)
def Phi_jet(Y):
    """Y: list of 18 -> [Phi_0,Phi_1,Phi_2 (15), Psi_0 (3)]"""
    V=[[Y[5*k+q] for k in range(3)] for q in range(5)]; W0=Y[15:]
    P0=Phi_generic([v[0] for v in V]+W0); W1=P0[5:]
    P1=Phi_generic([Jet(v[:2]) for v in V]+[Jet([a,b]) for a,b in zip(W0,W1)]); W2=[x.c[1]*.5 for x in P1[5:]]
    P2=Phi_generic([Jet(v) for v in V]+[Jet([a,b,d]) for a,b,d in zip(W0,W1,W2)])
    return [P2[q].c[k] for k in range(3) for q in range(5)]+P0[5:]
def data_jet(lo,hi,n):
    """values at t=0 of V_0,V_1=V_a,V_2=V_aa/2,W_0 as 1D TMs in r. With U0(r)=U(-r,r): U0'=U_b-U_a"""
    one=TM(np.eye(n)[:,:1]); zero=TM(np.zeros((n,1))); r0=lin(lo,hi,n); r=Jet([r0,one,zero,zero])
    z=(r-Const(R0,1e-16).v)*Const(1/WW,1e-14); z=Jet([TM(z.c[0].p,z.c[0].e+2e-15)]+z.c[1:]); b=gexp(1.-ginv(1.-z*z)); ps=b*AMP    # ps.c[k]=psi^(k)/k!
    psi=Jet(ps.c[:3]); dpsi=Jet([ps.c[1],ps.c[2]*2.,ps.c[3]*3.]); r=Jet(r.c[:3])
    ep=gexp(psi); em=gexp(-psi); sh=(ep-em)*.5; ch=(ep+em)*.5; q=1.+sh*sh*Const(4/3.); ir=ginv(r)
    s34=Const(np.sqrt(3)/4); l=-(jlog(r)*2.)-jlog(q); l=l+float(np.log(3/(56*np.pi))); l=Jet([TM(l.c[0].p,l.c[0].e+1e-14)]+l.c[1:])*s34
    dl=(-(ir*2.)-sh*ch*dpsi*ginv(q)*Const(8/3.))*s34; m=r*Const(3/14.)
    Rp=psi+l; Rm=psi-l; Fp,Fq,U,G,E=F_grad(Rp,Rm,r,m,grad=False); k=Const(7/4*np.sqrt(3)/2)
    A=(G+U*c_)*k; B=(G-U*c_)*k; X=B*Fp[0]-dpsi-dl; Y=dpsi-dl+A*Fq[0]
    V=[A,Rp,X,r,m]; W=[B,Rm,Y]
    # V_a=Phi-V0'; (as jets in r of order 1)
    P=Phi_generic([Jet(v.c[:2]) for v in V]+[Jet(w.c[:2]) for w in W])
    V1=[Jet([P[q].c[0]-V[q].c[1],P[q].c[1]-V[q].c[2]*2.]) for q in range(5)]; W0=[w.c[0] for w in W]; W1=[P[q].c[0] for q in range(5,8)]
    # V_aa=d_b(V_a)-(V_a)0' with d_b V_a=Phi_1(V_0,V_1,W_0,W_1)
    P1=Phi_generic([Jet([V[q].c[0],V1[q].c[0]]) for q in range(5)]+[Jet([a,b]) for a,b in zip(W0,W1)])
    V2=[(P1[q].c[1]-V1[q].c[1])*.5 for q in range(5)]
    return [v.c[0] for v in V]+[v.c[0] for v in V1]+V2+W0
