"""Remark 5.8 of paper 2, second part: the shock that starts at the first singular sphere of the datum of 10_singular_sphere.py, in
ordinary floating point arithmetic without error bounds. t is the polar time that is the proper time of the static observers at r = 1.

  (a) cusp and shock, fitted to the jump conditions (sonic.py); Lambda, the factor by which the entropy flux increases at the shock, and
      y_min from (3.8) of paper 2: a burst can lower the pressure by the factor y^4 for y_min < y < 1
  (b) the same with a finer resolution
  (c) comparison with a finite volume code that has its own equations and no fitted shock
Use: 11_shock_with_gravity.py"""
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
from report import check, finish
from sonic import (Cheb, Datum, Shock, Smooth, bump, c, find_cusp, march, shock_at, slice_inward, static_eps1, static_frame, time_front,
                   time_of)


def lam(v):
    """ratio of the entropy fluxes p^{3/4} u behind and ahead; v: velocity of the fluid ahead with respect to the shock"""
    return ((9*v*v-1)/(27*v**4*(1-v*v)))**.25


def build(n=20,refine=1):
    zz=np.array([0,.05,.1,.16,.23,.31,.4,.5,.6,.7,.8,.9,1.]); lay=np.round(np.concatenate([.8+.1*zz,1.0-.1*zz[-2::-1]]),12)
    if refine>1: lay=np.unique(np.concatenate([np.linspace(x,y,refine+1) for x,y in zip(lay[:-1],lay[1:])]))
    e=np.concatenate([np.linspace(.62,.8,7)[:-1],lay,np.linspace(1,2.6,41)[1:]]); d=Datum(e,Cheb(n))
    s=Smooth(d,e,n,jmax=lambda i,j: e[j]<.95 or e[i+1]>.82); a,b=find_cusp(s,-.83,.938); tf=time_front(s,2.6,static_eps1(d))
    Sh=Shock(s,a,b,-.64,n=n,ns=14); base=np.concatenate([np.arange(-.82,-.74,.01),np.arange(-.74,-.6399,.025)])
    ed=np.concatenate([np.arange(0,.23,.04),[np.sqrt(1-b)],np.arange(.28,1.001,.04)])        # an edge where b=1
    if refine>1: ed=np.unique(np.concatenate([np.linspace(x,y,refine+1) for x,y in zip(ed[:-1],ed[1:])]))
    march(Sh,ed,base); return s,a,b,tf,Sh


def prim(e,j):
    p=(-e+np.sqrt(np.maximum(4*e*e-3*j*j,0)))/3
    return p, j/(e+p)     # j/(e+p)=v
def mc(q):
    dl=q[1:-1]-q[:-2]; dr=q[2:]-q[1:-1]; s=np.where(dl*dr>0,np.sign(dl),0)
    return s*np.minimum(np.minimum(2*abs(dl),2*abs(dr)),.5*abs(dl+dr))


class FV:
    """Finite volumes in polar areal coordinates, ds^2 = -e^{2mu} f dt^2 + dr^2/f + r^2 dOmega^2, H = e^mu f, static frame components e, j, S:
      (r^2 e)_t + (r^2 H j)_r = 0,   (r^2 j/f)_t + (e^mu r^2 S)_r = e^mu r^2 [2p/r - (e+S) m/(r^2 f)],   m_r = 4 pi r^2 e,   mu_r = 4 pi r (e+S)/f.
    Second order: limited slopes of (ln eps, psi), HLL flux, Runge-Kutta of third order. Annulus rmin < r < rmax; the solution is static
    near both ends. The lapse is sqrt(r) in the outer static region."""
    def __init__(s,N,amp=-.8,rmin=.4,rmax=1.5):
        s.N=N; s.ri=np.linspace(rmin,rmax,N+1); s.dr=(rmax-rmin)/N; s.r=.5*(s.ri[1:]+s.ri[:-1]); s.vol=(s.ri[1:]**3-s.ri[:-1]**3)/3
        psi=lambda r: amp*bump((r-.9)/.1); Ls=lambda r: np.log(3/(56*np.pi*r*r)); s.m0=3*rmin/14; s.e=3/14*s.dr/(4*np.pi*s.vol)
        jr=lambda r: (3/(56*np.pi))/(1+4/3*np.sinh(psi(r))**2)*(4/3)*np.sinh(psi(r))*np.cosh(psi(r))/(4/7)
        s.q=(jr(s.ri[:-1])+4*jr(s.r)+jr(s.ri[1:]))/6*s.dr/s.vol
        s.alR=np.sqrt(rmax); s.left=[Ls(rmin-1.5*s.dr),Ls(rmin-.5*s.dr)]; s.Lg=[Ls(rmax+.5*s.dr),Ls(rmax+1.5*s.dr)]; s.t=0.
    def geom(s,e,q):
        mi=s.m0+np.concatenate([[0],np.cumsum(4*np.pi*s.vol*e)]); fi=np.ones(s.N+1); fi[1:]=1-2*mi[1:]/s.ri[1:]; fi[0]=1-2*s.m0/s.ri[0]
        mc_=mi[:-1]+4*np.pi*e*(s.r**3-s.ri[:-1]**3)/3; fc=1-2*mc_/s.r
        j=q*fc; p,v=prim(e,j); S=e-2*p
        dmu=4*np.pi*s.r*(e+S)/fc*s.dr
        muR=np.log(s.alR)-.5*np.log(fi[-1]); mui=muR-np.concatenate([np.cumsum(dmu[::-1])[::-1],[0]])
        return mi,fi,mc_,fc,j,p,v,S,mui
    def rhs(s,e,q):
        mi,fi,m,fc,j,p,v,S,mui=s.geom(e,q)
        L=np.log(3*p); ps=np.arctanh(v)
        Lx=np.concatenate([s.left,L,s.Lg]); px=np.concatenate([[0,0],ps,[0,0]])
        dL=mc(Lx); dp=mc(px); Lc=Lx[1:-1]; pc=px[1:-1]
        lL=(Lc+.5*dL)[:-1]; lR=(Lc-.5*dL)[1:]; pL=(pc+.5*dp)[:-1]; pR=(pc-.5*dp)[1:]
        em=np.exp(mui); H=em*fi
        def st(l,x):
            pr=np.exp(l)/3; ch=np.cosh(x); sh=np.sinh(x); return 4*pr*ch*ch-pr,4*pr*ch*sh,4*pr*sh*sh+pr
        eL,jL,SL=st(lL,pL); eR,jR,SR=st(lR,pR); th=np.arctanh(c)
        lam1=np.minimum(np.minimum(np.tanh(pL-th),np.tanh(pR-th)),0)*H; lam2=np.maximum(np.maximum(np.tanh(pL+th),np.tanh(pR+th)),0)*H
        U1L,U1R=eL,eR; U2L,U2R=jL/fi,jR/fi; F1L,F1R=H*jL,H*jR; F2L,F2R=em*SL,em*SR
        d=lam2-lam1
        F1=(lam2*F1L-lam1*F1R+lam1*lam2*(U1R-U1L))/d; F2=(lam2*F2L-lam1*F2R+lam1*lam2*(U2R-U2L))/d
        A=s.ri**2; emc=.5*(em[1:]+em[:-1])
        de=-(A[1:]*F1[1:]-A[:-1]*F1[:-1])/s.vol
        # 2p/r term written so that a constant pressure is balanced: (A_{i+1}-A_i)/vol * p
        dq=-(A[1:]*F2[1:]-A[:-1]*F2[:-1])/s.vol+emc*(p*(A[1:]-A[:-1])/s.vol-(e+S)*m/(s.r**2*fc))
        s.amax=max(abs(lam1).max(),lam2.max())
        return de,dq
    def step(s,tend,cfl=.5):
        k1=s.rhs(s.e,s.q); dt=min(cfl*s.dr/s.amax,tend-s.t)
        e1=s.e+dt*k1[0]; q1=s.q+dt*k1[1]; k=s.rhs(e1,q1)
        e2=.75*s.e+.25*(e1+dt*k[0]); q2=.75*s.q+.25*(q1+dt*k[1]); k=s.rhs(e2,q2)
        s.e=s.e/3+2/3*(e2+dt*k[0]); s.q=s.q/3+2/3*(q2+dt*k[1]); s.t+=dt


if __name__ == '__main__':
    s,a,b,tf,Sh=build(); ts=time_of(s,tf,a,b); J=s.Aders(a,b); V,W=s.ev(a,b)
    print('cusp: a = %.10f, b = %.10f, t_* = %.9f, r = %.9f, A_b = %.6f, A_aa = %.4f, 2m/r = %.6f'%(a,b,ts,V[3],J[2],J[3],2*V[4]/V[3]))
    jr=max(abs(L['rjump']).max() for L in Sh.slabs); jm=max(abs(L['mjump']).max() for L in Sh.slabs)
    print('%9s %10s %9s %9s %9s %9s %8s %8s'%('t','r','v_a','p_b/p_a','Lambda','y_min^4','lost %','2m/r')); tab=[]
    for L in Sh.slabs:
        q=-1; t=time_of(s,tf,L['ap'][q],L['b'][q]); v=L['J']['v'][q]; Lm=lam(v); ym=brentq(lambda y: .5*y*np.sqrt(3+y**4)-1/Lm,.1,1)
        tab.append((t,L['Vb'][3,q],v,(9*v*v-1)/(3*(1-v*v)),Lm,ym**4,100*(1-ym**4),2*L['Vb'][4,q]/L['Vb'][3,q])); print('%9.6f %10.6f %9.6f %9.5f %9.6f %9.6f %8.3f %8.5f'%tab[-1])
    best=max(tab,key=lambda x: x[4])
    check('(a) t_* = 0.1372',round(ts,4)==.1372,'%.6f'%ts)
    check('the shock is strongest at t = 0.32, r = 0.90 with Lambda = 1.021; there y_min^4 = 1 - 5.5 percent',abs(best[0]-.32)<.01 and round(best[1],2)==.90 and round(best[4],3)==1.021 and round(best[6],1)==5.5,'t = %.3f, r = %.3f, Lambda = %.5f, %.2f percent'%(best[0],best[1],best[4],best[6]))
    check('r and m are continuous at the shock, which is not imposed',jr<1e-5 and jm<1e-5,'%.1e %.1e'%(jr,jm))
    s2,a2,b2,tf2,Sh2=build(24,2); df=[max(abs(np.concatenate([shock_at(Sh,x)[k]-shock_at(Sh2,x)[k] for k in ('Va','Vb')])[[1,3,6,8]])) for x in (.05,.2,.5,.9)]
    check('(b) a finer resolution gives the same cusp and the same states at the shock',max(abs(a2-a),abs(b2-b))<1e-12 and max(df)<1e-5,'difference of r and R_+ at four points '+' '.join('%.1e'%x for x in df))
    pos={}
    for N in (2000,4000):
        f=FV(N)
        for T in (.16,.2,.3,.4,.5):
            while f.t<T-1e-14: f.step(T)
            g=f.geom(f.e,f.q); r=f.r; L=np.log(3*g[5])
            x=brentq(lambda x: (lambda P: time_of(s,tf,P['ap'],P['b']))(shock_at(Sh,x))-T,.05,.98); P=shock_at(Sh,x); ra=static_frame(P['Va'],P['Wa']); rb=static_frame(P['Vb'],P['Wb']); rs=rb[0]; lev=.5*(np.log(ra[6])+np.log(rb[6]))
            i=np.where((r>rs-.02)&(r<rs+.02)&(L>lev))[0][-1]; rf=r[i]+(L[i]-lev)/(L[i]-L[i+1])*(r[i+1]-r[i])
            Q=slice_inward(Sh,x,-.64); Q=Q[np.argsort(Q[:,0])]; Q=Q[np.concatenate([[True],np.diff(Q[:,0])>1e-9])]; w=(r>Q[0,0])&(r<rs-8*f.dr); e1=np.mean(abs(L[w]-CubicSpline(Q[:,0],np.log(Q[:,1]))(r[w])))
            pos[N,T]=(abs(rf-rs)/f.dr,e1); print('N = %4d, t = %.2f: fitted shock at r = %.6f, the finite volume code has it %+.2f cells away; behind it the mean difference of ln eps is %.1e'%(N,T,rs,(rf-rs)/f.dr,e1),flush=True)
    check('(c) the finite volume code has the shock at the same place, within one cell',max(v[0] for v in pos.values())<1)
    check('and the difference behind the shock falls with the size of the cells',all(pos[4000,T][1]<.8*pos[2000,T][1] for T in (.16,.2,.3,.4,.5)))
    finish()
