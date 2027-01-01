"""Remark 5.8 of paper 2: an explicit datum with strong gravity for which a first singular sphere forms. Datum on t = 0, for p = eps/3:
  m = 3r/14,  psi = -(4/5) exp(1 - 1/(1 - z^2)) with z = 10 r - 9 for |z| < 1, else psi = 0,  eps = 3/(56 pi r^2 (1 + (4/3) sinh^2 psi)).
Outside 0.8 < r < 1 it is that of the static self-similar solution.

Method. A floating point solution of the label equations (4.10) is written as a polynomial in each cell. Its defect is bounded with
all rounding errors (enclosure.py). Let z0 bound the errors on the two initial sides of a cell, rho the defects, and L the partial
derivatives of the right sides on a tube around the polynomial. If numbers z inside the tube satisfy z > z0 + D (L z + rho), D the
sides of the cell, then a fixed point argument gives exactly one solution in the cell, and it differs from the polynomial by at most z.
This is done cell by cell. Then the signs are checked in boxes.

  (a) test of the arithmetic with error bounds against 40 digits
  (b) the solution in the region -1 <= a <= -0.68, 0.8 <= b <= 1.16 and the signs of A, B, X there
  (c) the derivatives A_a, A_aa, A_b near the cusp
  (d) the static regions a <= -1 and b <= 0.8, where the solution is known in closed form: slices and light rays
  (e) comparison of the error bounds with a finer solution; control: a wrong coefficient is noticed

What follows by elementary arguments that are not programmed: the points with A <= 0 on or below the slice through p1 form a compact set
that contains p1. At a point of this set with the smallest time A = 0, and A has a minimum along the slice, so A_a = 0. With (c) this is
condition (C2) of Definition 4.3, with (b) and (d) conditions (C) and (D) on the shell 0.6 <= r <= 1.4 with r1' = 0.62, r2' = 1.2.

Status: one program in double precision, no formal proof, no second program for the error bounds. The assumptions on the arithmetic
are in enclosure.py. No theorem of the papers uses the result."""
import mpmath as mp
import numpy as np
from numpy.polynomial import chebyshev as Ch
import enclosure as E
from enclosure import *
from report import check, finish
from sonic import Datum, Smooth, find_cusp, scan_first

ZONE=(-.8362,-.8246,.9378,.9426)           # a and b of the zone in which A may vanish


def algebra():
    """(a): products, inverses, exp, sqrt, log of random polynomials, at random points, with 40 digits"""
    mp.mp.dps=40; rng=np.random.default_rng(5); n=12; bad=0; ratio={}
    T=lambda k,x: mp.cos(k*mp.acos(x))
    ev=lambda p,x,y: mp.fsum(mp.mpf(float(p[i,j]))*T(i,x)*T(j,y) for i in range(p.shape[0]) for j in range(p.shape[1]))
    for t in range(12):
        dec=10.**(-.8*np.add.outer(np.arange(n),np.arange(n))); P=[]
        for k in range(2): p=rng.normal(size=(n,n))*dec*.2; p[0,0]=1.5+rng.uniform(); P.append(TM(p))
        a,b=P; ops=dict(mul=(a*b,lambda u,v:u*v),inv=(tinv(a),lambda u,v:1/u),exp=(texp(a),lambda u,v:mp.exp(u)),sqrt=(tsqrt(a),lambda u,v:mp.sqrt(u)),log=(tlog(a),lambda u,v:mp.log(u)),const=(a*c_,lambda u,v:u/mp.sqrt(3)))
        for k in range(6):
            x,y=mp.mpf(rng.uniform(-1,1)),mp.mpf(rng.uniform(-1,1)); u_,v_=ev(a.p,x,y),ev(b.p,x,y)
            for nm,(q,f) in ops.items():
                er=abs(ev(q.p,x,y)-f(u_,v_)); ratio[nm]=max(ratio.get(nm,0),float(er/q.e)); bad+=er>q.e
    check('(a) the error is never larger than its bound',bad==0,'largest error/bound: '+', '.join('%s %.2g'%q for q in ratio.items()))


def existence():
    """encloses the solution of the label equations on -1 <= a <= -0.68, 0.8 <= b <= 1.16, a + b >= 0"""
    n=18; amax=-.68; bmax=1.16
    zz=np.array([0,.05,.1,.16,.23,.31,.4,.5,.6,.7,.8,.9,1.]); lay=np.concatenate([.8+.1*zz,1.0-.1*zz[-2::-1]])
    lay=np.array([float(np.round(x,12)) for x in lay]); inn=np.linspace(-amax,.8,7)[:-1]; out=np.linspace(1,bmax,8)[1:]
    e=np.concatenate([inn,lay,out]); d=Datum(e,Cheb(n))
    s=Smooth(d,e,n); best,_=scan_first(s); ac,bc=find_cusp(s,*best); V,W=s.ev(ac,bc)
    print('floating point: cusp at a = %.10f, b = %.10f, r = %.10f; %d cells, polynomials of degree %d'%(ac,bc,V[3],len(s.V),n-1)); K=s.K
    i1=int(np.argmin(abs(e-.8))); i2=int(np.argmin(abs(e-1.)))
    # polynomial coefficients for the cells with a in [-1,amax], b in [0.8,bmax]
    todo=[(i,j) for (i,j) in s.V if i<i2 and j>=i1]
    assert len(todo)==sum(K-max(i,i1) for i in range(i2))       # no cell is missing
    C={}
    for k_ in todo:
        C[k_]=[fit(s.V[k_][q]) for q in range(5)]+[fit(s.W[k_][q]) for q in range(3)]
    keys=sorted(C,key=lambda k:(k[1]-k[0],k[0])); defect={}
    for k_ in keys:
        i,j=k_; Z=[TM(p) for p in C[k_]]; P=Phi_generic(Z); ha=.5*(e[i+1]-e[i]); hb=.5*(e[j+1]-e[j]); rho=np.zeros(8)
        for q in range(8):
            ax=1 if q<5 else 0; h=hb if q<5 else ha; dd=deriv(Z[q],ax)-P[q]*h; rho[q]=dd.sup()/h+8*u*P[q].sup()
        defect[k_]=rho*(1+1e-10)
    D=np.array([defect[k] for k in keys]); print('largest defects (A,R+,X,r,m,B,R-,Y):',' '.join('%.1e'%x for x in D.max(0)),flush=True)
    # initial and boundary errors, propagation
    z={}; tube=np.array([1e-3,1e-3,3e-2,1e-3,1e-3,1e-3,1e-3,3e-2])
    lo=np.zeros((8,len(keys)));hi=np.zeros((8,len(keys)))
    for c0,k_ in enumerate(keys):
        for q in range(8): l_,h_=TM(C[k_][q]).rng(); lo[q,c0]=l_-tube[q]; hi[q,c0]=h_+tube[q]
    L=lipschitz(lo,hi); idx={k:c0 for c0,k in enumerate(keys)}
    for k_ in keys:
        i,j=k_; Da=(e[i+1]-e[i])*(1+4*u); Db=(e[j+1]-e[j])*(1+4*u); z0=np.zeros(8)
        if i==j:
            V0,W0=data_tm(e[i],e[i+1],2*n-1)
            for q,t in enumerate(V0+W0):
                p=C[k_][q]; a1=np.zeros((2*n-1,1)); r_=0.
                for ii in range(n):
                    for jj in range(n):
                        v=.5*(-1.)**ii*p[ii,jj]; a1[ii+jj,0]+=v; a1[abs(ii-jj),0]+=v
                z0[q]=(TM(a1,4*n*u*l1(p))-t).sup()
        else:
            if j==i1: ref=static_tm(-e[i+1],-e[i],e[i1],e[i1],n,1)[0]; v0=[(TM(edge_vals(C[k_][q],1,-1),2*n*u*l1(C[k_][q]))-ref[q]).sup() for q in range(5)]
            else: kb=(i,j-1); v0=[l1(edge_vals(C[k_][q],1,-1)-edge_vals(C[kb][q],1,1))+4*n*u*(l1(C[k_][q])+l1(C[kb][q]))+z[kb][q] for q in range(5)]
            if i==i2-1: ref=static_tm(-e[i2],-e[i2],e[j],e[j+1],1,n)[1]; w0=[(TM(edge_vals(C[k_][q],0,-1),2*n*u*l1(C[k_][q]))-ref[q-5]).sup() for q in range(5,8)]
            else: ka=(i+1,j); w0=[l1(edge_vals(C[k_][q],0,-1)-edge_vals(C[ka][q],0,1))+4*n*u*(l1(C[k_][q])+l1(C[ka][q]))+z[ka][q] for q in range(5,8)]
            z0=np.array(v0+w0)
        fac=np.array([Db]*5+[Da]*3); Km=L[:,:,idx[k_]]*fac[:,None]; rhs=(z0+fac*defect[k_])*(1+1e-9)+1e-18
        zz_=abs(np.linalg.solve(np.eye(8)-Km,rhs))
        for _ in range(400): zz_=(Km@zz_+rhs)*(1+1e-11)
        ok=np.all(zz_>0) and np.all((Km@zz_+rhs)*(1+1e-13)<zz_) and np.all(zz_<tube)
        if not ok:
            print('no enclosure in the cell',k_,z0,zz_); check('the solution is enclosed in every cell',False); finish()
        z[k_]=zz_
    Zm=np.array([z[k] for k in keys]); print('largest error bounds (A,R+,X,r,m,B,R-,Y):',' '.join('%.1e'%x for x in Zm.max(0)))
    check('the solution exists and is enclosed in all cells',len(z)==len(todo),'%d cells'%len(keys)); return s,C,z,keys,e,i1,i2,ac,bc,n


def signs(s,C,z,keys,e,i1,i2,ac,bc,n):
    """sign conditions in all cells, from the values at the centres of 64 x 64 boxes in each cell and bounds of the derivatives"""
    sub=64
    g=(np.arange(sub)+.5)/sub*2-1; T=Ch.chebvander(g,n-1); D=nodes(n)[3]
    def box(p,err):
        v=T@p@T.T; r=(l1(D@p)+l1(p@D.T))/sub*(1+1e-9)+polyval_err(p)+err; return v-r,v+r
    # point p1 with A<0
    a1=round(ac,5); b1=round(bc+.004,5); i,j=s.cell(a1,b1)
    xa=2*(a1+e[i+1])/(e[i+1]-e[i])-1; xb=2*(b1-e[j])/(e[j+1]-e[j])-1; pt=lambda q: float(Ch.chebvander(np.array([xa]),n-1)[0]@C[i,j][q]@Ch.chebvander(np.array([xb]),n-1)[0])
    er=polyval_err(C[i,j][0])+z[i,j][0]+1e-10*l1(D@C[i,j][0]); check('A < 0 at the point p1 = (%.5f, %.5f)'%(a1,b1),pt(0)+er<0,'A = %.6f +- %.1e'%(pt(0),er))
    Bmin=1e9; fmin=1e9; res={}; tanhc=1/np.sqrt(3); kap={}
    for k_ in keys:
        Al,Ah=box(C[k_][0],z[k_][0]); Xl,Xh=box(C[k_][2],z[k_][2]); Bl,Bh=box(C[k_][5],z[k_][5]); rl,rh=box(C[k_][3],z[k_][3]); ml,mh=box(C[k_][4],z[k_][4])
        pl,ph=box(.5*(C[k_][1]+C[k_][6]),z[k_][1]+z[k_][6]); res[k_]=(Al,Xl,Bl,rl,rh,2*mh/rl); Bmin=min(Bmin,Bl.min()); fmin=min(fmin,(1-2*mh/rl).min())
        fl=(1-tanhc*np.tanh(ph))/(1+tanhc*np.tanh(ph))*(1-1e-12); fh=(1-tanhc*np.tanh(pl))/(1+tanhc*np.tanh(pl))*(1+1e-12)     # decreasing in psi
        kl=np.where(Al>0,Al*fl/Bh,Al*fh/Bl); kh=np.where(Ah>0,Ah*fh/Bl,Ah*fl/Bh); kap[k_]=(kl,kh)
    check('B > 0 and 2m < r in all cells',Bmin>0 and fmin>0,'B >= %.4f, 1 - 2m/r >= %.4f'%(Bmin,fmin))
    # two barriers b_lo(a)<=b<=b_hi(a) for the slice t=const through p1: db/da=-kappa, kappa enclosed on all sub-boxes that meet the tube
    def column(a_l,a_r,blo,bhi):
        kl,kh=1e9,-1e9
        for k_ in keys:
            i,j=k_
            if -e[i]<=a_l+1e-13 or -e[i+1]>=a_r-1e-13: continue
            x=-e[i+1]+(e[i+1]-e[i])*np.arange(sub+1)/sub; y=e[j]+(e[j+1]-e[j])*np.arange(sub+1)/sub
            ok=((x[:-1]<a_r-1e-13)&(x[1:]>a_l+1e-13))[:,None]&(y[:-1]<=bhi+1e-12)[None,:]&(y[1:]>=blo-1e-12)[None,:]
            if ok.any(): kl=min(kl,kap[k_][0][ok].min()); kh=max(kh,kap[k_][1][ok].max())
        assert kh>=kl; return kl,kh
    under=[]; cuts=[]
    for i in range(i2-1,-1,-1): cuts+=list(-e[i+1]+(e[i+1]-e[i])*np.arange(sub)/sub)
    cuts=np.array(sorted(cuts)+[-e[0]]); top=e[-1]; mrg=.002
    lo_=hi_=b1; a=a1
    for x in cuts[cuts<a1-1e-13][::-1]:
        kl,kh=column(x,a,lo_-mrg,hi_+mrg); h=(a-x)*(1+1e-12); l2=lo_+h*min(kl,0.)-1e-15; h2=hi_+h*max(kh,0.)+1e-15; assert l2>=lo_-mrg and h2<=hi_+mrg and h2<top,(x,lo_,hi_,kl,kh)
        l3=lo_+(a-x)*kl-1e-14; h3=hi_+(a-x)*kh+1e-14; under.append((x,a,h2)); lo_,hi_=l3,h3; a=x
    check('the slice t = const through p1 reaches a = -1 inside the region',hi_<top,'b in [%.6f, %.6f] there'%(lo_,hi_)); bout=hi_
    lo_=hi_=b1; a=a1; bin_=None
    for x in cuts[cuts>a1+1e-13]:
        kl,kh=column(a,x,max(lo_-mrg,e[i1]),hi_+mrg); h=(x-a)*(1+1e-12); h2=hi_+h*max(-kl,0.)+1e-15; l2=lo_-h*max(kh,0.)-1e-15; assert h2<=hi_+mrg and l2>=lo_-mrg
        under.append((a,x,h2)); lo_,hi_=lo_-(x-a)*kh-1e-14,hi_-(x-a)*kl+1e-14; a=x
        if hi_<=e[i1]: bin_=a; break
    check('and b = 0.8 inside the region',bin_ is not None,'before a = %s'%bin_)
    # below this slice: A>0 or X>0
    xmin=1e9; zone=[]; nb=0
    for k_ in keys:
        i,j=k_; Al,Xl,Bl,rl,rh,com=res[k_]; x=-e[i+1]+(e[i+1]-e[i])*np.arange(sub+1)/sub; y=e[j]+(e[j+1]-e[j])*np.arange(sub+1)/sub
        cap=np.full(sub,-1.)
        for (l_,r_,bb) in under:
            cap=np.where((x[:-1]<r_-1e-13)&(x[1:]>l_+1e-13),np.maximum(cap,bb),cap)
        rel=(y[:-1][None,:]<=cap[:,None])&(x[1:,None]+y[None,1:]>0); nb+=rel.sum(); bad=rel&(Al<=0)
        if bad.any():
            assert Xl[bad].min()>0; xmin=min(xmin,Xl[bad].min()); ii,jj=np.where(bad); zone.append((x[ii.min()],x[ii.max()+1],y[jj.min()],y[jj.max()+1],rl[bad].min(),rh[bad].max(),com[bad].max()))
    zone=np.array(zone); q=(zone[:,0].min(),zone[:,1].max(),zone[:,2].min(),zone[:,3].max(),zone[:,4].min(),zone[:,5].max())
    print('%d boxes below this slice. A > 0 in all of them except in boxes inside a in [%.5f, %.5f], b in [%.5f, %.5f], r in [%.5f, %.5f]'%((nb,)+q))
    check('there X > 0, and these boxes lie in the zone of the second part',xmin>0 and q[0]>=ZONE[0] and q[1]<=ZONE[1] and q[2]>=ZONE[2] and q[3]<=ZONE[3],'X >= %.3f'%xmin)
    return bout,bin_


def cusp():
    """the same method for (V, V_a, V_aa/2; W) on a <= -0.823, b <= 0.95, a + b >= 0; V_a and V_aa are differentiated equations"""
    n=20; lay=np.array([.823,.829,.835,.8425,.85,.8575,.865,.8725,.88,.89,.90,.91,.92,.93,.94,.95])
    e=lay; K=len(e)-1; d=Datum(e,Cheb(n))
    s=Smooth(d,e,n); assert len(s.V)==K*(K+1)//2; keys=sorted(s.V,key=lambda k:(k[1]-k[0],k[0])); D=nodes(n)[3]; Cc={}; zone=ZONE
    ac,bc=find_cusp(s,-.83,.938); J=s.Aders(ac,bc); print('floating point: A_b = %.6f, A_aa = %.4f at the cusp'%(J[2],J[3]))
    for k_ in keys:
        i,j=k_; h=2/(e[i+1]-e[i]); c0=[fit(s.V[k_][q]) for q in range(5)]; c1=[h*(D@x) for x in c0]; c2=[.5*h*(D@x) for x in c1]; Cc[k_]=c0+c1+c2+[fit(s.W[k_][q]) for q in range(3)]
    defect={}
    for k_ in keys:
        i,j=k_; Z=[TM(p) for p in Cc[k_]]; P=Phi_jet(Z); ha=.5*(e[i+1]-e[i]); hb=.5*(e[j+1]-e[j]); rho=np.zeros(NV)
        for q in range(NV):
            ax,h=(1,hb) if q<15 else (0,ha); rho[q]=(deriv(Z[q],ax)-P[q]*h).sup()/h+8*u*P[q].sup()
        defect[k_]=rho*(1+1e-10)
    tube=np.array([1e-6,1e-6,1e-4,1e-6,1e-6]+[1e-3,1e-3,.1,1e-3,1e-3]+[1.,1.,100.,1.,1.]+[1e-6,1e-6,1e-4]); lo=np.zeros((NV,len(keys)));hi=lo.copy()
    for c0,k_ in enumerate(keys):
        for q in range(NV): l_,h_=TM(Cc[k_][q]).rng(); lo[q,c0]=l_-tube[q]; hi[q,c0]=h_+tube[q]
    nc=len(keys); Y=[Du(I(lo[k],hi[k]),[I(np.ones(nc)) if j==k else None for j in range(NV)]) for k in range(NV)]; P=Phi_jet(Y); L=np.zeros((NV,NV,nc))
    for i in range(NV):
        for j in range(NV):
            if P[i].g[j] is not None: L[i,j]=P[i].g[j].mag()
    z={}
    for c0,k_ in enumerate(keys):
        i,j=k_; Da=(e[i+1]-e[i])*(1+4*u); Db=(e[j+1]-e[j])*(1+4*u); z0=np.zeros(NV)
        if i==j:
            T0=data_jet(e[i],e[i+1],2*n-1)
            for q,t in enumerate(T0):
                p=Cc[k_][q]; a1=np.zeros((2*n-1,1))
                for ii in range(n):
                    for jj in range(n): v=.5*(-1.)**ii*p[ii,jj]; a1[ii+jj,0]+=v; a1[abs(ii-jj),0]+=v
                z0[q]=(TM(a1,4*n*u*l1(p))-t).sup()
        else:
            kb=(i,j-1);ka=(i+1,j)
            for q in range(15): z0[q]=l1(edge_vals(Cc[k_][q],1,-1)-edge_vals(Cc[kb][q],1,1))+4*n*u*(l1(Cc[k_][q])+l1(Cc[kb][q]))+z[kb][q]
            for q in range(15,18): z0[q]=l1(edge_vals(Cc[k_][q],0,-1)-edge_vals(Cc[ka][q],0,1))+4*n*u*(l1(Cc[k_][q])+l1(Cc[ka][q]))+z[ka][q]
        fac=np.array([Db]*15+[Da]*3); Km=L[:,:,c0]*fac[:,None]; rhs=(z0+fac*defect[k_])*(1+1e-9)+1e-18
        zz=abs(np.linalg.solve(np.eye(NV)-Km,rhs))
        for _ in range(400): zz=(Km@zz+rhs)*(1+1e-11)
        ok=np.all(zz>0) and np.all((Km@zz+rhs)*(1+1e-13)<zz) and np.all(zz<tube)
        if not ok: print('no enclosure in the cell',k_,z0,zz); check('the derivatives are enclosed in every cell',False); finish()
        z[k_]=zz
    Zm=np.array([z[k] for k in keys]).max(0); check('V, V_a, V_aa and W are enclosed in all cells',len(z)==nc,'%d cells, error bounds for A, A_a, A_aa: %.1e %.1e %.1e'%(nc,Zm[0],Zm[5],2*Zm[10]))
    # signs on the zone
    sub=64; g=(np.arange(sub)+.5)/sub*2-1; T=Ch.chebvander(g,n-1); amin=1e99; bmax=-1e99; amax=-1e99; zr=[]
    def box(p,err): v=T@p@T.T; r=(l1(D@p)+l1(p@D.T))/sub*(1+1e-9)+polyval_err(p)+err; return v-r,v+r
    for k_ in keys:
        i,j=k_; x=-e[i+1]+(e[i+1]-e[i])*np.arange(sub+1)/sub; y=e[j]+(e[j+1]-e[j])*np.arange(sub+1)/sub
        rel=((x[1:]>=zone[0]-1e-9)&(x[:-1]<=zone[1]+1e-9))[:,None]&((y[1:]>=zone[2]-1e-9)&(y[:-1]<=zone[3]+1e-9))[None,:]
        if not rel.any(): continue
        l2,h2=box(2*Cc[k_][10],2*z[k_][10]); amin=min(amin,l2[rel].min()); amax=max(amax,h2[rel].max())
        # A_b=Phi_A: bound by X,B where A is small: A_b<=-N X B/2+|A| K; evaluate the TM of Phi_A directly
        P=Phi_generic([TM(p) for p in Cc[k_][:5]+Cc[k_][15:]])[0]; ab_l,ab_h=box(P.p,P.e+float((L[0,:,keys.index(k_)]*z[k_]).sum())*1.0001); bmax=max(bmax,ab_h[rel].max())
        Al,Ah=box(Cc[k_][0],z[k_][0]); A1l,A1h=box(Cc[k_][5],z[k_][5]); ok=rel&(Al<=0)&(Ah>=0)&(A1l<=0)&(A1h>=0)
        if ok.any(): ii,jj=np.where(ok); rl,rh=box(Cc[k_][3],z[k_][3]); ml,mh=box(Cc[k_][4],z[k_][4]); zr.append((x[ii.min()],x[ii.max()+1],y[jj.min()],y[jj.max()+1],rl[ok].min(),rh[ok].max(),(2*mh/rl)[ok].max(),(2*ml/rh)[ok].min()))
    check('A_aa > 0 and A_b < 0 in the whole zone',amin>0 and bmax<0,'A_aa in [%.2f, %.2f], A_b <= %.4f'%(amin,amax,bmax))
    zr=np.array(zr); q=(zr[:,0].min(),zr[:,1].max(),zr[:,2].min(),zr[:,3].max(),zr[:,4].min(),zr[:,5].max(),zr[:,7].min(),zr[:,6].max())
    print('A = A_a = 0 is only possible for a in [%.5f, %.5f], b in [%.5f, %.5f]'%q[:4])
    check('so the first singular sphere has r in [0.8531, 0.8533] and 2m/r in [0.464, 0.465]',q[4]>=.8531 and q[5]<=.8533 and q[6]>=.464 and q[7]<=.465,'r in [%.5f, %.5f], 2m/r in [%.4f, %.4f]'%q[4:])


def static_regions(bout,ain):
    """(d): in the static regions g_tt = -r, g^rr = 4/7, so sqrt(r) changes with the rate k = sqrt(4/7)/2 along light rays and c k along sound
    rays, and a point with the labels (a, b) has the time t = (sqrt(b) - sqrt(-a))/(2 c k). bout: b of the slice at a = -1; ain: its a at b = 0.8"""
    k=.5*np.sqrt(4/7); ck=k/np.sqrt(3); up=1+1e-9; t1=(np.sqrt(bout)-1)/(2*ck)*up; t2=(np.sqrt(.8)-np.sqrt(-ain))/(2*ck)*up
    b1=(np.sqrt(1.2)+2*ck*t1)**2*up; b2=(np.sqrt(.62)+2*ck*t2)**2*up
    check('(d) the slice through p1 stays below b = 1.4 at a = -1.2 and below b = 0.8 at a = -0.62',b1<1.4 and b2<.8,'b <= %.4f and b <= %.4f; static times %.4f, %.4f'%(b1,b2,t1,t2))
    f1=(np.sqrt(.8)-(ck+k)*t2)**2/up; f2=(1+(ck+k)*t1)**2*up
    check('the two light rays from the cusp to the past reach t = 0 inside 0.62 < r < 1.2',f1>.62 and f2<1.2,'r >= %.4f and r <= %.4f'%(f1,f2))


def comparison(s,C,z,keys,e):
    """(e)"""
    rng=np.random.default_rng(5); e2=np.unique(np.concatenate([e,.5*(e[1:]+e[:-1])])); f=Smooth(Datum(e2,Cheb(22)),e2,22); w=np.zeros(8); v=0
    for t in range(4000):
        k=keys[rng.integers(len(keys))]; i,j=k; a=-e[i+1]+(e[i+1]-e[i])*rng.uniform(.001,.999); b=e[j]+(e[j+1]-e[j])*rng.uniform(.001,.999)
        if a+b<=1e-9: continue
        V1,W1=s.ev(a,b,k); V2,W2=f.ev(a,b); q=abs(np.concatenate([V1-V2,W1-W2]))/(z[k]+1e-13); w=np.maximum(w,q); v+=(q>1).any()
    check('(e) at 4000 random points the difference to a finer solution is not larger than the error bounds',v==0,'largest ratios '+' '.join('%.2f'%x for x in w))
    k=keys[len(keys)//2]; i,j=k; Z=[TM(p) for p in C[k]]; h=.5*(e[j+1]-e[j]); defect=lambda: (deriv(Z[0],1)-Phi_generic(Z)[0]*h).sup()/h
    d0=defect(); E.c_=Const(1.000001/np.sqrt(3.)); d1=defect(); E.c_=Const(1/np.sqrt(3.))
    check('control: 1/sqrt3 replaced by 1.000001/sqrt3 gives a much larger defect of the equation for A',d1>1e3*d0,'%.1e instead of %.1e'%(d1,d0))


if __name__ == '__main__':
    algebra()
    s,C,z,keys,e,i1,i2,ac,bc,n = existence()
    bout,ain = signs(s,C,z,keys,e,i1,i2,ac,bc,n)
    cusp()
    static_regions(bout,ain)
    comparison(s,C,z,keys,e)
    finish()
