"""The strict subsolution of Theorem F (Section 9) for the Kerr metric and dust, e = 2, with 45 digits: the static ball of
Lemma 9.1, the metric (9.10), the current (9.12). At 60 points in the ball the eigenvalues of the stress A_0, divided by the
pressure p_* of the ball, have to be positive; by Lemma 9.3 they tend to 1, 1, 1, 3/2 for R/M -> infinity.
The cut-off functions are built from exp(-1/t); the values of R/M at which the inequality begins to hold depend on them.
Use: 09_kerr_body.py [number of processes, default 2]"""
import sys
import mpmath as mp
import numpy as np
from report import check, finish


class J:
    """value, gradient and Hessian of a function"""
    __slots__=('v','g','h')
    def __init__(s,v,g=None,h=None):
        s.v=v; s.g=g; s.h=h
    @staticmethod
    def var(x):
        n=len(x); out=[]
        for i in range(n):
            g=np.array([mp.mpf(1 if j==i else 0) for j in range(n)],dtype=object); h=np.array([[mp.mpf(0)]*n]*n,dtype=object); out.append(J(mp.mpf(x[i]),g,h))
        return out
    def _c(s,o): return o if isinstance(o,J) else J(mp.mpf(o),s.g*0,s.h*0)
    def __add__(s,o): o=s._c(o); return J(s.v+o.v,s.g+o.g,s.h+o.h)
    __radd__=__add__
    def __neg__(s): return J(-s.v,-s.g,-s.h)
    def __sub__(s,o): return s+(-s._c(o))
    def __rsub__(s,o): return s._c(o)-s
    def __mul__(s,o):
        if not isinstance(o,J): o=mp.mpf(o); return J(s.v*o,s.g*o,s.h*o)
        gg=np.outer(s.g,o.g); return J(s.v*o.v,s.v*o.g+o.v*s.g,s.v*o.h+o.v*s.h+gg+gg.T)
    __rmul__=__mul__
    def f(s,a,b,c): return J(a,b*s.g,b*s.h+c*np.outer(s.g,s.g))
    def inv(s): return s.f(1/s.v,-1/s.v**2,2/s.v**3)
    def __truediv__(s,o): return s*o.inv() if isinstance(o,J) else s*(1/mp.mpf(o))
    def __rtruediv__(s,o): return s.inv()*o
    def sqrt(s): r=mp.sqrt(s.v); return s.f(r,1/(2*r),-1/(4*r**3))
    def exp(s): e=mp.exp(s.v); return s.f(e,e,e)
    def __pow__(s,n):
        n=int(n); return s.f(s.v**n,n*s.v**(n-1) if n else mp.mpf(0),n*(n-1)*s.v**(n-2) if n>1 or n<0 else mp.mpf(0))
def einstein(g):
    """g: 4x4 of jets in the spatial (static) or all variables; returns g, g^-1, T^{ab} = G^{ab}/8 pi, R, R_ab"""
    n=len(g[0][0].g); off=4-n
    z=mp.mpf(0)
    G=mp.matrix(4,4)
    for a in range(4):
        for b in range(4): G[a,b]=g[a][b].v
    Gi=G**-1; gi=np.array([[Gi[a,b] for b in range(4)] for a in range(4)],dtype=object)
    d=np.array([[[z]*4]*4]*4,dtype=object); dd=np.array([[[[z]*4]*4]*4]*4,dtype=object) # d[c][a][b]
    for a in range(4):
        for b in range(4):
            for i in range(n):
                d[i+off,a,b]=g[a][b].g[i]
                for j in range(n): dd[i+off,j+off,a,b]=g[a][b].h[i,j]
    Gl=(np.transpose(d,(1,0,2))+np.transpose(d,(1,2,0))-d)/2  # Gl[a][b][c] = (d_b g_ac + d_c g_ab - d_a g_bc)/2
    Gu=np.tensordot(gi,Gl,1)
    # R_abcd = 1/2(d_b d_c g_ad + d_a d_d g_bc - d_a d_c g_bd - d_b d_d g_ac)+ g_ef(G^e_bc G^f_ad - G^e_bd G^f_ac)
    R=(np.einsum('bcad->abcd',dd)+np.einsum('adbc->abcd',dd)-np.einsum('acbd->abcd',dd)-np.einsum('bdac->abcd',dd))/2
    A=np.tensordot(Gl,Gu,axes=([0],[0])) # A[b,c,a,d]=G_{e bc}G^e_{ad}
    R=R+np.einsum('bcad->abcd',A)-np.einsum('bdac->abcd',A)
    Ric=np.tensordot(gi,R,axes=([0,1],[0,2]))
    S=(gi*Ric).sum(); g0=np.array([[G[a,b] for b in range(4)] for a in range(4)],dtype=object)
    Gd=Ric-g0*S/2
    return g0,gi,gi.dot(Gd).dot(gi)/(8*mp.pi),S,Ric


mp.mp.dps=45
def kerr(M,a):
    """the Kerr metric in the coordinates of the text; |a| > M is allowed"""
    M=mp.mpf(M);a=mp.mpf(a); s2=M*M-a*a; b=-s2
    def f(X):
        x,y,z=X; r2=x*x+y*y+z*z; rc2=x*x+y*y; rc=rc2.sqrt()
        q=M*M/(4*r2)
        fw=1-q; fz=1+q; sw=-1; sz=1
        w=rc*fw; Z=z*fz
        # w=sqrt(R^2+b) sin, Z=R cos : R^4 -(w^2+Z^2-b)R^2 - b Z^2=0
        B=w*w+Z*Z-b; R2=(B+(B*B+4*b*Z*Z).sqrt())/2; R=R2.sqrt(); c=Z/R; S2=1-c*c; si=S2.sqrt(); rb=R+M
        De=R2-s2; Sg=rb*rb+a*a*c*c
        gtt=-(1-2*M*rb/Sg); gtp=-2*M*a*rb*S2/Sg; gpp=(rb*rb+a*a+2*M*a*a*rb*S2/Sg)*S2
        v=[x,y,z]
        drc=[x/rc,y/rc,x*0]; dq=[-2*q*v[i]/r2 for i in range(3)]
        dw=[drc[i]*fw+sw*rc*dq[i] for i in range(3)]; dZ=[z*dq[i]*sz+(fz if i==2 else x*0) for i in range(3)]
        rt=(R2+b).sqrt()
        # dw = R si/rt dR + rt c dth ; dZ = c dR - R si dth
        a11=R*si/rt;a12=rt*c;a21=c;a22=-R*si; det=a11*a22-a12*a21
        dR=[(a22*dw[i]-a12*dZ[i])/det for i in range(3)]; dt=[(a11*dZ[i]-a21*dw[i])/det for i in range(3)]
        dp=[-y/rc2,x/rc2,x*0]
        g=[[None]*4 for _ in range(4)]; g[0][0]=gtt
        for i in range(3):
            g[0][i+1]=g[i+1][0]=gtp*dp[i]
            for j in range(3): g[i+1][j+1]=Sg/De*dR[i]*dR[j]+Sg*dt[i]*dt[j]+gpp*dp[i]*dp[j]
        return g
    return f
def schw(M):
    M=mp.mpf(M)
    def f(X):
        r=(X[0]*X[0]+X[1]*X[1]+X[2]*X[2]).sqrt(); h=M/2/r; o=r*0
        g=[[o]*4 for _ in range(4)]; g[0][0]=-((1-h)/(1+h))**2
        for i in range(1,4): g[i][i]=(1+h)**4
        return g
    return f
class Ball:
    """the static ball of Lemma 9.1: power series in r^2 for psi, N psi, p, by iteration"""
    def __init__(b,m,e=2,n=22):
        b.m=m=mp.mpf(m); b.e=e; b.n=n
        mul=lambda A,B:[sum(A[i]*B[k-i] for i in range(k+1)) for k in range(n)]
        base=[mp.binomial(e,k)*(-1)**k if k<=e else mp.mpf(0) for k in range(n)]
        one=[mp.mpf(1)]+[mp.mpf(0)]*(n-1)
        def inv(A):
            B=[1/A[0]]
            for k in range(1,n): B.append(-sum(A[i]*B[k-i] for i in range(1,k+1))/A[0])
            return B
        psi=one[:];chi=one[:];p=[mp.mpf(0)]*n
        def solve(rhs): # Delta f = rhs inside, f = 1 + A/r outside, C^1
            f=[mp.mpf(0)]*(n)
            for k in range(n-1): f[k+1]=rhs[k]/((2*k+2)*(2*k+3))
            f1=sum(f);df=sum(2*k*f[k] for k in range(n)); f[0]=1-f1-df  # f+f'=1 at r=1
            return f
        for it in range(40):
            p2=mul(psi,psi);p5=mul(mul(p2,p2),psi)
            I=4*mp.pi*sum(mul(base,p5)[k]/(2*k+3) for k in range(n)); c=1/I; eps=[m*c*q for q in base]
            N=mul(chi,inv(psi))
            psi2=solve([-2*mp.pi*q for q in mul(eps,p5)])
            chi2=solve([2*mp.pi*q for q in mul(mul(N,p5),[eps[k]+6*p[k] for k in range(n)])])
            Ni=inv(N); dN=[(k+1)*N[k+1] for k in range(n-1)]+[mp.mpf(0)]
            q=mul(mul([eps[k]+p[k] for k in range(n)],dN),Ni) # -dp/ds
            pn=[mp.mpf(0)]+[-q[k]/(k+1) for k in range(n-1)]; pn[0]=-sum(pn)
            er=max(abs(psi2[k]-psi[k])+abs(chi2[k]-chi[k])+abs(pn[k]-p[k]) for k in range(n)); psi,chi,p=psi2,chi2,pn
            if er<mp.mpf(10)**-42: break
        b.c=c;b.psi=psi;b.chi=chi;b.p=p;b.er=er
    def ev(b,A,s):
        r=s*0+A[-1]
        for q in A[-2::-1]: r=r*s+q
        return r
    def metric(b,X):
        s=X[0]*X[0]+X[1]*X[1]+X[2]*X[2]; o=s*0
        ps=b.ev(b.psi,s);N=b.ev(b.chi,s)/ps; g=[[o]*4 for _ in range(4)]; g[0][0]=-N*N
        for i in range(1,4): g[i][i]=ps**4
        return g
def cut(t):  # smooth, 0 for t<=0, 1 for t>=1
    if t.v<=0: return t*0
    if t.v>=1: return t*0+1
    A=(-1/t).exp(); B=(-1/(1-t)).exp(); return A/(A+B)
def matinv(g):
    n=4; o=g[0][0]*0; A=[[g[i][j] for j in range(n)]+[o+(1 if i==j else 0) for j in range(n)] for i in range(n)]
    for i in range(n):
        pv=1/A[i][i]; A[i]=[q*pv for q in A[i]]
        for k in range(n):
            if k!=i:
                f=A[k][i]; A[k]=[A[k][j]-f*A[i][j] for j in range(2*n)]
    return [r[n:] for r in A]
def Q1part(gf,X,epsd,e):
    """(9.7) for X_g at the point X/|X|, constant along the radii"""
    r=(X[0]*X[0]+X[1]*X[1]+X[2]*X[2]).sqrt(); Y=[q/r for q in X]
    g=gf(Y); gi=matinv(g); o=r*0
    xi=[o]+[-q for q in Y]
    x2=sum((gi[i][j]*xi[i]*xi[j] for i in range(1,4) for j in range(1,4)),o)
    k=8*mp.pi*epsd/((e+2)*(e+1))
    # uh_a lower = g_{0a}/sqrt(-g00); X_ab = k u_a u_b ; trace = -k
    return [[-2/x2*(k*g[0][a]*g[0][b]/(-g[0][0])+g[a][b]*k/2) for b in range(4)] for a in range(4)]
def test(a,R,pts,e=2,useQ=True,useJ=True):
    """g_0 of (9.10), J_0 of (9.12), A_0 of Lemma 9.3 at the points pts; the ball has radius 1, M = 1/R"""
    m=1/mp.mpf(R); aa=mp.mpf(a)*m; ball=Ball(m,e); K=kerr(m,aa); Sch=schw(m); epsd=2**e*m*ball.c
    out=[]
    for P in pts:
        X=J.var(P); r=(X[0]*X[0]+X[1]*X[1]+X[2]*X[2]).sqrt(); z=1-r
        g=ball.metric(X); kk=K(X); sc=Sch(X) ; c1=cut((r-mp.mpf('.5'))*4)
        g=[[g[i][j]+c1*(kk[i][j]-sc[i][j]) for j in range(4)] for i in range(4)]
        if useQ and z.v<mp.mpf(1)/8:
            c2=1-cut((z-mp.mpf(1)/16)*16); A=Q1part(K,X,epsd,e); B=Q1part(Sch,X,epsd,e)
            g=[[g[i][j]+c2*z**(e+2)*(A[i][j]-B[i][j]) for j in range(4)] for i in range(4)]
        g0,gi,T,S,_=einstein(g)
        V=mp.sqrt(-g0[0,0]); u=np.array([1/V,0,0,0],dtype=object); ul=g0.dot(u)
        w=T.dot(ul); E=ul.dot(w); varpi=w+E*u  # T^{ab}ul_b=-E u+varpi
        trT=(g0*T).sum(); n=-trT; Sig=trT+E; vp2=varpi.dot(g0).dot(varpi); Nu=mp.sqrt(V*V*vp2*(1 if useJ else 0)+n*(n+Sig/2))
        J0=Nu*u-(V*varpi if useJ else 0*varpi)
        A0=T-np.outer(J0,J0)/n
        # orthonormal frame wrt g0: Cholesky of h=g+2ul ul
        h=mp.matrix((g0+2*np.outer(ul,ul)).tolist()); L=mp.cholesky(h); Am=L.T*mp.matrix(A0.tolist())*L
        pst=ball.ev(ball.p,mp.mpf(r.v)**2)
        ev=mp.eigsy(Am,eigvals_only=True); out.append((float(min(ev)/pst),float(max(ev)/pst),float(n/(m*ball.c*(1-r.v**2)**e)),float((g0*A0).sum()/pst)))
    return out,ball


def case(q):
    a,R,useQ,useJ=q; pts=[]
    for r in ('.3','.55','.6','.65','.69','.695','.7','.72','.8','.88','.9','.92','.95','.99','.999'):
        for th in (0.35,0.9,1.3,1.5707): r=mp.mpf(r); pts.append([r*mp.sin(th)*mp.cos(.7),r*mp.sin(th)*mp.sin(.7),r*mp.cos(th)])
    o,b=test(a,R,pts,useQ=useQ,useJ=useJ); i=min(range(len(o)),key=lambda i:o[i][0])
    return o[i][0],max(q[1] for q in o),float(mp.sqrt(sum(q*q for q in pts[i]))),min(q[2] for q in o),max(q[2] for q in o),float(b.er)
if __name__=='__main__':
    from multiprocessing import Pool
    ev=[];od=[];ts=[]
    for rr in (1e2,1e3,1e4):
        X=J.var([rr*mp.mpf('.6'),rr*mp.mpf('.48'),rr*mp.mpf('.64')]); k=kerr(1,3)(X); s=schw(1)(X); T=einstein(k)[2]
        ev.append(float(max(abs((k[i][j]-s[i][j]).v) for i in range(4) for j in range(4) if (i==0)==(j==0))*rr**3)); od.append(float(max(abs(k[0][j].v) for j in range(1,4))*rr**2)); ts.append(float(abs(T).max()))
    check('Kerr metric with a = 3M: a vacuum metric',max(ts)<1e-40)
    check('(2.10): r^3 times the even part and r^2 times the odd part of its difference to the Schwarzschild metric are bounded',max(ev)<3 and max(od)<4,' '.join(f'{v:.3f}' for v in ev+od))
    jobs=[(a,R,True,True) for a in ('.9','3') for R in (10**3,10**5,10**6)]+[('3',10**6,True,False)]
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 2) as P: res=dict(zip(jobs,P.imap(case,jobs)))
    print('a/M   R/M      least eigenvalue/p_*  at |x|   largest   n/eps_*')
    for q in jobs: v=res[q]; print(f"{q[0]:>3}  {q[1]:.0e}  {v[0]:16.3f}  {v[2]:10.3f}  {v[1]:8.3f}   {v[3]:.4f} to {v[4]:.4f}{'' if q[3] else '   (current without the momentum term)'}")
    m=lambda a,R:res[a,R,True,True][0]
    check('Lemma 9.1: the iteration for the ball has converged',max(v[5] for v in res.values())<1e-40)
    check('a = 0.9M: A_0 > 0 at all points for R = 10^5 M and 10^6 M, not for 10^3 M',m('.9',10**5)>0 and m('.9',10**6)>.95 and m('.9',10**3)<0)
    check('a = 3M: A_0 > 0 at all points for R = 10^6 M, not for 10^3 M and 10^5 M',m('3',10**6)>0 and m('3',10**5)<0 and m('3',10**3)<0)
    check('the largest eigenvalue is close to 3/2',all(abs(v[1]-1.5)<.01 for q,v in res.items() if q[3]))
    check('control: without the momentum term in the current A_0 > 0 fails, also for R = 10^6 M',res['3',10**6,True,False][0]<0)
    finish()
