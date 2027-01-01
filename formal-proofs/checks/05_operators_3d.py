"""Lemma 6.1(a) in three variables: e = R e + L_g S e on a curved stationary metric with shift, at two points. In polar
coordinates y = z + rho omega the operator S is
  sqrt|g| S e(z) = int_{S^2} domega int_0^inf drho e(y) sqrt|g|(y) [e_0^T V(y<-z) omega^i Q_i(z)]
                   int_0^inf dtau (rho+tau)^2 phi_0(z - tau omega),
with the propagator V of the system (6.4). L_g is taken by differences of fourth order with a given spacing. The remainder has
to fall with the spacing; the integrals have an error that does not depend on it.
Use: 05_operators_3d.py [number of processes, default 2]"""
import sys
import numpy as np
from report import check, finish


def ricci_scalar(g,dg,ddg):
    # dg[c,a,b]=d_c g_ab ; ddg[c,d,a,b]
    gi=np.linalg.inv(g); n=len(g)
    G1=0.5*(np.einsum('bac->abc',dg)+np.einsum('cab->abc',dg)-np.einsum('abc->abc',dg)) # G_{a,bc}
    G=np.einsum('ad,dbc->abc',gi,G1)
    # R_abcd = 1/2( d_b d_c g_ad + d_a d_d g_bc - d_a d_c g_bd - d_b d_d g_ac)+ g_ef(G^e_bc G^f_ad - G^e_bd G^f_ac)
    R=0.5*(np.einsum('bcad->abcd',ddg)+np.einsum('adbc->abcd',ddg)-np.einsum('acbd->abcd',ddg)-np.einsum('bdac->abcd',ddg))
    R=R+np.einsum('ebc,ead->abcd',G1,G)-np.einsum('ebd,eac->abcd',G1,G)
    Ric=np.einsum('ac,abcd->bd',gi,R)
    return np.einsum('bd,bd',gi,Ric),Ric,gi


rng=np.random.default_rng(3)
AMP=.12
W=[(AMP*(lambda a:a+a.T)(rng.normal(size=(4,4)))/2,rng.normal(size=3)*1.1,rng.uniform(0,6)) for _ in range(4)]
eta4=np.diag([-1.,1,1,1])
def jet(x):      # x (...,3) -> g,dg,ddg with derivative indices in 0..3 (0 = time, zero)
    sh=x.shape[:-1];g=np.zeros(sh+(4,4))+eta4;dg=np.zeros(sh+(4,4,4));dd=np.zeros(sh+(4,4,4,4))
    for c,k,ph in W:
        th=x@k+ph;kk=np.r_[0,k];s=np.sin(th)[...,None,None];co=np.cos(th)
        g=g+s*c;dg=dg+co[...,None,None,None]*np.einsum('a,bc->abc',kk,c);dd=dd-np.sin(th)[...,None,None,None,None]*np.einsum('a,b,cd->abcd',kk,kk,c)
    return g,dg,dd
def geom(x):     # vectorised: sqrt|g|, M_i (3,4,4) in F=(f,d1f,d2f,d3f)
    g,dg,dd=jet(x);gi=np.linalg.inv(g)
    G1=.5*(np.einsum('...bac->...abc',dg)+np.einsum('...cab->...abc',dg)-dg)
    G=np.einsum('...ad,...dbc->...abc',gi,G1)
    R=.5*(np.einsum('...bcad->...abcd',dd)+np.einsum('...adbc->...abcd',dd)-np.einsum('...acbd->...abcd',dd)-np.einsum('...bdac->...abcd',dd))
    R=R+np.einsum('...ebc,...ead->...abcd',G1,G)-np.einsum('...ebd,...eac->...abcd',G1,G)
    Ric=np.einsum('...ac,...abcd->...bd',gi,R);Rs=np.einsum('...bd,...bd->...',gi,Ric)
    M=np.zeros(x.shape[:-1]+(3,4,4));
    for i in range(3):
        M[...,i,0,i+1]=1
        M[...,i,1:,0]=(Ric-Rs[...,None,None]/3*g)[...,i+1,1:]
        M[...,i,1:,1:]=np.swapaxes(G[...,1:,i+1,1:],-1,-2)
    return np.sqrt(-np.linalg.det(g)),M,g,gi
# angular grid
NA,NR,SP=24,44,(.05,.1/3,.025)
nu,nph=NA,2*NA
mu,wm=np.polynomial.legendre.leggauss(nu);ph=2*np.pi*np.arange(nph)/nph
om=np.stack([np.sqrt(1-mu[:,None]**2)*np.cos(ph),np.sqrt(1-mu[:,None]**2)*np.sin(ph),mu[:,None]+0*ph],-1).reshape(-1,3);wo=np.repeat(wm*2*np.pi/nph,nph)
c0=np.array([0.,.1,-.1]);s0=.30     # phi_0
ce=np.array([.35,-.2,.25]);se=.33    # e
etaf=lambda x:np.exp(-((x-c0)**2).sum(-1)/2/s0**2)/(2*np.pi*s0**2)**1.5
ef=lambda x:np.exp(-((x-ce)**2).sum(-1)/2/se**2)*(1+np.sin(3*x[...,0])+x[...,1])
L=3.0;nr=NR;h=L/nr
def rays(z):     # row vectors r(rho)=e0^T U(z+rho w <- z), RK4 on the transposed inverse flow: dU/drho = w^iM_i(y) U
    U=np.zeros((len(om),4,4))+np.eye(4);out=[U[:,0].copy()]
    A=lambda r:np.einsum('ni,nijk->njk',om,geom(z+r*om)[1])
    Aa=A(0.)
    for j in range(nr):
        Ab=A((j+.5)*h);Ac=A((j+1)*h)
        k1=Aa@U;k2=Ab@(U+h/2*k1);k3=Ab@(U+h/2*k2);k4=Ac@(U+h*k3);U=U+h/6*(k1+2*k2+2*k3+k4);Aa=Ac;out.append(U[:,0].copy())
    return np.array(out)      # (nr+1, nom, 4)
r=h*np.arange(nr+1);wr=np.ones(nr+1);wr[1:-1:2]=4;wr[2:-1:2]=2;wr*=h/3
def pre(z):
    ro=rays(z);y=z+r[:,None,None]*om;sq=geom(y)[0];ey=ef(y)*sq;return ro,y,ey
def S(z):
    ro,y,ey=pre(z);sq,M,g,gi=geom(z)
    et=etaf(z-r[:,None,None]*om)                       # tau grid = r grid
    m=[np.einsum('t,t,tn->n',wr,r**p,et) for p in (0,1,2)]
    I=np.einsum('r,rn,rnj->nj',wr*1.,ey*(r[:,None]**2*m[0]+2*r[:,None]*m[1]+m[2]),ro)     # (n,4)
    # q -> w^i (Q_i q)_j = w^i (q_ij - g_ij tr q/3); as a contravariant tensor paired with q_ab
    P=np.einsum('n,ni,nj->ij',wo,om,I[:,1:]);T=np.zeros((4,4));T[1:,1:]=P
    T=T-gi/3*np.einsum('ij,ij',P,g[1:,1:]);T=(T+T.T)/2/sq
    return g@T@g                                        # indices down
def Rv(x):       # phi_0(x)*int u(y,x) e sqrt g dy
    ro,y,ey=pre(x);return etaf(x)*np.einsum('n,r,rn,rnj->j',wo,wr*r**2,ey,ro)
def fd(F,x,d):   # value, first, second derivatives, 4th order
    f0=F(x);D1=[];D2=[[0]*3 for _ in range(3)];E=np.eye(3)*d;v={}
    c1={-2:1/12,-1:-2/3,1:2/3,2:-1/12};c2={-2:-1/12,-1:4/3,0:-5/2,1:4/3,2:-1/12}
    for i in range(3):
        for a in c1: v[i,a]=F(x+a*E[i])
        v[i,0]=f0;D1.append(sum(c1[a]*v[i,a] for a in c1)/d);D2[i][i]=sum(c2[a]*v[i,a] for a in c2)/d**2
    for i in range(3):
        for j in range(i):
            s=0
            for a in (-1,1):
                for b in (-1,1): s=s+a*b*(4/3*F(x+a*E[i]+b*E[j])/4-F(x+2*a*E[i]+2*b*E[j])/48)
            D2[i][j]=D2[j][i]=s/d**2
    return f0,np.array(D1),np.array(D2)
def Lg(x,d=.05):
    h0,h1,h2=fd(S,x,d);g,dg,dd=jet(x);H1=np.zeros((4,4,4));H1[1:]=h1;H2=np.zeros((4,)*4);H2[1:,1:]=h2;e=1e-4
    f=lambda t:ricci_scalar(g+t*h0,dg+t*H1,dd+t*H2)[0];return (f(e)-f(-e))/2/e
def R(x,d=.05):
    v0=Rv(x);E=np.eye(3)*d;div=sum((2/3*(Rv(x+E[i])-Rv(x-E[i]))-1/12*(Rv(x+2*E[i])-Rv(x-2*E[i])))[i+1]/d for i in range(3))
    return (v0[0]-div)/geom(x)[0]
def one(a):
    x=np.array(a[0]);return ef(x),R(x,a[1]),Lg(x,a[1])
if __name__=="__main__":
    from multiprocessing import Pool
    print('scalar curvature at 0:',round(float(ricci_scalar(*jet(np.zeros(3)))[0]),4),' g(0) =',np.round(jet(np.zeros(3))[0],3).tolist(),flush=True)
    pts=([.35,-.2,.25],[.1,0,.1]);jobs=[(p,d) for p in pts for d in SP]
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 2) as P: res=dict(zip([(tuple(p),d) for p,d in jobs],P.imap(one,jobs)))
    for p in pts:
        q=[]
        for d in SP:
            a,b,c=res[tuple(p),d];q.append(abs(a-b-c));print(p,f'spacing {d:.4f}:  e = {a:.6f}  R e = {b:.6f}  L_g S e = {c:.6f}  remainder {a-b-c:9.1e}')
        check(f'point {p}: the remainder falls with the spacing and is at most 1e-3 at the end',q[2]<q[1]<q[0] and q[2]<1e-3,' '.join(f'{v:.1e}' for v in q))
        check(f'point {p}: neither R e nor L_g S e alone is e',min(abs(a-b),abs(a-c))>.01)
    finish()
