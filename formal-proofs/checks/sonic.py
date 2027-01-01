"""The spherically symmetric Einstein-Euler equations for p = eps/3 in sonic characteristic labels (a, b), the labels (alpha, beta) of
Section 4.2 of paper 2. The unknowns are V = (A, R_+, X, r, m) and W = (B, R_-, Y) with dV/db = Phi(V, W), dW/da = Psi(V, W), where
  d_a = A L_-,  d_b = B L_+,  L_pm = u pm c n,  R_pm = psi pm l,  l = (sqrt3/4) ln eps,  X = d_a R_+,  Y = d_b R_-,  c = 1/sqrt3.
a increases inwards (label of the outgoing sound rays), b increases outwards (label of the ingoing sound rays). On t = 0 a = -r and
b = r. Units G = c_light = 1.

Smooth:  solution in ordinary floating point arithmetic by Chebyshev polynomials in cells, from data on t = 0.
Shock:   the shock that starts at a cusp (A = A_a = 0), fitted to the jump conditions: collocation in s = sqrt(b - b_*). Behind the shock
         V(a, s), W(a, s) are unknown for a >= alpha(s); V is continuous on s = 0, and W on the shock follows from the jump conditions.
         The label b is taken continuous across the shock.
Datum:   the data of Remark 5.8 of paper 2, m = 3r/14, psi = -0.8 exp(1 - 1/(1 - z^2)) with z = 10 r - 9 for |z| < 1, else psi = 0."""
import numpy as np
from numpy.polynomial import chebyshev as Ch
from scipy.integrate import solve_ivp
c=1/np.sqrt(3.0); N=1/np.sqrt(3.0); M=2/np.sqrt(3.0); PI4=4*np.pi

def rhs_F(Rp,Rm,r,m):
    """F_+, F_- and gradients w.r.t. (Rp,Rm,r,m); also U,Gamma,E"""
    psi=.5*(Rp+Rm); l=.5*(Rp-Rm); E=np.exp(4*c*l); f=1-2*m/r; s=np.sqrt(f)
    sh=np.sinh(psi); ch=np.cosh(psi)
    al=m/r**2+PI4*r*E/3; be=m/r**2-PI4*r*E
    out=[]
    for sg in (1.,-1.):
        F=-(ch*al+sg*c*sh*be)/s-sg*2*c*s*sh/r
        Fpsi=-(sh*al+sg*c*ch*be)/s-sg*2*c*s*ch/r
        El=4*c*E
        Fl=-(ch*PI4*r/3-sg*c*sh*PI4*r)*El/s
        fr=2*m/r**2; fm=-2/r
        alr=-2*m/r**3+PI4*E/3; ber=-2*m/r**3-PI4*E
        core=(ch*al+sg*c*sh*be)
        Fr=-(ch*alr+sg*c*sh*ber)/s+.5*core/s**3*fr-sg*2*c*sh*(.5*fr/s/r-s/r**2)
        Fm=-(ch+sg*c*sh)/r**2/s+.5*core/s**3*fm-sg*2*c*sh*.5*fm/s/r
        out.append((F,.5*(Fpsi+Fl),.5*(Fpsi-Fl),Fr,Fm))
    return out[0],out[1],s*sh,s*ch,E,f

def PhiPsi(V,W):
    A,Rp,X,r,m=V; B,Rm,Y=W
    Fp,Fq,U,G,E,f=rhs_F(Rp,Rm,r,m)
    la=.5*(X-A*Fq[0]); lb=.5*(B*Fp[0]-Y); h=2*U/r
    Ab=-M*lb*A-N*la*B-h*A*B
    Ba=-N*lb*A-M*la*B-h*A*B
    P=E/3
    ra=A*(U-c*G); ma=-PI4*r*r*A*(P*U+c*E*G)
    rb=B*(U+c*G); mb=PI4*r*r*B*(c*E*G-P*U)
    Xb=Ba*Fp[0]+B*(Fp[1]*X+Fp[2]*A*Fq[0]+Fp[3]*ra+Fp[4]*ma)
    Ya=Ab*Fq[0]+A*(Fq[1]*B*Fp[0]+Fq[2]*Y+Fq[3]*rb+Fq[4]*mb)
    return np.array([Ab,B*Fp[0],Xb,rb,mb]),np.array([Ba,A*Fq[0],Ya])

# ---- Chebyshev tools -------------------------------------------------------
class Cheb:
    def __init__(s,n):
        s.n=n; s.x=-np.cos(np.pi*np.arange(n)/(n-1))
        s.T=Ch.chebvander(s.x,n-1); s.Ti=np.linalg.inv(s.T)
        # integration from -1
        I=np.zeros((n,n))
        for k in range(n):
            e=np.zeros(n); e[k]=1; q=Ch.chebint(e,lbnd=-1); I[:,k]=Ch.chebval(s.x,q)
        s.Q=I@s.Ti
        s.D=np.zeros((n,n))
        for k in range(n):
            e=np.zeros(n); e[k]=1
            s.D[:,k]=Ch.chebval(s.x,Ch.chebder(e)) if k>0 else 0
        s.D=s.D@s.Ti
    def interp(s,x):
        x=np.atleast_1d(np.asarray(x,float)); return Ch.chebvander(x,s.n-1)@s.Ti

def bump(z):
    z=np.asarray(z,float); out=np.zeros_like(z); k=np.abs(z)<1
    out[k]=np.exp(1-1/(1-z[k]**2)); return out
def dbump(z):
    z=np.asarray(z,float); out=np.zeros_like(z); k=np.abs(z)<1
    q=1-z[k]**2; out[k]=np.exp(1-1/q)*(-2*z[k]/q**2); return out

AMP=-.8; R0,WW=.9,.1                       # amplitude, centre and half of the width of the pulse
class Datum:
    """values of l and m and their r-derivatives; L, Mm: values at the Chebyshev nodes of the radial cells with the given edges"""
    def __init__(s,edges,ch):
        s.edges=np.array(edges); s.L=[]; s.Mm=[]
        for i in range(len(edges)-1):
            l,m=s.lm(edges[i]+.5*(edges[i+1]-edges[i])*(ch.x+1)); s.L.append(l); s.Mm.append(m)
    def psi(s,r): return AMP*bump((r-R0)/WW)
    def dpsi(s,r): return AMP*dbump((r-R0)/WW)/WW
    def lm(s,r):
        q=1+4/3*np.sinh(s.psi(r))**2; return (np.sqrt(3)/4)*np.log(3/(56*np.pi*r*r*q)),3*r/14
    def lm_rhs(s,r,l,m):
        p=s.psi(r); q=1+4/3*np.sinh(p)**2; return (np.sqrt(3)/4)*(-2/r-8/3*np.sinh(p)*np.cosh(p)*s.dpsi(r)/q),3/14+0*r

def init_VW(d,r,l,m):
    """V,W on t=0 at points r"""
    psi=d.psi(r); dl,dm=d.lm_rhs(r,l,m); dp=d.dpsi(r)
    Rp=psi+l; Rm=psi-l
    Fp,Fq,U,G,E,f=rhs_F(Rp,Rm,r,m)
    # t_a=t_b: A(G-cU)=B(G+cU); r_b-r_a=1
    q=(G+c*U)/(G-c*U); B=1/((U+c*G)-q*(U-c*G)); A=q*B
    X=B*Fp[0]-(dp+dl); Y=(dp-dl)+A*Fq[0]
    return np.array([A,Rp,X,r,m]),np.array([B,Rm,Y])

class Smooth:
    """solve on all cells [a_i]x[b_j], a cells = -(r cells), future of t=0 (diagonal cells are solved on the whole square)"""
    def __init__(s,data,redges,n=20,jmax=None):
        """redges: edges of the radial cells (r_0<...<r_K); jmax(i,j): cells to be computed (default: all)"""
        ch=Cheb(n); s.ch=ch; s.K=K=len(redges)-1; s.e=np.array(redges); s.data=data
        s.V={};s.W={}; e=s.e; tot=0
        for i in range(K):
            r=e[i]+.5*(e[i+1]-e[i])*(ch.x+1); r[0]=e[i]; r[-1]=e[i+1]
            V0,W0=init_VW(data,r,data.L[i],data.Mm[i])
            # a node p <-> r node n-1-p
            V0a=V0[:,::-1]; W0b=W0
            h=.5*(e[i+1]-e[i]); Q=ch.Q
            V=np.repeat(V0a[:,:,None],n,2); W=np.repeat(W0b[:,None,:],n,1)
            for it in range(200):
                Ph,Ps=PhiPsi(V,W)
                IV=h*np.einsum('kpj,qj->kpq',Ph,Q); IW=h*np.einsum('kjq,pj->kpq',Ps,Q)
                # subtract value at the diagonal: for V(p,.) start b-node n-1-p ; for W(.,q) start a-node n-1-q
                dV=np.stack([IV[:,p,n-1-p] for p in range(n)],1); dW=np.stack([IW[:,n-1-q,q] for q in range(n)],1)
                Vn=V0a[:,:,None]+IV-dV[:,:,None]; Wn=W0b[:,None,:]+IW-dW[:,None,:]
                err=max(abs(Vn-V).max(),abs(Wn-W).max()); V,W=Vn,Wn
                if err<3e-14: break
            tot+=it
            s.V[i,i]=V; s.W[i,i]=W
        # cell (i,j): a in [-e[i+1],-e[i]], b in [e[j],e[j+1]], j>i future. bottom neighbour (i,j-1), left(a smaller) neighbour (i+1,j)
        for d_ in range(1,K):
            for i in range(K-d_):
                j=i+d_
                if jmax is not None and not jmax(i,j): continue
                if (i,j-1) not in s.V or (i+1,j) not in s.W: continue
                V0=s.V[i,j-1][:,:,-1]; W0=s.W[i+1,j][:,-1,:]
                ha=.5*(e[i+1]-e[i]); hb=.5*(e[j+1]-e[j])
                V=np.repeat(V0[:,:,None],n,2); W=np.repeat(W0[:,None,:],n,1); ok=False
                for it in range(200):
                    Ph,Ps=PhiPsi(V,W)
                    Vn=V0[:,:,None]+hb*np.einsum('kpj,qj->kpq',Ph,ch.Q)
                    Wn=W0[:,None,:]+ha*np.einsum('kjq,pj->kpq',Ps,ch.Q)
                    err=max(abs(Vn-V).max(),abs(Wn-W).max()); V,W=Vn,Wn
                    if not np.isfinite(err) or err>1e6: break
                    if err<3e-14*max(1,abs(V).max()): ok=True;break
                    if it>60 and err<1e-11: ok=True;break
                if not ok: continue
                tot+=it
                s.V[i,j]=V; s.W[i,j]=W
        s.iters=tot
    def cell(s,a,b):
        i=int(np.clip(np.searchsorted(-s.e[::-1],a,side='right')-1,0,s.K-1)); i=s.K-1-i
        j=int(np.clip(np.searchsorted(s.e,b,side='right')-1,0,s.K-1))
        return i,j
    def ev(s,a,b,ij=None):
        """(V,W) at one point"""
        i,j=ij or s.cell(a,b); e=s.e
        if (i,j) not in s.V:
            raise KeyError((i,j,a,b))
        xa=2*(a+e[i+1])/(e[i+1]-e[i])-1; xb=2*(b-e[j])/(e[j+1]-e[j])-1
        pa=s.ch.interp(xa)[0]; pb=s.ch.interp(xb)[0]
        return np.einsum('kpq,p,q->k',s.V[i,j],pa,pb),np.einsum('kpq,p,q->k',s.W[i,j],pa,pb)
    def Aders(s,a,b,ij=None):
        """A, A_a, A_b, A_aa, A_ab, A_bb"""
        i,j=ij or s.cell(a,b); e=s.e; D=s.ch.D
        ha=2/(e[i+1]-e[i]); hb=2/(e[j+1]-e[j])
        xa=ha*(a+e[i+1])-1; xb=hb*(b-e[j])-1
        pa=s.ch.interp(xa)[0]; pb=s.ch.interp(xb)[0]; Am=s.V[i,j][0]
        da=ha*(pa@D); daa=ha*(da@D); db=hb*(pb@D); dbb=hb*(db@D)
        return pa@Am@pb,da@Am@pb,pa@Am@db,daa@Am@pb,da@Am@db,pa@Am@dbb, ha*(daa@D)@Am@pb

def find_cusp(s,a,b):
    """Newton for A=0, A_a=0"""
    for it in range(60):
        ij=s.cell(a,b); A,Aa,Ab,Aaa,Aab,Abb,_=s.Aders(a,b,ij)
        J=np.array([[Aa,Ab],[Aaa,Aab]]); d=np.linalg.solve(J,[-A,-Aa])
        f=min(1,.02/max(abs(d).max(),1e-300)); a+=f*d[0]; b+=f*d[1]
        if abs(d).max()<1e-14: break
    return a,b

def scan_first(s):
    """smallest b on A=0 on the nodes: coarse search. returns (a,b,min over grid of B)"""
    best=None; Bmin=1e9
    for (i,j),V in s.V.items():
        A=V[0]; Bmin=min(Bmin,s.W[i,j][0].min())
        neg=np.where(A.min(axis=0)<0)[0]
        if len(neg):
            q=neg[0]; p=A[:,q].argmin(); e=s.e
            aa=-e[i+1]+.5*(e[i+1]-e[i])*(s.ch.x[p]+1); bb=e[j]+.5*(e[j+1]-e[j])*(s.ch.x[q]+1)
            if j>=i and aa+bb>0 and (best is None or bb<best[1]): best=(aa,bb)
    return best,Bmin

def static_eps1(d):
    """density at r=1 (outer edge) at t=0"""
    k=int(np.argmin(abs(d.edges-1.0))); return np.exp(4*c*d.L[k-1][-1])

def time_front(s,b1,eps1):
    """t on the front a=-1 for 1<=b<=b1: dt/db=B/alpha, alpha=(eps1/eps)^(1/4). Returns piecewise antiderivative data"""
    e=s.e; k=int(np.argmin(abs(e-1.0))); out=[]; t=0.
    # cell row i=k (a in [-e[k+1],-1]) last a-node is a=-1
    for j in range(k,s.K):
        if (k,j) not in s.V: break
        V=s.V[k,j][:,-1,:]; W=s.W[k,j][:,-1,:]; E=np.exp(2*c*(V[1]-W[1])); al=(eps1/E)**.25
        h=.5*(e[j+1]-e[j]); I=t+h*(s.ch.Q@(W[0]/al)); out.append((e[j],e[j+1],I,V[3].copy())); t=I[-1]
    return out
def time_at_front(tf,ch,b):
    for lo,hi,I,R in tf:
        if b<=hi+1e-14: return float((ch.interp(2*(b-lo)/(hi-lo)-1)@I)[0])
    raise ValueError(b)
def tortoise(tf,ch,r):
    """static region: int_1^r dr/(c alpha sqrt f) = time at which the front a=-1 is at r"""
    for lo,hi,I,R in tf:
        if r<=R[-1]+1e-14:
            x=2*(r-R[0])/(R[-1]-R[0])-1
            for it in range(50):
                q=ch.interp(x)[0]; dx=(r-q@R)/(q@(ch.D@R)); x+=dx
                if abs(dx)<1e-15: break
            return float(ch.interp(x)[0]@I)
    raise ValueError(r)

def time_of(s,tf,a,b,rtol=1e-12):
    """polar time of the point (a,b), a>=-1, by integrating e_1 (t=const) outwards to the front a=-1.
    Rescaled field: db/dx = A(Gamma/c-U), da/dx=-B(Gamma/c+U); a is used as parameter."""
    if a<=-1: return tortoise(tf,s.ch,s.ev(a,b)[0][3])-tortoise(tf,s.ch,-a)
    def g(x,y):
        V,W=s.ev(x,y[0]); r=V[3]; f=1-2*V[4]/r; sf=np.sqrt(f); psi=.5*(V[1]+W[1]); U=sf*np.sinh(psi); G=sf*np.cosh(psi)
        return [-V[0]*(G/c-U)/(W[0]*(G/c+U))]
    # integrate cell by cell in a (piecewise polynomial right side)
    y=b; x=a; cuts=[z for z in -s.e[::-1] if -1<z<a-1e-15]+[]; cuts=sorted(cuts,reverse=True)+[-1.]
    for z in cuts:
        q=solve_ivp(g,(x,z),[y],method='DOP853',rtol=rtol,atol=1e-14); y=q.y[0,-1]; x=z
    return time_at_front(tf,s.ch,y)

def jump_from_Rp(dRp):
    """v (speed of the fluid ahead in the frame of the shock) from R_+(behind)-R_+(ahead)"""
    v=np.minimum(c+.25*dRp,.9)
    z=np.arctanh(v)
    for it in range(80):
        v=np.tanh(z); vb=1/(3*v)
        f=np.arctanh(v)-np.arctanh(vb)+(np.sqrt(3)/4)*np.log((9*v*v-1)/(3*(1-v*v)))-dRp
        dv=1-v*v
        fp=1+dv/(3*v*v)/(1-vb*vb)+(np.sqrt(3)/4)*dv*(18*v/(9*v*v-1)+2*v/(1-v*v))
        dz=f/fp; z=z-np.clip(dz,-.3,.3)
        if np.max(abs(dz))<1e-15: break
    return np.tanh(z)

def shock_side(Va,Wa,Rpb):
    """ahead state arrays Va(5,..),Wa(3,..), R_+ behind -> dict"""
    Aa,Rpa=Va[0],Va[1]; Ba,Rma=Wa[0],Wa[1]
    v=jump_from_Rp(Rpb-Rpa); vb=1/(3*v)
    dpsi=np.arctanh(v)-np.arctanh(vb); dl=(np.sqrt(3)/4)*np.log((9*v*v-1)/(3*(1-v*v)))
    Rmb=Rma+dpsi-dl
    qa=.5*(1+v/c); pa=.5*(1-v/c); qb=.5*(1+vb/c); pb=.5*(1-vb/c)
    taud=Ba/qa*np.sqrt(1-v*v)            # d(proper time)/db along the shock
    Bb=qb*taud/np.sqrt(1-vb*vb)
    return dict(v=v,vb=vb,Rmb=Rmb,Bb=Bb,apA=pa/qa*Ba,amA=pb/qb*Bb,taud=taud,sig=.5*(Rpa+Rma)+np.arctanh(v))
# apA: A_+ dalpha_+/db,  amA: A_- dalpha_-/db

class Shock:
    def __init__(s,sm,ac,bc,amax,n=20,ns=14):
        s.sm=sm; s.ac=ac; s.bc=bc; s.amax=amax; s.n=n; s.ns=ns; s.ch=Cheb(n)
        x,w=np.polynomial.legendre.leggauss(ns); s.gx=x; s.gw=w
        # Gauss nodes on [-1,1]: integration matrix from -1, evaluation/differentiation matrices
        P=np.polynomial.legendre.legvander(x,ns-1); Pi=np.linalg.inv(P); s.Pi=Pi
        I=np.zeros((ns,ns)); D=np.zeros((ns,ns))
        for k in range(ns):
            e=np.zeros(ns); e[k]=1
            I[:,k]=np.polynomial.legendre.legval(x,np.polynomial.legendre.legint(e,lbnd=-1))
            D[:,k]=np.polynomial.legendre.legval(x,np.polynomial.legendre.legder(e)) if k else 0
        s.QG=I@Pi; s.DG=D@Pi
        s.slabs=[]
    def gint(s,x): return np.polynomial.legendre.legvander(np.atleast_1d(x),s.ns-1)@s.Pi
    def ahead(s,al,b):
        Va=np.zeros((5,len(b)));Wa=np.zeros((3,len(b)))
        for q in range(len(b)): Va[:,q],Wa[:,q]=s.sm.ev(al[q],b[q])
        return Va,Wa
    def V_at_start(s,a):
        """V at the start of the current slab, points a (array)"""
        if not s.slabs:
            return np.stack([s.sm.ev(x,s.bc)[0] for x in a],1)
        L=s.slabs[-1]; out=np.zeros((5,len(a)))
        for q,x in enumerate(a):
            k=min(np.searchsorted(L['ae'],x,side='right')-1,len(L['ae'])-2); k=max(k,0)
            xi=2*(x-L['ae'][k])/(L['ae'][k+1]-L['ae'][k])-1
            out[:,q]=L['Vend'][k]@s.ch.interp(xi)[0]
        return out
    def slab(s,s0,s1,ae,tol=1e-12,guess=None):
        """one slab s in [s0,s1]; ae: a-edges, ae[0]=alpha_-(s0)"""
        ch=s.ch;n=s.n;ns=s.ns; hs=.5*(s1-s0); S=s0+hs*(s.gx+1); b=s.bc+S*S
        nodes=[ae[k]+.5*(ae[k+1]-ae[k])*(ch.x+1) for k in range(len(ae)-1)]
        V0=[s.V_at_start(np.clip(x,ae[0],ae[-1])) for x in nodes]
        if s.slabs: am0,ap0=s.slabs[-1]['am_end'],s.slabs[-1]['ap_end']
        else: am0=ap0=s.ac
        cache={}
        W1=[None]*len(V0); VV=[np.repeat(v[:,:,None],ns,2) for v in V0]
        ha=.5*(ae[1]-ae[0])
        def interior(am,Wsh,sweeps=60,first_only=True):
            """Picard on the first element, W prescribed on a=am(s)"""
            V=VV[0]; W=W1[0]
            if W is None: W=np.repeat(Wsh[:,None,:],n,1)
            pm=ch.interp(2*(am-ae[0])/(ae[1]-ae[0])-1)   # (ns,n)
            for it in range(sweeps):
                Ph,Ps=PhiPsi(V,W)
                Vn=V0[0][:,:,None]+hs*np.einsum('kpj,qj->kpq',Ph*(2*S)[None,None,:],s.QG)
                IW=ha*np.einsum('kjq,pj->kpq',Ps,ch.Q); sub=np.einsum('kpq,qp->kq',IW,pm)
                Wn=Wsh[:,None,:]+IW-sub[:,None,:]
                err=max(abs(Vn-V).max(),abs(Wn-W).max()); V,W=Vn,Wn
                if err<1e-14 or not np.isfinite(err): break
            VV[0]=V;W1[0]=W
            return V,W,pm,err
        def G(Z):
            """fixed point map for the shock unknowns; Z=(am,ap,B,Rm,Y) at the Gauss nodes"""
            am,ap,Wsh=Z[:ns],Z[ns:2*ns],Z[2*ns:].reshape(3,ns)
            V,W,pm,err=interior(am,Wsh)
            Vb=np.einsum('kpq,qp->kq',V,pm)
            Va,Wa=s.ahead(ap,b); J=shock_side(Va,Wa,Vb[1])
            amn=am0+hs*s.QG@(2*S*J['amA']/Vb[0]); apn=ap0+hs*s.QG@(2*S*J['apA']/Va[0])
            Fq=rhs_F(Vb[1],J['Rmb'],Vb[3],Vb[4])[1][0]
            Y=(s.DG@J['Rmb'])/hs/(2*S)-J['amA']*Fq
            return np.concatenate([amn,apn,J['Bb'],J['Rmb'],Y]),Va,Wa,Vb,J
        # start values
        if guess is None:
            A,Aa,Ab,Aaa,_,_,_=s.sm.Aders(s.ac,s.bc); xi=np.sqrt(-6*Ab/Aaa)
            W0=s.sm.ev(s.ac,s.bc)[1]; Z=np.concatenate([s.ac+xi*S,s.ac-xi*S,np.repeat(W0[:,None],ns,1).ravel()])
        else: Z=guess(S)
        # Newton on (am,ap) with W slaved by inner fixed point; FD Jacobian of full map
        def red(z,W):
            W=W.copy()
            for it in range(40):
                g=G(np.concatenate([z,W]))[0]; e=abs(g[2*ns:]-W).max(); W=g[2*ns:]
                if e<1e-13: break
            return g[:2*ns]-z,W,e
        z=Z[:2*ns];W=Z[2*ns:]
        nrm=[]
        for it in range(12):
            r,W,e=red(z,W); nrm.append(abs(r).max())
            if nrm[-1]<tol or (it>3 and nrm[-1]>.3*nrm[-2] and nrm[-1]<1e-10): break
            if it==0 or it%2==0:
                J_=np.zeros((2*ns,2*ns))
                for k in range(2*ns):
                    dz=np.zeros(2*ns); dz[k]=1e-6*max(S[k%ns],1e-2); g=G(np.concatenate([z+dz,W]))[0]
                    J_[:,k]=(g[:2*ns]-(z+dz)-r)/dz[k]
            z=z-np.linalg.solve(J_,r)
        g,Va,Wa,Vb,J=G(np.concatenate([z,W]))
        Wsh=g[2*ns:].reshape(3,ns); am,ap=z[:ns],z[ns:]
        V,W_,pm,err=interior(am,Wsh)
        # other elements
        Wl=[W_];
        for k in range(1,len(V0)):
            h=.5*(ae[k+1]-ae[k]); Win=Wl[-1][:,-1,:]; V=VV[k]; W2=np.repeat(Win[:,None,:],n,1)
            for it2 in range(100):
                Ph,Ps=PhiPsi(V,W2)
                Vn=V0[k][:,:,None]+hs*np.einsum('kpj,qj->kpq',Ph*(2*S)[None,None,:],s.QG)
                Wn=Win[:,None,:]+h*np.einsum('kjq,pj->kpq',Ps,ch.Q)
                err=max(abs(Vn-V).max(),abs(Wn-W2).max()); V,W2=Vn,Wn
                if err<1e-14: break
            VV[k]=V;Wl.append(W2)
        Vend=[]
        for k in range(len(V0)):
            Ph,Ps=PhiPsi(VV[k],Wl[k]); Vend.append(V0[k]+hs*np.einsum('kpj,j->kp',Ph*(2*S)[None,None,:],s.gw))
        am_end=am0+hs*s.gw@(2*S*J['amA']/Vb[0]); ap_end=ap0+hs*s.gw@(2*S*J['apA']/Va[0])
        L=dict(s0=s0,s1=s1,S=S,b=b,ae=np.array(ae),V=[v.copy() for v in VV],W=Wl,Vend=Vend,am=am,ap=ap,am_end=am_end,ap_end=ap_end,
               Va=Va,Wa=Wa,Vb=Vb,Wb=Wsh,J=J,newton=nrm,rjump=Vb[3]-Va[3],mjump=Vb[4]-Va[4])
        s.slabs.append(L)
        return L

def march(Sh,s_edges,base,margin=1.6):
    """successive slabs; base: fixed a-edges behind the shock"""
    base=np.array(base)
    for k in range(len(s_edges)-1):
        s0,s1=s_edges[k],s_edges[k+1]
        if not Sh.slabs:
            A,Aa,Ab,Aaa,_,_,_=Sh.sm.Aders(Sh.ac,Sh.bc); al=Sh.ac; reach=np.sqrt(-6*Ab/Aaa)*s1; guess=None
        else:
            L=Sh.slabs[-1]; al=L['am_end']; h=.5*(L['s1']-L['s0'])
            ext=lambda y,S: y@(Sh.gint((S-L['s0'])/h-1)).T
            def guess(S,L=L,h=h,al=al):
                # quadratic extrapolation from the last three nodes
                X=L['S'][-3:]; q=np.array([[np.prod([(x-X[m])/(X[l]-X[m]) for m in range(3) if m!=l]) for x in S] for l in range(3)])
                f=lambda y: y[...,-3:]@q
                return np.concatenate([f(L['am']),f(L['ap']),f(L['Wb']).ravel()])
            reach=guess(np.array([s1]))[0]-al
        rest=base[base>al+margin*reach+.003]
        ae=np.concatenate([[al],rest])
        Sh.slab(s0,s1,ae,guess=guess)
    return Sh

def ev_behind(Sh,a,sv):
    """(V,W) behind the shock at label a and s=sqrt(b-b_*)"""
    for L in Sh.slabs:
        if sv<=L['s1']+1e-13: break
    k=int(np.clip(np.searchsorted(L['ae'],a,side='right')-1,0,len(L['ae'])-2)); x=2*(a-L['ae'][k])/(L['ae'][k+1]-L['ae'][k])-1
    pa=Sh.ch.interp(x)[0]; ps=Sh.gint((sv-L['s0'])/(.5*(L['s1']-L['s0']))-1)[0]
    return np.einsum('kpq,p,q->k',L['V'][k],pa,ps),np.einsum('kpq,p,q->k',L['W'][k],pa,ps)

def shock_at(Sh,sv):
    """interpolated shock unknowns and states at s=sv: am,ap,Va,Wa,Vb,Wb"""
    for L in Sh.slabs:
        if sv<=L['s1']+1e-13: break
    ps=Sh.gint((sv-L['s0'])/(.5*(L['s1']-L['s0']))-1)[0]; am=L['am']@ps; ap=L['ap']@ps; b=Sh.bc+sv*sv
    Va,Wa=Sh.sm.ev(ap,b); Vb,Wb=ev_behind(Sh,am,sv); return dict(am=am,ap=ap,b=b,Va=Va,Wa=Wa,Vb=Vb,Wb=Wb)

def static_frame(V,W):
    r,m=V[3],V[4]; f=1-2*m/r; sf=np.sqrt(f); psi=.5*(V[1]+W[1]); return r,m,f,sf*np.sinh(psi),sf*np.cosh(psi),psi,np.exp(2*c*(V[1]-W[1]))

def slice_inward(Sh,sv,amax,num=400):
    """points of the slice t=const from the shock inwards: arrays r,eps,psi,m (behind the shock, then in the smooth part b<b_*)"""
    P=shock_at(Sh,sv); out=[]
    def g(l,y,smooth):
        a,z=y
        V,W=Sh.sm.ev(a,Sh.bc+z) if smooth else ev_behind(Sh,a,np.sqrt(max(z,0)))
        r,m,f,U,G,psi,E=static_frame(V,W); return [W[0]*(G/c+U),-V[0]*(G/c-U)]
    ev1=lambda l,y,q: y[1]; ev1.terminal=True; ev1.direction=-1
    ev2=lambda l,y,q: amax-1e-6-y[0]; ev2.terminal=True
    y=[P['am'],sv*sv]
    for smooth in (False,True):
        q=solve_ivp(g,(0,3),y,args=(smooth,),events=[ev1,ev2],rtol=1e-9,atol=1e-11,max_step=.001,dense_output=False)
        for a,z in q.y.T:
            V,W=Sh.sm.ev(a,Sh.bc+z) if smooth else ev_behind(Sh,a,np.sqrt(max(z,0)))
            r,m,f,U,G,psi,E=static_frame(V,W); out.append([r,E,psi,m])
        y=q.y[:,-1]
        if y[0]>=amax-2e-6: break
        y=[y[0],min(y[1],-1e-12)]
    return np.array(out)
