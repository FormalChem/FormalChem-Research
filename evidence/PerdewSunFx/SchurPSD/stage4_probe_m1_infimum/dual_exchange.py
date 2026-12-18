"""Complex Fourier-Mellin column and constraint generation with true hat repairs.
The seven fixed warm columns are PSD factors from fine_12_13_trim, independently 
reweighted. The additional Hermitian blocks use directed (unsymmetrized) mixed
Gaussian and Yukawa products (including the distributional contact).
"""
from dual_nt import *
from fractions import Fraction as F
from build_cert_10938 import modulation,laguerre_half_fact
from scipy.special import erfcx,erfc
import warnings
warnings.filterwarnings('ignore',message='Unrecognized options.*')
def vals(a):return np.array([float(F(i)) for i in a])
class Archive:
    def __init__(self):
        z=json.load(open(here.parent/'stage3_track_b2_lean_cert/fine_12_13_trim.json'))
        self.p=vals(z['p']);self.y=vals(z['y']);self.a=[];self.cost=[]
        for b in z['blocks']:
            B=np.array([vals(row) for row in b['factors']])
            self.a.append((b['kind'],b['mod'],B.T@B))
            self.cost.append(B[:,0]@B[:,0])
    def block(self,t,us):
        u=us[:,None];p=self.p;v=p*t*t
        g=lambda p:np.exp(-u*u*p)*(p/np.pi)**1.5
        C=np.stack([g(p)*laguerre_half_fact(i,p*u*u)+g(v)*laguerre_half_fact(i,v*u*u) for i in range(3)],axis=-1)
        S=p[:,None]*v/(p[:,None]+v);z=u*u*S.ravel()
        pre=np.exp(-z)*(S.ravel()/np.pi)**1.5
        coeff=np.stack([m for k,f,m in self.a if k=='E'])
        rows=C.reshape(len(u),-1)@coeff[:,0,1:].T
        for n in range(5):
            cf=sum(coeff[:,i+1::3,n-i+1::3]*(S/p[:,None])**i*(S/v)**(n-i) for i in range(max(n-2,0),min(n,2)+1))
            rows+=(pre*laguerre_half_fact(n,z))@cf.reshape(len(cf),-1).T
        rows*=np.array([modulation(f,t) for k,f,m in self.a if k=='E'])
        y=self.y;A=y[:,None];B=y*t;m=self.a[-1][2]
        yy=(y*y*np.exp(-u*y)+B*B*np.exp(-u*B))@m[0,1:]
        a=np.minimum(A,B);gap=abs(A-B)
        D=np.divide(-np.expm1(-u*gap.ravel()),gap.ravel(),where=gap.ravel()>0,out=np.broadcast_to(u,(len(u),y.size**2)).copy())
        yy+=(D*np.exp(-u*a.ravel()))@(m[1:,1:]*A**2*B**2/(A+B)).ravel()
        return 2*t*t*np.column_stack([u*rows,yy/(4*np.pi)])
class Mellin(Hybrid):
    def __init__(self):
        self.p=np.geomspace(.045,6500.,26);self.a=np.array([.25,4.,32.,182.])
        self.t=1/(4*self.p)
        self.norm=np.r_[(8*np.pi*self.t)**(-.75),np.sqrt(self.a**3/(8*np.pi))]
        T=self.raw(1.,np.array([1.e-7]))[0,1:,1:]/2.e-7
        ev,V=np.linalg.eigh(sym(T))
        keep=ev>1.e-7*ev.max()
        self.W=np.zeros((len(ev)+1,1+sum(keep)))
        self.W[0,0]=1;self.W[1:,1:]=V[:,keep]/np.sqrt(ev[keep])
        self.omega=np.array([0.,.6,1.4,2.5,3.8,5.5,8.,12.,18.,27.,40.])
        self.d=self.W.shape[1]
def base_rows(t,u,k,ar):
    return np.column_stack([-t**3*(1+t)*u,-hats(u,k)[:,:-1]-t**6*hats(t*u,k)[:,:-1],ar.block(t,u)])
def meshes(l):
    k=np.unique(np.r_[0.,np.geomspace(.00008,.045,12*l),np.linspace(.045,.35,17*l+1),np.linspace(.35,1.5,32*l+1),np.geomspace(1.5,7.,8*l),12.,24.,48.,96.])
    t=np.unique(np.r_[np.geomspace(.00002,.18,19*l),np.linspace(.18,1,59*l+1),.994,.998])
    u=np.unique(np.r_[k,(k[:-1]+k[1:])*.5])
    return k,t,u
def fit(level,tag,rounds,seed=None):
    ar=Archive();mo=Mellin();om=mo.omega
    k,tt,uu=meshes(level);t=np.repeat(tt,len(uu));u=np.tile(uu,len(tt))
    scale=np.maximum(.0005,t*t)
    P=np.vstack([base_rows(a,uu,k,ar) for a in tt])/scale[:,None]
    T=np.vstack([mo.features(a,uu) for a in tt])/scale[:,None]
    b=-t**3/scale
    c0=np.r_[1.,hat_cost(k),ar.cost]
    ph=np.outer(np.log(t),om);co=np.cos(ph);si=np.sin(ph)
    tags=[];cols=[]
    def add(batch):
        if not batch:return
        Q=np.stack([np.outer(v.conj(),v).ravel() for j,v in batch])
        idx=[j for j,v in batch]
        C=(T@Q.real.T)*co[:,idx]-(T@Q.imag.T)*si[:,idx]
        tags.extend(batch);cols.extend(C.T.copy())
    if seed:
        d=np.load(seed+'.npz')
        add([(j,v) for j,v,w in zip(d['ids'],d['v'],d['w']) if w>1e-11])
    ids=np.unique(np.r_[np.arange(0,len(t),1+10*level**2),np.flatnonzero((t==1)|(u==0))])
    show('model',mo.d,om,'grid',len(tt),len(uu),len(k),P.shape,'seed',len(tags))
    for it in range(rounds+1):
        c=np.r_[c0,[abs(v[0])**2 for j,v in tags]]
        mat=np.column_stack([P,*cols])
        for a in range(60):
            sol=linprog(c,A_ub=csr_matrix(mat[ids]),b_ub=b[ids],bounds=(0,None),method='highs',options={'threads':1,'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
            if not sol.success:raise ArithmeticError(sol.message)
            r=mat@sol.x-b
            bad=np.flatnonzero(r>4e-8)
            if not len(bad):break
            keep=ids[sol.slack<2.e-5]
            wi=np.argmax(r.reshape(len(tt),-1),axis=0)*len(uu)+np.arange(len(uu))
            ids=np.unique(np.r_[keep,wi[r[wi]>4e-8],bad[np.argsort(r[bad])[-170:]]])
        else:raise ValueError('exchange')
        price=np.zeros(len(t));price[ids]=-sol.ineqlin.marginals
        sub=np.flatnonzero(price>0)
        D=(T[sub].T@(price[sub,None]*np.column_stack([co[sub],si[sub]]))).T.reshape(-1,mo.d,mo.d)
        new=[]
        for j,f in enumerate(om):
            M=D[j]+1j*D[len(om)+j];H=(M+M.conj().T)*.5;H[0,0]+=1.
            ev,V=np.linalg.eigh(H)
            new.extend((ev[i],j,V[:,i]) for i in range(2) if ev[i]<-1.e-8)
        new.sort(key=lambda z:z[0]);w=sol.x[len(c0):]
        if it%5==0 or it==rounds or not new:
            Q=np.zeros((len(om),mo.d,mo.d),complex)
            for q,(j,v) in zip(w,tags):Q[j]+=q*np.outer(v.conj(),v)
            show('round',it,'C',sol.fun,'eig',new[0][0] if new else 0.,'scaled_res',max(r),'cols',len(tags),'active',len(sub),'trace',np.trace(Q,axis1=1,axis2=2).real.sum())
            np.savez(tag+'.npz',k=k,tt=tt,uu=uu,objective=sol.fun,X=sol.x[:len(c0)],price=price/scale,ids=np.array([j for j,v in tags]),v=np.array([v for j,v in tags]),w=w,omega=om,Q=Q,W=mo.W,iteration=it,train_residual=np.max(r*scale),min_pricing_eig=new[0][0] if new else 0.)
        if not new or it==rounds:break
        if len(tags)>145:
            use=np.unique(np.r_[np.flatnonzero(w>1.e-11),np.arange(len(tags)-35,len(tags))])
            tags=[tags[i] for i in use];cols=[cols[i] for i in use]
        add([(j,v) for e,j,v in new[:8]])
        ids=ids[(sol.slack<2.e-6)|(price[ids]>0)]
    show('rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
if __name__=='__main__':fit(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),*sys.argv[4:])
