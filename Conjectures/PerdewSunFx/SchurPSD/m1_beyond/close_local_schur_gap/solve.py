"""Continuous log-label hats and log-annular Galerkin cutting planes.

A ray is stored as (contact, L2(dx)-normalized annular coefficients).
The quadratures integrate continuous hats, and split at every shift/bin crossing.
"""
import argparse, json, warnings
import numpy as np
from scipy import linalg
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import csr_matrix
from profiles import dictionaries, PI

warnings.filterwarnings("ignore",message="Unrecognized options detected",category=OptimizeWarning)
TARGET=1.09243721447384
NORM=np.sqrt(2)*PI

def quad(a,b,n):
    x,w=np.polynomial.legendre.leggauss(n)
    return a[...,None]+(b-a)[...,None]*(1+x)/2, (b-a)[...,None]*w/2

def vals(laws,op,x):
    return np.stack([getattr(law,op)(x) for law in laws],axis=-1)

class Model:
    def __init__(self,h=.125,ds=.25,rich=0,order=5,rn=201,lo=.001,hi=30000.,analytic=False):
        self.h=h
        self.analytic=analytic
        self.di,self.off=dictionaries(rich)
        self.d=len(self.di)
        self.j=len(self.off)
        self.labels=np.linspace(0,5,round(5/ds)+1)
        self.ns=self.labels.size
        self.edges=np.log(lo)+np.arange(1+int(np.ceil(np.log(hi/lo)/h)))*h
        self.n=len(self.edges)-1
        self.rr=np.unique(np.r_[0.,np.geomspace(.0005,.12,rn//4),np.linspace(.12,2.3,rn),np.linspace(2.3,4,rn//8)])
        # Label quadrature integrates hat times e^(-p*s) and radial factors.
        edges=np.unique(np.round(np.r_[self.labels,np.arange(0,5,h),5.],13))
        s,sw=quad(edges[:-1],edges[1:],3 if rich else 2)
        s=s.ravel()
        self.theta=np.exp(-s)
        hat=np.maximum(0.,1-np.abs(s[:,None]-self.labels)/ds)
        self.w=sw.ravel()[:,None]*hat
        self.ws=csr_matrix(self.w)
        self.rays=[]
        self.omegas=[]
        self.cutrows=[]
        self.row_types=[]
        self.rhs=[]
        self.base=self.marginals()
        self.e=self.join([a.energy() for a in self.di],self.moment(3)[:,None]*np.array([a.energy() for a in self.off]))
        self.scale=np.maximum.reduce([self.e,self.base.max(axis=0),np.ones_like(self.e)*.0001])
        self.make_spectrum(s,order)

    def join(self,a,b):
        return np.r_[a,np.ravel(b)]

    def moment(self,p):
        if not self.analytic: return self.theta**p@self.w
        a=-float(p)
        h=self.labels[1]
        z=a*h
        left=(np.expm1(z)-z)/(h*a*a)
        right=(np.exp(z)*z-np.expm1(z))/(h*a*a)
        fac=np.exp(a*self.labels[:-1])
        return np.r_[left*fac,0.]+np.r_[0.,right*fac]

    def marginals(self):
        rr=self.rr
        t=self.theta
        off1=vals(self.off,"density",rr)
        off2=vals(self.off,"density",rr[:,None]/t)
        mass=self.moment(3)+self.moment(4)
        tensor=off1[:,None,:]*self.w.sum(axis=0)[None,:,None]+np.einsum('rqj,ql,q->rlj',off2,self.w,t**4,optimize=True)
        return np.vstack((self.join(2*np.ones(self.d),mass[:,None]*np.ones(self.j)),np.c_[2*vals(self.di,"density",rr),tensor.reshape(len(rr),-1)]))

    def make_spectrum(self,s,order):
        h,n,t=self.h,self.n,self.theta
        e=self.edges[:-1]
        xx,ww=quad(e,e+h,order)
        k=np.exp(xx)
        dft=vals(self.di,"ft",k)
        self.diag=2*np.einsum('nmj,nm->nj',dft,ww)/h
        self.bd=2*np.einsum('nmj,nm->nj',dft,ww*k**1.5)/(NORM*np.sqrt(h))
        forward=vals(self.off,"ft",k)
        def contact(ft):
            return np.einsum('nmj,nm->nj',ft,ww*k**1.5)/(NORM*np.sqrt(h))
        b1=contact(forward)
        self.bc=np.empty((len(s),n,self.j))
        self.fb=np.zeros((2,len(s),n,self.j))
        self.jump=np.floor(s/h+1e-12).astype(int)
        for q,shift in enumerate(s):
            theta=t[q]
            self.bc[q]=theta**2*b1+theta**5*contact(vals(self.off,"ft",theta*k))
            frac=shift-h*self.jump[q]
            for branch,(a,b) in enumerate(((e,e+h-frac),(e+h-frac,e+h))):
                xi,wi=quad(a,b,order)
                self.fb[branch,q]=theta**3.5*np.einsum('nmj,nm->nj',vals(self.off,"ft",np.exp(xi)),wi)/h
        self.groups=[(b,d,np.where(self.jump+b==d)[0]) for b in range(2) for d in np.unique(self.jump+b)]
        # Collapse label quadrature once. Rows correspond to upper diagonals,
        # including the constant contact coordinate; x shifts are continuous.
        self.contact=np.asarray(self.ws.T@self.bc.reshape(len(s),-1)).reshape(self.ns,n,self.j).transpose(1,0,2).copy()
        self.bands={}
        for b,d,qs in self.groups:
            length=n-d
            if length<=0: continue
            term=self.w[qs].T@self.fb[b,qs,:length].reshape(len(qs),-1)
            if d not in self.bands: self.bands[d]=0.
            self.bands[d]+=term.reshape(self.ns,length,self.j).transpose(1,0,2)
        # Store only nonzero label blocks in each shift.
        for d,arr in list(self.bands.items()):
            ix=np.flatnonzero(np.any(arr!=0,axis=(0,2)))
            self.bands[d]=(ix,np.ascontiguousarray(arr[:,ix,:]))
        del self.fb,self.bc

    def form(self,weights):
        wd=weights[:self.d]
        wo=weights[self.d:].reshape(self.ns,self.j)
        n=self.n
        mat=np.zeros((n+1,n+1))
        mat[0,0]=1.
        mat[0,1:]=mat[1:,0]=self.bd@wd+self.contact.reshape(n,-1)@wo.ravel()
        mat[1:,1:].flat[::n+1]=self.diag@wd
        for d,(ix,arr) in self.bands.items():
            a=arr.reshape(n-d,-1)@wo[ix].ravel()
            i=np.arange(1,n+1-d)
            mat[i,i+d]+=a
            mat[i+d,i]+=a
        return mat

    def ray(self,v):
        z=v[1:]
        co=np.einsum('n,nlj->lj',2*v[0]*z,self.contact)
        for d,(ix,arr) in self.bands.items():
            co[ix]+=np.einsum('n,nlj->lj',2*z[:self.n-d]*z[d:],arr)
        return self.join((z*z)@self.diag+(2*v[0]*z)@self.bd,co)

    def symbol(self,om):
        # Exact integral of the linear interpolant times exp((-7/2+i*w)s).
        a=-3.5+1j*np.atleast_1d(om)
        s=self.labels
        h=s[1]
        z=a*h
        lower=(np.expm1(z)-z)/(h*a*a)
        upper=(np.exp(z)*z-np.expm1(z))/(h*a*a)
        phase=np.exp(a[:,None]*s[:-1])
        coeff=np.zeros((len(a),len(s)),dtype=complex)
        coeff[:,:-1]+=phase*lower[:,None]
        coeff[:,1:]+=phase*upper[:,None]
        return 2*coeff.real

    def add_symbol(self,om):
        self.cutrows.append(-self.join(2*np.ones(self.d),self.symbol(om).T*np.ones(self.j)))
        self.rhs.append(0.)
        self.omegas.append(float(om))
        self.row_types.append(-len(self.omegas))

    def add_ray(self,v):
        self.cutrows.append(-self.ray(v))
        self.rhs.append(v[0]**2)
        self.rays.append(v.copy())
        self.row_types.append(len(self.rays))

    def lp(self):
        rows=np.vstack((self.base,self.cutrows)) if self.cutrows else self.base
        rhs=np.r_[np.ones(len(self.base)),self.rhs]
        arr=rows/self.scale
        # Positive rescalings retain prices in the original normalization.
        scales=np.maximum(np.max(np.abs(arr),axis=1),1e-9)
        aa=arr/scales[:,None]
        ob=self.e/self.scale
        wide=len(ob)>3000
        ix=getattr(self,"active_columns",np.arange(len(ob))%13==0) if wide else np.ones(len(ob),dtype=bool)
        ix[:self.d]=True
        while True:
            sol=linprog(-ob[ix],A_ub=aa[:,ix],b_ub=rhs/scales,bounds=(0,None),method="highs",options={"threads":1,"dual_feasibility_tolerance":1e-8,"primal_feasibility_tolerance":1e-8})
            if not sol.success: raise RuntimeError(sol.message)
            y=-sol.ineqlin.marginals/scales
            deficit=ob-arr.T@y
            add=np.flatnonzero((deficit>1.2e-8)&~ix)
            if not len(add): break
            ix[add[np.argsort(deficit[add])[-180:]]]=True
        w=np.zeros_like(ob)
        w[ix]=sol.x/self.scale[ix]
        self.active_columns=(w>0)|(np.arange(len(ob))%21==0)
        return w,y,float(rhs@y),float(np.min((rows.T@y-self.e)/self.scale))

def modes(mat,model):
    # Both the full bordered matrix and its localized principal compressions.
    n=model.n
    out=[]
    for contact,idx in [(True,np.arange(n)),(False,np.arange(n))]+[(False,np.flatnonzero((model.edges[:-1]>=np.log(a)-model.h)&(model.edges[:-1]<np.log(b)))) for a,b in ((.001,1),(1,10),(8,40),(30,150),(120,1000),(800,30000))]:
        ii=np.r_[0,idx+1] if contact else idx+1
        if len(ii)<2: continue
        e,v=linalg.eigh(mat[np.ix_(ii,ii)],subset_by_index=[0,min(3,len(ii)-1)])
        for score,vec in zip(e,v.T):
            if score>=-2e-10: continue
            full=np.zeros(n+1); full[ii]=vec
            out.append((score,full))
    return sorted(out,key=lambda z:z[0])

def run(args):
    kw=dict(h=args.h,ds=args.ds,rich=args.rich,order=args.order,rn=args.rn,lo=args.lo,hi=args.hi,analytic=args.analytic)
    model=Model(**kw)
    om=np.linspace(0,80,1601)
    symbol=model.symbol(om)
    trace=[]
    print("dimensions",len(model.e),model.n,len(model.rr),flush=True)
    for freq in np.arange(0.5,80.1,1.):
        model.add_symbol(freq)
    if args.seed:
        seed=np.load(args.seed)
        old=seed['edges']
        for freq in seed['omegas']:
            if all(abs(freq-f)>1e-8 for f in model.omegas):
                model.add_symbol(freq)
        # Orthogonal projection of the old annular indicator into the new bins.
        overlap=np.maximum(0,np.minimum(model.edges[1:,None],old[None,1:])-np.maximum(model.edges[:-1,None],old[None,:-1]))
        lift=overlap/np.sqrt(model.h*(old[1]-old[0]))
        for v in seed['rays']:
            model.add_ray(np.r_[v[0],lift@v[1:]])
    def save(filename):
        np.savez_compressed(filename,w=w,y=y,rays=np.array(model.rays).reshape(-1,model.n+1),omegas=model.omegas,kw=json.dumps(kw),edges=model.edges,trace=json.dumps(trace),row_types=model.row_types)
    for step in range(args.rounds+1):
        w,y,dual,rc=model.lp()
        mat=model.form(w)
        eig=float(linalg.eigvalsh(mat,subset_by_index=[0,0])[0])
        wl=w[model.d:].reshape(model.ns,model.j)
        sym=2*w[:model.d].sum()+symbol@wl.sum(axis=1)
        ev=float(model.e@w)
        row=dict(step=step,energy=ev,dual=dual,scaled_rc_min=rc,eigenvalue=eig,symbol_min=float(sym.min()),omega=float(om[sym.argmin()]),nray=len(model.rays))
        trace.append(row)
        print(json.dumps(row),flush=True)
        if step==0 or step==args.rounds or (step%5==0) or (len(trace)>1 and ev<=TARGET<trace[-2]['energy']):
            save(args.tag+'.npz')
        if len(trace)>1 and ev<=TARGET<trace[-2]['energy']:
            save(args.tag+'_crossing.npz')
        if step==args.rounds: break
        if sym.min() < -1e-9:
            for i in np.argsort(sym):
                if all(abs(om[i]-a)>.024 for a in model.omegas):
                    model.add_symbol(om[i])
                    break
        trials=modes(mat,model)
        fresh=[]
        for score,v in trials:
            if not any(abs(v@z)>.998 for z in fresh):
                fresh.append(v)
                model.add_ray(v)
        if not fresh and sym.min()>=-1e-9:
            save(args.tag+'.npz')
            break

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--h',type=float,default=.125)
    p.add_argument('--ds',type=float,default=.25)
    p.add_argument('--rich',type=int,default=0)
    p.add_argument('--order',type=int,default=6)
    p.add_argument('--rn',type=int,default=180)
    p.add_argument('--rounds',type=int,default=20)
    p.add_argument('--lo',type=float,default=.001)
    p.add_argument('--hi',type=float,default=30000)
    p.add_argument('--tag',default='coarse')
    p.add_argument('--seed')
    p.add_argument('--analytic',action='store_true')
    run(p.parse_args())
