"""Complex Mellin directions with mixed Gaussian/Yukawa profiles in a whitened L2 basis."""
import argparse
import numpy as np
from scipy.special import erfc,erfcx
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from dual_from_cuts import HERE,setup
from refit import hermite_kernel_elem


class Hybrid:
    def __init__(self):
        self.p=np.geomspace(.04,3300,25)
        self.a=np.geomspace(.24,185,19)
        self.t=1/(4*self.p)
        self.norm=np.r_[(8*np.pi*self.t)**(-.75),np.sqrt(self.a**3/(8*np.pi))]
        T=self.raw(1.,np.array([1e-7]))[0,1:,1:]/2e-7
        val,U=np.linalg.eigh((T+T.T)/2)
        keep=val>val[-1]*3e-7
        self.W=np.zeros((len(val)+1,1+sum(keep)))
        self.W[0,0]=1
        self.W[1:,1:]=U[:,keep]/np.sqrt(val[keep])
        self.omega=np.array([0.,.6,1.25,2.2,3.5,5.4,8.,13.,22.])
        print('hybrid radial directions',sum(keep),flush=True)

    def raw(self,th,us):
        u=us[:,None,None]
        t=self.t; a=self.a
        sd=t[None,:]/th**2
        t0=t[:,None]; a0=a[:,None]
        b=a[None,:]*th
        def gauss(t):
            return u*(4*np.pi*t)**(-1.5)*np.exp(-u*u/(4*t))
        def yuk(a):
            return a*a/(4*np.pi)*np.exp(-a*u)
        def gy(t,a):
            v=a*np.sqrt(t);z=u/(2*np.sqrt(t));X=v-z
            fac=np.exp(-z*z)
            first=np.where(X<0,np.exp(np.minimum(v*v-a*u,0))*erfc(X),
                           fac*erfcx(np.maximum(X,0)))
            return a*a/(8*np.pi)*(first-fac*erfcx(v+z))
        def yy(a,b):
            hi=np.maximum(a,b);lo=np.minimum(a,b);gap=hi-lo
            f=np.divide(-np.expm1(-gap*u),gap,out=np.broadcast_to(u,(len(us),len(self.a),len(self.a))).copy(),
                        where=gap>0)
            return a*a*b*b/(4*np.pi)*np.exp(-lo*u)*f/(hi+lo)
        ng=len(t);n=1+len(self.norm); out=np.zeros((len(us),n,n))
        gl=slice(1,1+ng);yl=slice(1+ng,n)
        out[:,0,gl]=gauss(sd)[:,0,:];out[:,gl,0]=gauss(t0)[:,:,0]
        out[:,0,yl]=yuk(b)[:,0,:];out[:,yl,0]=yuk(a0)[:,:,0]
        out[:,gl,gl]=gauss(t0+sd);out[:,gl,yl]=gy(t0,b)
        out[:,yl,gl]=gy(sd,a0);out[:,yl,yl]=yy(a0,b)
        norms=np.r_[1,self.norm]
        return (2*th**2)*out/norms[None,:]/norms[None,:,None]

    def features(self,th,uu):
        return (self.W.T @ self.raw(th,uu) @ self.W).reshape(len(uu),-1)

    def warm(self):
        ar=np.load(HERE.parent/'mellin_mod_converged.npz')
        k=np.geomspace(.00001,2e5,1001)
        fac=k[:,None]**1.5
        raw=np.column_stack([np.exp(-k[:,None]**2*self.t),
                             self.a**2/(k[:,None]**2+self.a**2)])/self.norm
        P=np.linalg.pinv(fac*(raw@self.W[1:,1:]),rcond=1e-8)
        p=ar['p_even'];a=ar['a_yuk']
        en=np.array([hermite_kernel_elem(v,j,v,j,1.,np.array(0.))**.5 for v in p for j in range(3)])
        z=k[:,None,None]**2/(4*p[None,:,None])
        G=(np.exp(-z)*z**np.arange(3)).reshape(len(k),-1)/en
        Y=a**2/(k[:,None]**2+a**2)/np.sqrt(a**3/(8*np.pi))
        proj=[P@(fac*G),P@(fac*Y)]
        out=[]
        for name,me,my in zip(ar['mod_names'],ar['ME_by_m'],ar['MY_by_m']):
            omega=float(name[3:]) if name.startswith('cos') else 0.
            for Q,pm in zip([me,my],proj):
                val,V=np.linalg.eigh(Q)
                for v in V[:,val>1e-8].T:
                    w=np.r_[v[0],pm@v[1:]].astype(complex)
                    out.append((omega,w/np.linalg.norm(w)))
        return out


def fit(args):
    d=Hybrid();z,base,basecost=setup()
    ar=np.load(HERE.parent/'mellin_mod_converged.npz')
    tt=np.unique(np.r_[ar['theta_grid'],np.geomspace(.0007,.12,7),np.linspace(.15,1,25)])
    uu=np.unique(np.r_[ar['u_grid'],np.geomspace(2.83,28,19),np.linspace(.045,1.4,41)])
    rows=np.vstack([base(th,uu) for th in tt])
    T=np.vstack([d.features(th,uu) for th in tt])
    t=np.repeat(tt,len(uu));scale=1/np.maximum(t*t,.0005)
    m=int(np.sqrt(T.shape[1]))
    def vector(v):return np.outer(np.conj(v),v).ravel()
    def columns(tags):
        if not tags:return []
        V=np.array([vector(v) for om,v in tags])
        phases=np.outer(np.log(t),[om for om,v in tags])
        # Re[e^(i omega log theta) * conj(z_i) z_j].
        return list(((T@V.real.T)*np.cos(phases)-(T@V.imag.T)*np.sin(phases)).T.copy())
    tags=d.warm()
    cols=columns(tags)
    active=np.arange(0,len(t),4)
    omega=d.omega;cos=np.cos(np.outer(np.log(t),omega));sin=np.sin(np.outer(np.log(t),omega))
    for it in range(args.rounds):
        mat=np.column_stack([rows,*cols]);cost=np.r_[basecost,[abs(v[0])**2 for _,v in tags]]
        for _ in range(65):
            res=linprog(cost,A_ub=csr_matrix(mat[active]*scale[active,None]),b_ub=-t[active]**3*scale[active],
                    bounds=(0,None),options={'threads':1,'primal_feasibility_tolerance':3e-9,
                    'dual_feasibility_tolerance':3e-9})
            if not res.success:raise ValueError(res.message)
            residual=(mat@res.x+t**3)*scale
            bad=np.flatnonzero(residual>1e-7)
            if not len(bad):break
            active=np.unique(np.r_[active[res.ineqlin.residual<2e-5],bad[np.argsort(residual[bad])[-180:]]])
        w=np.zeros(len(t));w[active]=-res.ineqlin.marginals*scale[active]
        summaries=(T.T@(w[:,None]*np.column_stack([cos,sin]))).T.reshape(-1,m,m)
        new=[]
        for j,om in enumerate(omega):
            D=summaries[j]+1j*summaries[len(omega)+j]
            H=(D+D.conj().T)/2;H[0,0]+=1
            val,V=np.linalg.eigh(H)
            new.extend((val[k],om,V[:,k]) for k in range(2) if val[k]<-1e-8)
        new.sort(key=lambda x:x[0])
        if it%10==0 or it==args.rounds-1:
            print(it,'mesh_E',res.fun,'rc',new[0][0] if new else 0,'residual',residual.max(),'cols',len(cols),flush=True)
            alloms=list(sorted(set(x[0] for x in tags)))
            Q=np.zeros((len(alloms),m,m),complex)
            for weight,(om,v) in zip(res.x[len(basecost):],tags):Q[alloms.index(om)]+=weight*np.outer(v.conj(),v)
            np.savez_compressed(HERE/(args.tag+'.npz'),C=res.fun,base=res.x[:len(basecost)],W=d.W,Q=Q,
                    omega=alloms,tt=tt,uu=uu,iteration=it,price=w,knots=z['knots'])
        if not new or it==args.rounds-1:break
        if len(cols)>190 and it%5==4:
            nz=np.flatnonzero(res.x[len(basecost):]>2e-12)
            keep=np.unique(np.r_[nz,np.arange(max(0,len(tags)-45),len(tags))])
            tags=[tags[i] for i in keep]; cols=[cols[i] for i in keep]
        batch=[(om,v) for rc,om,v in new[:7]]
        tags.extend(batch);cols.extend(columns(batch))


def check(tag):
    d=Hybrid();z,base,_=setup();c=np.load(HERE/(tag+'.npz'))
    d.W=c['W'];q=c['Q'].reshape(len(c['Q']),-1)
    tt=np.unique(np.r_[.5*(c['tt'][1:]+c['tt'][:-1]),np.linspace(.11771,.99991,95)])
    uu=np.unique(np.r_[.5*(c['uu'][1:]+c['uu'][:-1]),np.geomspace(.000022,.09,91),np.linspace(.092,2.8,175),31.])
    worst=(-np.inf,0.,0.)
    for th in tt:
        row=np.exp(1j*c['omega']*np.log(th))@q
        e=th**3+base(th,uu)@c['base']+d.features(th,uu)@row.real
        i=e.argmax();worst=max(worst,(e[i],th,uu[i]))
    print('holdout',len(tt),len(uu),'max deficit',*worst,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--rounds',type=int,default=105)
    p.add_argument('--tag',default='hybrid');a=p.parse_args()
    fit(a);check(a.tag)
