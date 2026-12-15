"""Column generation on independent radial Fourier annuli with an analytic interval kernel."""
import argparse
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.special import sici
from scipy.sparse import csr_matrix, vstack, hstack
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'beyond_local'))
from refit import exchange_block


def primitive(k,u):
    """Integral of sinc(qu) q^2 dq/(2 pi^2) on [0,k], including u=0."""
    z=k*u
    small=np.abs(z)<.045
    f=np.where(small,1/3-z*z/30+z**4/840-z**6/45360,
               (np.sin(z)-z*np.cos(z))/np.where(small,1,z**3))
    return k**3*f/(2*np.pi**2)


class Annuli:
    def __init__(self,edges,with_tail=True):
        self.edges=edges
        self.norm=np.sqrt(np.diff(edges**3)/(6*np.pi**2))
        self.with_tail=with_tail
        self.n=len(edges)+int(with_tail)
        self.tail_norm=1/(2*np.pi**2*edges[-1])**.5

    def design(self,t,u):
        # Upper triangular real quadratic coefficients. No interpolation in k or theta.
        lo=self.edges[:-1]; hi=self.edges[1:]; norm=self.norm
        pairs=[]; blocks=[]
        def inte(a,b): return primitive(b,u)-primitive(a,u)
        for i,(a,b) in enumerate(zip(lo,hi)):
            pairs.append(i+1)
            blocks.append((inte(a,b)+inte(a*t,b*t))/norm[i])
            js=np.nonzero((np.minimum(b,t*hi)>np.maximum(a,t*lo)))[0]
            for j in js:
                pairs.append((i+1)*self.n+j+1)
                blocks.append(inte(max(a,t*lo[j]), min(b,t*hi[j]))/(norm[i]*norm[j]))
        # Final basis function: k^-2 1_{k>T}, normalized in radial L2(dnu).
        # Multiplying by u before inversion gives a finite contact limit at u=0.
        cut=self.edges[-1]
        nt=self.tail_norm
        w=2*t**2
        def tail0(k): return (np.pi/2-sici(k*u)[0])/(2*np.pi**2)
        z=cut*u
        tail2=(np.sinc(z/np.pi)+np.cos(z)-z*(np.pi/2-sici(z)[0]))/(4*np.pi**2*cut)
        ids=[self.n-1,self.n*self.n-1]
        new=[w*(tail0(cut)+t*t*tail0(t*cut))/nt, w*u*t*t*tail2/(nt*nt)]
        for i,(a,b) in enumerate(zip(lo,hi)):
            a=max(a,t*cut)
            if a<b:
                ids.append((i+1)*self.n+self.n-1)
                new.append(w*t*t*(tail0(a)-tail0(b))/(norm[i]*nt))
        # The oriented product for i,j appears once, including i=j.
        data=np.array(blocks)*(2*t**2*u)[None,:]
        if self.with_tail:
            pairs+=ids
            data=np.vstack([data,new])
        data=data.T.copy()
        return csr_matrix((data.ravel(),np.tile(pairs,len(u)),np.arange(len(u)+1)*len(pairs)),
                          shape=(len(u),self.n**2))


def hats(u,knots):
    i=np.clip(np.searchsorted(knots,u,side='right')-1,0,len(knots)-2)
    a=(u-knots[i])/(knots[i+1]-knots[i])
    m=np.zeros((len(u),len(knots)))
    good=(u<=knots[-1])
    m[np.nonzero(good)[0],i[good]]=1-a[good]
    m[np.nonzero(good)[0],i[good]+1]=a[good]
    return m


def base(t,u,knots,d):
    return np.column_stack([-t**3*(1+t)*u, -(hats(u,knots)+t**6*hats(t*u,knots)),
                            exchange_block(d,t,u)])


def modes(t):
    return np.cos(np.array([0.,1.,3.5,8.,16.])[:,None]*np.log(t))


def rows(ts,us,knots,ann,d):
    return np.vstack([base(t,us,knots,d) for t in ts]),vstack([ann.design(t,us) for t in ts],format='csr')


def run(n,rounds,tag,with_tail=True):
    with np.load(HERE.parent/'mellin_mod_converged.npz') as z: d=dict(z)
    ts=np.unique(np.r_[np.geomspace(.003,.12,13),np.linspace(.12,1,48),d['theta_grid']])
    knots=d['u_knots']
    us=np.unique(np.r_[knots,(knots[1:]+knots[:-1])/2,np.linspace(2.85,4.,5)])
    ann=Annuli(np.r_[0,np.geomspace(.35,170,n)],with_tail)
    cost=np.zeros(len(knots)); a,b=knots[:-1],knots[1:]
    cost[:-1]+=4*np.pi*(b-a)*(2*a+b)/6; cost[1:]+=4*np.pi*(b-a)*(a+2*b)/6
    cost=np.r_[1,cost,d['c0']]
    U,T=us,ts
    # Active-row exchange on a fixed training mesh, independent validation below.
    P,S=rows(T,U,knots,ann,d)
    t=np.repeat(T,len(U)); m=modes(t)
    scale=1/np.maximum(t**2,.0005)
    ng=len(cost); ps=[]; ms=[]; cols=[]
    active=np.arange(len(t))[::3]
    for it in range(rounds):
        C=np.column_stack([P,*cols])
        c=np.r_[cost,[v[0]**2 for v in ps]]
        for inner in range(100):
            res=linprog(c,A_ub=csr_matrix(C[active]*scale[active,None]),b_ub=-t[active]**3*scale[active],
                        bounds=(0,None),method='highs',options={'threads':1})
            if not res.success: raise ValueError(res.message)
            residual=(t**3+C@res.x)*scale
            bad=np.flatnonzero(residual>3e-7)
            if not len(bad): break
            new=bad[np.argsort(residual[bad])[-180:]]
            keep=active[res.ineqlin.residual<.00001]
            active=np.unique(np.r_[keep,new])
        else: raise RuntimeError('row exchange failed')
        prices=[]
        for j,mj in enumerate(m):
            dual=np.zeros(len(t));dual[active]=-res.ineqlin.marginals*scale[active]*mj[active]
            H=np.asarray(S.T@dual).reshape(ann.n,ann.n)
            H=(H+H.T)/2;H[0,0]+=1
            e,v=np.linalg.eigh(H)
            prices.extend((float(e[k]),j,v[:,k]) for k in range(2) if e[k]<-1e-8)
        prices.sort(key=lambda z:z[0])
        print(it,res.fun,max(residual), prices[0][0] if prices else 0,len(ps),len(active),flush=True)
        if it==rounds-1 or not prices: break
        for _,j,v in prices[:5]:
            ps.append(v);ms.append(j);cols.append(m[j]*(S@np.outer(v,v).ravel()))
    matrices=np.zeros((len(m),ann.n,ann.n))
    for lam,j,v in zip(res.x[ng:],ms,ps):
        matrices[j]+=lam*np.outer(v,v)
    np.savez(HERE/(tag+'.npz'),matrices=matrices,edges=ann.edges,knots=knots,base=res.x[:ng],
             C=res.fun,theta_train=T,u_train=U,omega=np.array([0.,1.,3.5,8.,16.]))
    return check(tag)


def check(tag):
    z=np.load(HERE/(tag+'.npz')); ann=Annuli(z['edges'],z['matrices'].shape[-1]>len(z['edges']));v=z['base']
    with np.load(HERE.parent/'mellin_mod_converged.npz') as f: d=dict(f)
    ts=np.unique(np.r_[np.geomspace(.0003,.12,41),np.linspace(.12,1,157)])
    us=np.unique(np.r_[0,np.geomspace(1e-6,.04,79),np.linspace(.04,2.8,202),np.geomspace(2.8,15,26)])
    worst=(-np.inf,0.,0.)
    for th in ts:
        T=np.tensordot(modes(np.array([th]))[:,0],z['matrices'],axes=1)
        res=th**3+base(th,us,z['knots'],d)@v+ann.design(th,us)@T.ravel()
        p=int(np.argmax(res));worst=max(worst,(res[p],th,us[p]))
    print('validation',len(ts),len(us),worst,flush=True)
    return worst


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=40)
    p.add_argument('--rounds',type=int,default=45);p.add_argument('--tag',default='fourier_dual')
    p.add_argument('--check',action='store_true');p.add_argument('--no-tail',action='store_true')
    a=p.parse_args()
    if a.check: check(a.tag)
    else: run(a.n,a.rounds,a.tag,not a.no_tail)
