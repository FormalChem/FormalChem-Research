"""Reoptimize saved PSD directions, row bound, radial hats and nonlocal cuts.

Uses the saved grid only as a numerical experiment. The same exchange block is
evaluated at interleaved densities and distances as a separate feasibility check.
"""
import sys
import numpy as np
from scipy.optimize import linprog
from level_windows import DATA, hat_grid, kernel_mark, sign_price
sys.path.insert(0,str(DATA))
from continue_mellin_mod import (hermite_kernel_elem, hermite_delta_cross, laguerre_half_fact,
                                yukawa_kernel_elem_u, yukawa_delta_cross_u)


def exchange_block(data,t,u):
    p=data['p_even']
    ps=[(v,j) for v in p for j in range(3)]
    norms=np.array([hermite_kernel_elem(v,j,v,j,1.,np.array(0.))**.5 for v,j in ps])
    y=data['a_yuk']
    yn=(y**3/(8*np.pi))**.5
    names=data['mod_names']
    mix=np.array([1. if n=='base' else np.cos(float(n[3:])*np.log(t))
                  if n.startswith('cos') else np.exp(-float(n[3:])*np.log(t)**2) for n in names])
    he=np.tensordot(mix,data['ME_by_m'],axes=1)
    hy=np.tensordot(mix,data['MY_by_m'],axes=1)
    center=sum(he[0,i+1]*hermite_delta_cross(v,j,t,u)/norms[i] for i,(v,j) in enumerate(ps))
    s=p[:,None]*p[None,:]*t**2/(p[:,None]+p[None,:]*t**2)
    z=s[:,:,None]*u**2
    gauss=(s/np.pi)**1.5/t
    normalized=he[1:,1:]/np.outer(norms,norms)
    for order in range(5):
        coeff=np.zeros_like(s)
        for i in range(3):
            j=order-i
            if 0<=j<3:
                coeff+=normalized[i::3,j::3]*(s/p[:,None])**i*(s/(t*t*p[None,:]))**j
        center+=np.einsum('ij,iju->u',coeff*gauss,np.exp(-z)*laguerre_half_fact(order,z))
    yuk=sum(hy[0,i+1]*yukawa_delta_cross_u(v,t,u)/yn[i] for i,v in enumerate(y))
    for i,j in zip(*np.nonzero(hy[1:,1:])):
        yuk+=hy[i+1,j+1]*yukawa_kernel_elem_u(y[i],y[j],t,u)/(yn[i]*yn[j])
    return 2*t**3*(u*center+yuk)


def hats(z,knots):
    idx,a,b=hat_grid(z,knots)
    out=np.zeros((len(z),len(knots)))
    rows=np.arange(len(z))
    out[rows,idx]=a
    out[rows,idx+1]=b
    return out


class SavedRays:
    """Independently reweight the positive eigendirections of every saved PSD block."""
    def __init__(self,data):
        self.p=data['p_even']
        self.ys=data['a_yuk']
        self.ps=[(p,j) for p in self.p for j in range(3)]
        self.enorm=np.array([hermite_kernel_elem(p,j,p,j,1.,np.array(0.))**.5 for p,j in self.ps])
        self.ynorm=(self.ys**3/(8*np.pi))**.5
        self.groups=[]
        self.cost=[]
        for name,he,hy in zip(data['mod_names'],data['ME_by_m'],data['MY_by_m']):
            for kind,h in enumerate((he,hy)):
                vals,v=np.linalg.eigh(h)
                kept=vals>1e-12
                if np.any(kept):
                    v=v[:,kept].T
                    self.groups.append((name,kind,v))
                    self.cost.extend(v[:,0]**2)
        self.cost=np.array(self.cost)

    def tensors(self,t,u):
        ue=2*t**3*u
        e=len(self.ps)
        ek=np.zeros((e+1,e+1,len(u)))
        for i,(p,j) in enumerate(self.ps):
            ek[0,i+1]=ue*hermite_delta_cross(p,j,t,u)/self.enorm[i]
        for i,(p,j) in enumerate(self.ps):
            for k,(q,l) in enumerate(self.ps):
                ek[i+1,k+1]=ue*hermite_kernel_elem(p,j,q,l,t,u)/(self.enorm[i]*self.enorm[k])
        n=len(self.ys)
        yk=np.zeros((n+1,n+1,len(u)))
        for i,p in enumerate(self.ys):
            yk[0,i+1]=2*t**3*yukawa_delta_cross_u(p,t,u)/self.ynorm[i]
            for j,q in enumerate(self.ys):
                yk[i+1,j+1]=2*t**3*yukawa_kernel_elem_u(p,q,t,u)/(self.ynorm[i]*self.ynorm[j])
        return ek,yk

    def values(self,t,u):
        ek,yk=self.tensors(t,u)
        values=[]
        for name,kind,v in self.groups:
            mod=(1. if name=='base' else np.cos(float(name[3:])*np.log(t))
                 if name.startswith('cos') else np.exp(-float(name[3:])*np.log(t)**2))
            table=ek if kind==0 else yk
            factors=(v[:,:,None]*v[:,None,:]).reshape(len(v),-1)
            values.append(mod*factors@table.reshape(table.shape[0]**2,-1))
        return np.vstack(values).T


def full_refit(fixed,rounds=6,arrays=None):
    """Adaptive trilinear and density-only separation, with freely weighted saved rays."""
    from triangle_extension import DualCut,atomic_ordered
    (mat,t,u),(check,tc,uc),c,ray_count=grid_arrays() if arrays is None else arrays
    base_count=len(c)
    reports=[]
    edges=[.06,.13,.26,.38,.49,.52,.72,.94,1.5,2.5]
    for it in range(rounds+1):
        # The scaling improves accuracy on the small-theta rows while preserving their meaning.
        scaling=1/np.maximum(t**3,1.e-4)
        res=linprog(c,A_ub=-mat*scaling[:,None],b_ub=-t**3*scaling,
                    bounds=(0,None),method='highs',options={'primal_feasibility_tolerance':1e-9,
                                                            'dual_feasibility_tolerance':1e-9})
        assert res.success,res.message
        mu=np.maximum(0.,-res.ineqlin.marginals)*scaling
        residual=tc**3-check@res.x
        j=residual.argmax()
        reports.append((it,len(c)-base_count,res.fun,residual[j],tc[j],uc[j]))
        if it==rounds:
            break
        additions=fixed.copy() if it==0 else []
        co=DualCut(edges,2.,atomic_ordered((mu,t,u)))
        if mu@co(t,u)>1.00001:
            additions.append(co)
        for n in (50,90):
            k=np.geomspace(.14,2.1,n)
            price,v=sign_price(mu,t,u,k,826+it)
            if price>1.00001:
                additions.append(lambda th,uu,k=k,v=v:kernel_mark(v,k,th,uu))
        for func in additions:
            mat=np.column_stack((mat,func(t,u)))
            check=np.column_stack((check,func(tc,uc)))
            c=np.r_[c,1.]
        if not additions:
            break
    return reports,ray_count


def archived_geometric_mean():
    with np.load(DATA/'mellin_mod_converged.npz') as archive:
        d=dict(archive)
    th=d['theta_grid']
    us=d['u_grid']
    th=th[(th>=.4)&(th<=.9)]
    us=us[(us>=.4)&(us<=1)]
    gains=[]
    for t in th:
        h=np.interp(us,d['u_knots'],d['h_vals'])
        h2=t**6*np.interp(t*us,d['u_knots'],d['h_vals'])
        gm=2*np.sqrt(h*h2)
        raw=np.maximum(0,t**3*(1-d['alpha']*(1+t)*us)+exchange_block(d,t,us))
        for i,u in enumerate(us):
            gains.append((raw[i]-gm[i],t,u,raw[i],gm[i],h[i]+h2[i]))
    return max(gains)


def grid_arrays():
    with np.load(DATA/'mellin_mod_converged.npz') as f:
        data=dict(f)
    ts,us=data['theta_grid'],data['u_grid']
    knots=data['u_knots']
    av=SavedRays(data)
    def rows(tt,uu):
        t,u=np.broadcast_arrays(tt[:,None],uu)
        blocks=[]
        for th in tt:
            h=hats(uu,knots)+th**6*hats(th*uu,knots)
            blocks.append(np.column_stack((th**3*(1+th)*uu,-av.values(th,uu),h)))
        return np.vstack(blocks),t.ravel(),u.ravel()
    mat,t,u=rows(ts,us)
    check,tc,uc=rows((ts[1:]+ts[:-1])/2,(us[1:]+us[:-1])/2)
    a,b=knots[:-1],knots[1:]
    hc=np.zeros_like(knots)
    hc[:-1]+=4*np.pi*(b-a)*(2*a+b)/6
    hc[1:]+=4*np.pi*(b-a)*(a+2*b)/6
    c=np.r_[1.,av.cost,hc]
    return (mat,t,u),(check,tc,uc),c,len(av.cost)
