"""Radial angular integration and a finite three-dimensional quadrature for J_F."""
import json
import sys
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize, differential_evolution
from scipy.spatial.distance import cdist

OUT = Path(__file__).resolve().parent
B = 4*np.pi/3
SLATER = 3*B**(1/3)/4
TARGET = 1.09243721447
lane = solve_ivp(lambda r,y: [y[1], -2*y[1]/r-y[0]**3], (1e-7,7.0),
                 [1-1e-14/6,-1e-7/3], rtol=2e-12, atol=2e-14, dense_output=True)
from scipy.optimize import brentq
ZERO = brentq(lambda r:lane.sol(r)[0],6.8,7.)
def radial(n, kind, par=None):
    # Midpoint radial quadrature. The shell angle integrals are analytic.
    r=(np.arange(n)+.5)/n
    if kind=='lane':
        dens=np.maximum(0,lane.sol(r*ZERO)[0])**3
        mass=1 if par is None else par
    elif kind=='ball':
        dens=np.ones(n)
        mass=216 if par is None else par
    elif kind=='core_halo':
        dens=np.exp(-.5*(r/.115)**2)+.014*np.exp(-.5*(r/.38)**2)
        mass=4
    elif kind=='layers':
        dens=.12+(1+.88*np.cos(12*np.pi*r))**2
        mass=14
    else:
        mass=np.exp(par[0])
        dens=np.exp(np.interp(r,np.linspace(0,1,len(par)-1),par[1:]))
    w=4*np.pi*r*r/n
    dens=dens*(mass/(w@dens))
    return r,dens,dens*w

def radial_fit(n,kind,par=None,fit=True):
    r,rho,m=radial(n,kind,par)
    I=m@rho**(1/3)
    lo=np.abs(r[:,None]-r)
    hi=r[:,None]+r
    product=2*r[:,None]*r
    def angular(v,mu):
        s=mu[:,None]+v[:,None]*v
        cut=np.clip(1/np.maximum(s,1e-40),lo,hi)
        cap=(cut**2-lo**2)/(2*product)
        pot=(cut-lo)/product
        gain=pot-s*cap
        return cap,gain
    def calc(z):
        v=z[:n]
        mu=z[n:]
        cap,gain=angular(v,mu)
        weighted=cap*(m[:,None]*m)
        g_v=m*v-.5*(weighted+weighted.T)@v
        g_mu=.5*m*(1-cap@m)
        value=(m@(v*v+mu+gain@m))/(2*I)
        return value,np.r_[g_v,g_mu]/I
    def prices(v):
        if sum(m)<=1+1e-12: return np.zeros(n)
        low=np.zeros(n)
        high=np.full(n,4*rho.max()**(1/3)+10)
        while (angular(v,high)[0]@m>1).any():
            high*=2
        for _ in range(44):
            mid=(high+low)/2
            excess=angular(v,mid)[0]@m>1
            low=np.where(excess,mid,low)
            high=np.where(excess,high,mid)
        return high
    zero=np.zeros(n)
    mu=prices(zero)
    base=calc(np.r_[zero,mu])[0]
    # mu at F=0 is 1/r_1 for N>1 (at N=1, zero is also optimal).
    rmark=(1/np.sqrt(1+r) if abs(sum(m)-1)<1e-12 else np.sqrt(np.maximum(mu,0)))
    out={'N':float(sum(m)),'bare':base}
    if not fit:
        return out
    raw=[zero,.45*rho**(1/6),.55*rmark]
    best=base
    for name,v in zip(('zero','local','radius'),raw):
        val=calc(np.r_[v,prices(v)])[0]
        out[name]=val
        best=min(val,best)
    # Eigensolver at F=0 identifies whether a positive-diagonal rank-one
    # direction is descending; if so start the joint convex-in-(v^2,mu) fit there.
    cap=angular(zero,mu)[0]
    H=np.diag(m)-(m[:,None]*m)*(cap+cap.T)/2
    d=np.sqrt(m)
    ev,U=np.linalg.eigh(H/(d[:,None]*d))
    out['initial_eigenvalue']=ev[0]
    starts=[raw[1],raw[2]]
    if ev[0]<-1e-8:
        amp=np.abs(U[:,0]/d)
        starts.append(amp*(.8/np.sqrt(m@(amp**2)/sum(m))))
    for v in starts:
        res=minimize(calc,np.r_[v,prices(v)],jac=True,method='L-BFGS-B',
                     bounds=[(0,None)]*(2*n),options={'ftol':2e-13,'gtol':1e-9,'maxiter':210})
        v=res.x[:n]
        best=min(best,calc(np.r_[v,prices(v)])[0])
    out['optimized']=best
    return out

def cells(n,p):
    axis=(np.arange(n)+.5)*2/n-1
    coords=np.stack(np.meshgrid(axis,axis,axis,indexing='ij'),-1).reshape(-1,3)
    x,y,z=coords.T
    if isinstance(p,str):
        if p=='droplets':
            rho=np.exp(-((x+.41)**2+(y+.07)**2+z*z)/.032)+.31*np.exp(-((x-.36)**2+(y-.12)**2+(z+.11)**2)/.075)
            N=2.7
        elif p=='layers':
            rho=(1+.87*np.cos(3*np.pi*x+.6*y))*(1+.23*np.sin(2*np.pi*z))
            N=11
        elif p=='random':
            rng=np.random.default_rng(173)
            rho=sum(np.exp(-np.sum(((coords-c)/s)**2,axis=1))*w for c,s,w in
                    zip(rng.uniform(-.7,.7,(7,3)),rng.uniform(.15,.55,(7,3)),rng.uniform(.2,1.3,7)))
            N=6.3
        else:
            raise ValueError(p)
    else:
        N=np.exp(p[0])
        rho=np.exp(-p[1]*((x+.32)**2+1.3*(y-.06)**2+z*z))+np.exp(p[2]-p[3]*((x-.33)**2+(y+.11)**2+1.8*z*z))
        rho*=np.exp(p[4]*np.cos(2*np.pi*(x+.21*y))+.45*p[5]*np.sin(np.pi*(y+z)))
    volume=(2/n)**3
    rho=rho*(N/(rho.sum()*volume))
    return coords,rho,rho*volume

class Grid:
    def __init__(self,n):
        self.n=n
        coords=cells(n,'layers')[0]
        self.dist=cdist(coords,coords)
        # Exact central-cube potential at its midpoint for the self cell.
        np.fill_diagonal(self.dist,(2/n)/(6*np.log((1+np.sqrt(3))/np.sqrt(2))-np.pi/2))
        self.order=np.argsort(self.dist,axis=1)
        self.K=1/self.dist

    def evaluate(self,p,fit):
        _,rho,m=cells(self.n,p)
        I=m@rho**(1/3)
        ids=np.arange(len(m))
        def fill(score,order):
            msort=m[order]
            cum=np.cumsum(msort,axis=1)
            ind=np.minimum((cum<1).sum(axis=1),len(m)-1)
            mu=np.maximum(0,score[ids,order[ids,ind]])
            return mu
        mu=fill(self.K,self.order)
        bare=m@(mu+np.maximum(self.K-mu[:,None],0)@m)/(2*I)
        out={'N':float(sum(m)),'max_cell_mass':max(m),'bare':bare}
        if not fit:
            return out
        # Cone of rank-one factors squared: d_i=(b_1 a_i+b_2/r_i+b_3)/3,
        # with nonnegative coefficients. Scale the constant to give it inverse-length units.
        basis=np.stack([rho**(1/3),mu,np.full(len(mu),I/sum(m))],axis=1)
        def score(b):
            v=np.sqrt(np.maximum(basis@b,1e-18))
            S=self.K-v[:,None]*v
            order=np.argsort(-S,axis=1)
            price=fill(S,order)
            return (m@(v*v+price+np.maximum(S-price[:,None],0)@m))/(2*I)
        samples=[(bare,np.zeros(3))]
        for b in ([.25,0,0],[0,.25,0],[.07,.13,.03],[.85,0,0],[0,.9,0]):
            samples.append((score(b),np.array(b)))
        out['local']=samples[1][0]
        out['radius']=samples[2][0]
        val,b=min(samples,key=lambda item:item[0])
        # Use the profile subgradient and the optimal partial last cell.
        def cost(b):
            v=np.sqrt(np.maximum(basis@b,1e-18))
            S=self.K-v[:,None]*v
            order=np.argsort(-S,axis=1)
            mu=fill(S,order)
            used=(S>mu[:,None]).astype(float)*m
            # Equal-score ties may share mass; allocate only available capacity.
            tied=(S==mu[:,None])&(mu[:,None]>0)
            share=tied@m
            used+=tied*m*np.minimum(1,np.maximum(0,1-used.sum(axis=1))/np.maximum(1e-250,share))[:,None]
            W=m[:,None]*used
            g=(m*v-.5*(W+W.T)@v)/(2*v)
            value=(m@(v*v+mu+np.maximum(S-mu[:,None],0)@m))/(2*I)
            return value,g@basis/I
        for b0 in [np.maximum(b,1e-5)]:
            res=minimize(cost,b0,jac=True,method='L-BFGS-B',bounds=[(0,4)]*3,
                         options={'maxiter':20,'ftol':1e-9})
            val=min(val,score(res.x))
        out['optimized_basis']=val
        return out

def main():
    result={'target':TARGET,'slater':SLATER,'finite_ball_lower_216':SLATER*(1-1/12+1/(40*6**3))}
    for n in (64,144):
        result['radial_'+str(n)]={k:radial_fit(n,k) for k in ['ball','lane','core_halo','layers']}
    def radial_obj(p):
        return -radial_fit(28,'custom',p,False)['bare']
    opts=dict(seed=468,popsize=5,maxiter=10,polish=False,workers=1)
    adv=differential_evolution(radial_obj,[(0,6)]+[(-1.8,1.8)]*5,**opts)
    result['radial_search']={'parameters':adv.x.tolist(),'evaluations':adv.nfev,
                             'objective':'bare','refit':{n:radial_fit(n,'custom',adv.x) for n in (64,144)}}
    # On a finite cube also include the exactly symmetric admissible ball hole.
    # The latter is independent of ALL PSD kernels, so maximization of that lower
    # estimate genuinely seeks adverse densities for inf_F J_F.
    grid=Grid(6)
    def lower(grid,p):
        _,rho,m=cells(grid.n,p)
        # Symmetric pair acceptance based on the smaller endpoint bathtub radius.
        # Obtain a partial-cell row optimizer first, then intersect with its transpose.
        sortedm=m[grid.order]
        prior=np.cumsum(sortedm,axis=1)-sortedm
        pref=np.clip((1-prior)/sortedm,0,1)
        row=np.empty_like(pref)
        np.put_along_axis(row,grid.order,pref,axis=1)
        return m@((np.minimum(row,row.T)*grid.K)@m)/(2*(m@rho**(1/3)))
    opt=differential_evolution(lambda p:-lower(grid,p),[(1,5.5),(.2,14),(-2,2),(.2,14),(-1,1),(-1,1)],
                               seed=988,popsize=5,maxiter=12,polish=False,workers=1)
    result['three_d_search']={'parameters':opt.x.tolist(),'evaluations':opt.nfev,
                              'objective':'symmetric feasible pair lower bound on inf_F J_F'}
    for n in (8,11,14):
        gr=Grid(n)
        rows={}
        for name,p in [('droplets','droplets'),('layers','layers'),('random','random'),('adversarial',opt.x)]:
            row=gr.evaluate(p,n<=11 or name=='adversarial')
            row['symmetric_lower_grid']=lower(gr,p)
            rows[name]=row
        result['grid_'+str(n)]=rows
    (OUT/'bathtub.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=1))
if __name__=='__main__':
    main()
