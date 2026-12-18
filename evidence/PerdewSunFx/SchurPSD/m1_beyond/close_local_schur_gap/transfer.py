"""Refit continuum-valid profile tests on a finite unrestricted pointwise grid.
Every angular sinc integral for a log-annular indicator is evaluated via its
primitive. Only the pointwise constraints, never the ray integrals, are sampled.
"""
import argparse, json
import numpy as np
from scipy.special import sici, fresnel
from scipy.sparse import csr_matrix, hstack
from solve import linprog, PI, NORM

def grids(nt,nu):
    # Include both near-diagonal and low-theta rows. Positive-radius inequalities.
    theta=np.r_[np.geomspace(.006, .14,nt//5,endpoint=False),np.linspace(.14,.96,nt-2*(nt//5),endpoint=False),1-np.geomspace(.04,.00005,nt//5-1),1.]
    u=np.r_[np.geomspace(.001,.12,nu//5,endpoint=False),np.linspace(.12,2.05,nu-2*(nu//5),endpoint=False),np.linspace(2.05,4,nu//5)]
    return theta,u

def ci_primitive(z):
    return sici(z)[1]-np.sinc(z/PI)

def b_primitive(z):
    return np.sqrt(2*PI)*fresnel(np.sqrt(2*z/PI))[0]

def atom_data(edges,t,u):
    h=edges[1]-edges[0]
    n=len(edges)-1
    s=-np.log(t)
    k=np.exp(edges)[:,None]
    z=k*u
    d=int(np.floor(s/h+1e-11))
    frac=max(0.,s-d*h)
    A=ci_primitive(z)
    J=ci_primitive((z[1:]*np.exp(-frac)))
    bands=[(d,2*t**3.5*(J-A[:-1])/h),(d+1,2*t**3.5*(A[1:]-J)/h)]
    B=t**2*np.diff(b_primitive(z),axis=0)/u**1.5+t**5*np.diff(b_primitive(t*z),axis=0)/(t*u)**1.5
    return [(d,a[:n-d]) for d,a in bands if d<n],B/(NORM*np.sqrt(h))

def atom_rays(edges,t,u,v):
    bands,b=atom_data(edges,t,u)
    z=v[:,1:]
    arr=(2*v[:,0,None]*z)@b
    for d,a in bands:
        n=len(a)
        arr+=(z[:,:n]*z[:,d:])@a
    return arr

def g_matrix(t,u,knots):
    tt,uu=np.broadcast_arrays(t[:,None],u)
    tt=tt.ravel()
    uu=uu.ravel()
    ii=np.arange(len(uu)); shape=(len(uu),len(knots))
    total=csr_matrix(shape)
    for x,a in ((uu,uu),(tt*uu,tt**7*uu)):
        ix=np.clip(knots.searchsorted(x,side="right")-1,0,len(knots)-2)
        blend=(x-knots[ix])/(knots[ix+1]-knots[ix])
        total+=csr_matrix((np.r_[a*(1-blend),a*blend],(np.r_[ii,ii],np.r_[ix,ix+1])),shape=shape)
    # Nodal variable (r+.025)g gives moderate entries in the pointwise matrix.
    return total.multiply(1/(knots+.025)).tocsr()

def g_cost(knots):
    # Exact polynomial integration on each linear element, with g=0 just after
    # the outermost grid point. Endpoint value at a single radius has zero cost.
    x,w=np.polynomial.legendre.leggauss(3); b=(1+x)/2
    h=np.diff(knots)
    r=knots[:-1,None]+h[:,None]*b
    a=4*PI*r*r*(h[:,None]*w/2)
    return (np.r_[a@(1-b),0]+np.r_[0,a@b])/(knots+.025)

def gaussian_atom(t,u):
    v=np.array([.06**2,.09**2])
    c=np.array([.9893,-1.])
    out=np.zeros((len(t),len(u)))
    for i in range(2):
        for j in range(2):
            var=v[i]+v[j]/t[:,None]**2
            out+=2*t[:,None]**2*c[i]*c[j]*np.exp(-u**2/(2*var))/(2*PI*var)**1.5
    return out

def data(t,u,edges,rays,om,knots,gaussian=False):
    us=np.broadcast_to(u,(len(t),len(u))).ravel()
    ts=np.broadcast_to(t[:,None],(len(t),len(u))).ravel()
    basis=np.empty((len(t),len(u),len(rays)+len(om)))
    for i,theta in enumerate(t):
        basis[i,:,:len(rays)]=atom_rays(edges,theta,u,rays).T
        basis[i,:,len(rays):]=2*theta**3.5*np.cos(-np.log(theta)*om)[None,:]
    regular=(-us[:,None])*basis.reshape(len(us),-1)
    if gaussian: regular=np.c_[regular,-us*gaussian_atom(t,u).ravel()]
    return hstack((csr_matrix((ts**3*(1+ts)*us)[:,None]),g_matrix(t,u,knots)),format='csr'),regular,ts**3

def fit(t,u,edges,rays,om,knots,limit,gaussian=False,warm=None):
    fm,reg,rhs=data(t,u,edges,rays,om,knots,gaussian)
    c=np.r_[1.,g_cost(knots),rays[:,0]**2,np.zeros(len(om)+int(gaussian))]
    size=len(u)
    # Grow the active pointwise set until every one of nt*nu rows is checked.
    active=np.zeros(rhs.size,dtype=bool)
    active.reshape(len(t),size)[::5,::5]=True
    active.reshape(len(t),size)[-1,::3]=True
    if warm is not None: active|=warm>0
    for it in range(limit):
        constraint=hstack((fm[active],csr_matrix(reg[active])),format='csr')
        sol=linprog(c,A_ub=-constraint,b_ub=-rhs[active],bounds=[(None,None)]+[(0,None)]*(len(c)-1),method='highs',options={'threads':1,'primal_feasibility_tolerance':2e-9,'dual_feasibility_tolerance':2e-9})
        if not sol.success:
            if sol.status==3 and not active.all():
                active[:]=True
                continue
            raise RuntimeError(sol.message)
        z=sol.x
        deficit=rhs-fm@z[:fm.shape[1]]-reg@z[fm.shape[1]:]
        print('repricing',it,active.sum(),sol.fun,deficit.max(),flush=True)
        if deficit.max()<3e-8: break
        add=np.flatnonzero((deficit>2e-8)&~active)
        if not len(add): break
        active[add[np.argsort(deficit[add])[-max(200,len(t)*6):]]]=True
    else: raise RuntimeError('pointwise row generation unfinished')
    mass=np.zeros_like(rhs); mass[active]=-sol.ineqlin.marginals
    print('free_alpha',z[0],'finite_primal',rhs@mass,'finite_dual',c@z,'max_deficit',deficit.max(),flush=True)
    return z, c, mass, float(deficit.max())

def main():
    p=argparse.ArgumentParser()
    p.add_argument('source')
    p.add_argument('--tag',default='transfer')
    p.add_argument('--nt',type=int,default=100)
    p.add_argument('--nu',type=int,default=250)
    p.add_argument('--limit',type=int,default=35)
    p.add_argument('--round',type=int,default=-1)
    p.add_argument('--holdout',action='store_true')
    p.add_argument("--two-gaussian",action="store_true")
    p.add_argument("--warm")
    a=p.parse_args()
    src=np.load(a.source)
    edges=src['edges']; trace=json.loads(str(src['trace']))
    rays=src['rays'][:trace[a.round]['nray']]
    # Include every limiting symbol extracted in the source run.
    om=src['omegas']
    t,u=grids(a.nt,a.nu)
    knots=np.r_[0.,u]
    print('unrestricted rows',len(t),len(u),'annular rays',len(rays),'symbol tests',len(om),flush=True)
    warm=np.load(a.warm)["prices"] if a.warm else None
    if warm is not None and a.two_gaussian:
        print("old pointwise primal additional Gaussian form",np.sum(gaussian_atom(t,u)*u*warm.reshape(len(t),-1)),flush=True)
    z,c,mass,deficit=fit(t,u,edges,rays,om,knots,a.limit,a.two_gaussian,warm)
    np.savez_compressed(a.tag+'.npz',theta=t,u=u,knots=knots,edges=edges,rays=rays,omega=om,coeff=z,cost=c,prices=mass,deficit=deficit,two_gaussian=a.two_gaussian)
    if a.holdout:
        th=np.unique(np.r_[t,(t[:-1]+t[1:])/2])
        uh=np.unique(np.r_[u,(u[:-1]+u[1:])/2])
        worst=(-np.inf,0,0)
        for batch in np.array_split(th,10):
            m,r,rhs=data(batch,uh,edges,rays,om,knots,a.two_gaussian)
            d=(rhs-m@z[:m.shape[1]]-r@z[m.shape[1]:]).reshape(len(batch),len(uh))
            i,j=np.unravel_index(d.argmax(),d.shape)
            worst=max(worst,(float(d[i,j]),float(batch[i]),float(uh[j])))
        print('holdout max deficit, theta, u',*worst,flush=True)
if __name__=='__main__': main()
