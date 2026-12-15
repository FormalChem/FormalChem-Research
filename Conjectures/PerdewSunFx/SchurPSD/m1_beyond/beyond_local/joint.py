"""Solve the pair LP with entire common-triangle extension systems, not selected cuts."""
import numpy as np
from scipy.sparse import bmat, block_diag, coo_matrix, csr_matrix, vstack
from scipy.optimize import linprog
from itertools import combinations_with_replacement
from triangle_extension import extension
from refit import grid_arrays


def observation(edges,ell,t,u):
    n=len(edges)-1
    pairs=list(combinations_with_replacement(range(1,n+1),2))
    key=np.zeros((n+1,n+1),int)
    for i,(j,k) in enumerate(pairs):
        key[j,k]=key[k,j]=i
    nodes=np.asarray(edges)
    rows=[]
    cols=[]
    values=[]
    for side,radius in enumerate((1.,ell)):
        i=np.searchsorted(nodes,u/radius,side='right')
        j=np.searchsorted(nodes,t*u/radius,side='right')
        mask=(i<=n)&(j<=n)&(i>0)&(j>0)&(u>0)
        rows.extend(2*n+side*len(pairs)+key[i[mask],j[mask]])
        cols.extend(np.flatnonzero(mask))
        values.extend(radius**4/(2*np.pi*u[mask]**6))
    return coo_matrix((values,(rows,cols)),shape=(2*n+2*len(pairs),len(u))).tocsr()


def solve(arrays,specs):
    (mat,t,u),(check,tc,uc),c,_=arrays
    eqs=[]
    ub=[]
    obs=[]
    hold=[]
    rhs=[]
    for edges,ell,mode in specs:
        eq,ineq,r=extension(edges,ell,lambda a,b:0.,mode,systems_only=True)
        eqs.append(eq)
        ub.append(ineq)
        rhs.append(r)
        obs.append(observation(edges,ell,t,u))
        hold.append(observation(edges,ell,tc,uc))
    aeq=bmat([[-vstack(obs),block_diag(eqs,format='csr')]],format='csr')
    aub=block_diag([csr_matrix(mat.T),*ub],format='csr')
    b=np.r_[c,np.zeros(aub.shape[0]-len(c))]
    r=np.concatenate(rhs)
    objective=np.r_[-t**3,np.zeros(aeq.shape[1]-len(t))]
    res=linprog(objective,A_ub=aub,b_ub=b,A_eq=aeq,b_eq=r,bounds=(0,None),
                method='highs',options={'primal_feasibility_tolerance':2e-8,'dual_feasibility_tolerance':2e-8})
    assert res.success,res.message
    error=max(np.max(np.abs(aeq@res.x-r)),np.max(aub@res.x-b),-np.min(res.x))
    dual=b@res.ineqlin.marginals+r@res.eqlin.marginals
    assert abs(res.fun-dual)<2e-7 and error<3e-6
    z=-res.ineqlin.marginals[:len(c)]
    bad=tc**3-check@z-vstack(hold).T@res.eqlin.marginals
    ix=bad.argmax()
    return -res.fun,error,len(res.x),aub.shape[0],float(bad[ix]),tc[ix],uc[ix]


def joint_runs(arrays=None):
    if arrays is None:
        arrays=grid_arrays()
    e=[.06,.13,.26,.38,.49,.52,.72,.94,1.5,2.5]
    configs=[('geometry',[(e,2.,'geometry')]),('schur',[(e,2.,'schur')]),
             ('fermion',[(e,2.,'fermion')])]
    for name,specs in configs:
        yield name,solve(arrays,specs)


if __name__=='__main__':
    for row in joint_runs():
        print(row,flush=True)
