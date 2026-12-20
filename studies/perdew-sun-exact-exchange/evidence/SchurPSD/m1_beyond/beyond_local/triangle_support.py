"""Common-triangle dual using exact three-overlap support, with a finite-grid objective sandwich.

The affine support constraint for each label triple is checked by diagonalizing
two rank-one projectors. Its maximizing p gives a linear supporting cut. A
restricted set of such linear cuts gives a numerical lower objective. Repair
all remaining label triples by increasing vertex prices to get an upper
objective, on the SAME exchange grid. Both endpoints use floating-point LPs.
"""
from itertools import combinations_with_replacement
import numpy as np
from scipy.sparse import csr_matrix,coo_matrix,hstack,vstack,block_diag
from scipy.optimize import linprog
from joint import observation
from triangles import integral


def maximizing_overlap(coef):
    p=(coef>0).astype(float)
    if np.all(coef>=0):
        return np.ones(3)
    if np.sum(p)!=2:
        return p
    i,j=np.flatnonzero(p)
    k=int(np.argmin(coef))
    a,b,L=coef[i],coef[j],-coef[k]
    x=np.clip(((a*b/L)**2-(a-b)**2)/(4*a*b),0.,1.)
    root=np.sqrt((a-b)**2+4*a*b*x)
    p[k]=x
    if root>0:
        p[i]=(1+(a-b+2*b*x)/root)/2
        p[j]=(1+(b-a+2*a*x)/root)/2
    else:
        p[i]=p[j]=.5
    return p


class Support:
    def __init__(self,edges,ell,t,u):
        n=len(edges)-1
        pairs=list(combinations_with_replacement(range(1,n+1),2))
        lookup={p:2*n+i for i,p in enumerate(pairs)}
        def idx(i,j):
            return lookup.get(tuple(sorted((i,j))),-1)
        self.ends=np.array([(i,j,k) for i,k in combinations_with_replacement(range(n+1),2)
                            for j in range(n+1) if i+j+k])
        self.vertices=[]
        self.indices=[]
        self.n=n
        self.length=2*n+2*len(pairs)
        self.obs=observation(edges,ell,t,u)
        for i,j,k in self.ends:
            verts=[]
            if j:
                verts.append((j-1,-1.))
            for e in (i,k):
                if e:
                    verts.append((n+e-1,-.5))
            self.vertices.append(verts)
            a,b,c=idx(i,j),idx(j,k),idx(i,k)
            self.indices.append([a,b,c+len(pairs) if c>=0 else -1])
        self.cost=np.r_[[integral(w) for w in zip(edges,edges[1:])]*2,np.zeros(2*len(pairs))]
        self.bounds=[(0,None)]*(2*n)+[(None,None)]*(2*len(pairs))
        self.planes=[(r,pattern) for r in range(len(self.ends))
                     for pattern in ((1,0,0),(0,1,0),(0,0,1),(1,1,1))]

    def rows(self):
        ri,ci,vals=[],[],[]
        for row,(r,p) in enumerate(self.planes):
            for col,val in self.vertices[r]:
                ri.append(row); ci.append(col); vals.append(val)
            for col,val in zip(self.indices[r],np.array([.5,.5,1.])*p):
                if col>=0 and val:
                    ri.append(row); ci.append(col); vals.append(val)
        return coo_matrix((vals,(ri,ci)),shape=(len(self.planes),self.length)).tocsr()

    def separate(self,y):
        deficits=[]
        for r,indices in enumerate(self.indices):
            coef=np.array([y[i] if i>=0 else 0. for i in indices])*[.5,.5,1.]
            p=maximizing_overlap(coef)
            deficit=coef@p+sum(y[i]*v for i,v in self.vertices[r])
            deficits.append(max(0.,deficit))
            if deficit>2e-11:
                self.planes.append((r,p))
        a=np.zeros((len(self.ends),2*self.n))
        for row,vs in enumerate(self.vertices):
            for i,v in vs:
                a[row,i]+=v
        d=np.asarray(deficits)
        scale=1e8
        repair=linprog(self.cost[:2*self.n],A_ub=a,b_ub=-d*scale,bounds=(0,None),method='highs')
        assert repair.success,repair.message
        return repair.fun/scale


def compare(arrays,specs,rounds=12):
    (mat,t,u),(check,tc,uc),cost,_=arrays
    groups=[Support(edges,ell,t,u) for edges,ell in specs]
    c=np.r_[cost,np.concatenate([g.cost for g in groups])]
    bounds=[(0,None)]*len(cost)+sum((g.bounds for g in groups),[])
    scale=1/np.maximum(t**3,1e-4)
    grid=-hstack([csr_matrix(mat),*[g.obs.T for g in groups]],format='csr').multiply(scale[:,None])
    for it in range(rounds):
        pieces=block_diag([g.rows() for g in groups],format='csr')
        planes=hstack([csr_matrix((pieces.shape[0],len(cost))),pieces],format='csr')
        res=linprog(c,A_ub=vstack([grid,planes]),b_ub=np.r_[-scale*t**3,np.zeros(planes.shape[0])],
                    bounds=bounds,method='highs',options={'primal_feasibility_tolerance':3e-9,
                                                          'dual_feasibility_tolerance':3e-9})
        assert res.success,res.message
        off=len(cost)
        extra=0.
        for g in groups:
            extra+=g.separate(res.x[off:off+g.length])
            off+=g.length
        if extra<2e-8 or it==rounds-1:
            off=len(cost)
            residual=tc**3-check@res.x[:off]
            for g,(edges,ell) in zip(groups,specs):
                residual-=observation(edges,ell,tc,uc).T@res.x[off:off+g.length]
                off+=g.length
            worst=np.argmax(residual)
            return it+1,res.fun,res.fun+extra,extra,planes.shape[0],residual[worst],tc[worst],uc[worst]


def common_shapes(arrays):
    specs=[([.06,.13,.26,.38,.49,.52,.72,.94,1.5,2.5],2.),
           ([.09,.2,.32,.45,.59,.76,1.,1.35,2.3],1.6),
           ([.15,.24948,.28130,.39917,.45007,.58,.87,1.7],1.25)]
    return compare(arrays,specs)


if __name__=='__main__':
    from refit import grid_arrays
    print(common_shapes(grid_arrays()))
