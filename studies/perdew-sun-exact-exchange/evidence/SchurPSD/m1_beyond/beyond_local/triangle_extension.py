"""Three-vertex marginal-extension LP at a fixed triangle shape.

In the exchange LP convention, the physical mu is the pushforward of
max(a,b)^6*p(x,y) dx dy/(2*r*I) to (theta,u). Thus X/I=int theta^3 dmu.
The positive-measure zero-density case is assigned p=0. A physical signed
kernel ell^4/(4*pi*r^7) times endpoint indicators, integrated against p/I,
therefore has LP coefficient ell^4/(2*pi*u^6) times the same indicators.
This accounts for the ordered-pair and radius factors in pair_hist and observation.

The observed pair measure has already been integrated against s^4 ds/s.
Every vertex has the SAME known label intensity I_J=integral_J z^-5 dz
after dividing by integral a^4. Label 0 includes all unobserved values
(including the vacuum). Triples with at least one observed vertex have
finite intensity. All unobserved pairs are free; none are set equal to zero.

m(i,j,k) counts triangles with center class j and unordered endpoints i<=k.
Their three e's are p_ij, p_jk, p_ik integrated on that class. Nonnegative
e<=m, prescribed short/long marginals, and common label counts constitute
the geometry constraints. For PSD with p itself a Gram matrix use the bound
c*p01+d*p12 <= sqrt(c^2+d^2+2*c*d*p02). The rank-one normalized orbital
vectors instead give c*p01+d*p12 <= (c+d+sqrt((c-d)^2+4*c*d*p02))/2,
by diagonalizing the sum of two rank-one projectors. Supporting tangents
give valid linear outer constraints. No optimization enforces p=1 on the
event that distinct points happen to have the same density.
"""
from itertools import combinations_with_replacement
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from triangles import integral, BinnedPairs
from level_windows import discrete_pairs


def pair_hist(ordered, labels, ell):
    def interval(j):
        return tuple(ell*np.asarray(labels[j-1]))
    totals=[]
    for j,k in combinations_with_replacement(range(1,len(labels)+1),2):
        a,b=interval(j),interval(k)
        v=ordered(a,b)
        if j!=k:
            v+=ordered(b,a)
        totals.append(ell**4*v)
    return np.array(totals)


def atomic_ordered(triples):
    mu,t,u=triples
    mask=(u>0)&(mu>0)
    v=(t*u)[mask]
    u=u[mask]
    w=mu[mask]/(2*np.pi*u**6)
    def ordered(a,b):
        return np.sum(w[(u>=a[0])&(u<a[1])&(v>=b[0])&(v<b[1])])
    return ordered


def extension(edges,ell,ordered,mode='fermion',detailed=False,systems_only=False):
    labels=list(zip(edges,edges[1:]))
    n=len(labels)
    pairs=list(combinations_with_replacement(range(1,n+1),2))
    lookup={pair:j for j,pair in enumerate(pairs)}
    triples=[(i,j,k) for j in range(n+1) for i,k in combinations_with_replacement(range(n+1),2) if i+j+k]
    nvar=4*len(triples)+1
    obs=np.r_[pair_hist(ordered,labels,1.),pair_hist(ordered,labels,ell)]
    if np.min(obs)<-1e-10:
        raise ValueError("negative observed pair intensity")
    ne=2*n+len(obs)
    rhs=np.r_[[integral(w) for w in labels]*2,np.zeros(len(obs))]
    def add(mat,row,col,v):
        mat[0].append(row)
        mat[1].append(col)
        mat[2].append(v)
    eq=([],[],[])
    ub=([],[],[])
    nu=0
    cuts=[]
    if mode!='geometry':
        for a,b,c in ((0,1,2),(0,2,1),(1,2,0)):
            for w in (.35,1.,1/.35):
                for x in (.025,.16,.45,.8,1.):
                    if mode=='fermion':
                        root=np.sqrt((1-w)**2+4*w*x)
                        g=(1+w+root)/2
                        slope=w/root
                    elif mode=='schur':
                        g=np.sqrt(1+w*w+2*w*x)
                        slope=w/g
                    else:
                        raise ValueError(mode)
                    cuts.append((a,b,c,w,slope,g-slope*x))
    for idx,(i,j,k) in enumerate(triples):
        m=4*idx
        if j:
            add(eq,j-1,m,1.)
        for endpoint in (i,k):
            if endpoint:
                add(eq,n+endpoint-1,m,.5)
        for side,(a,b) in enumerate(((i,j),(j,k),(i,k))):
            e=m+1+side
            if a and b:
                offset=len(pairs) if side==2 else 0
                add(eq,2*n+offset+lookup[min(a,b),max(a,b)],e,1. if side==2 else .5)
            add(ub,nu,e,1.)
            add(ub,nu,m,-1.)
            nu+=1
        # With an unobserved vertex at most one p has prescribed marginals.
        # The others can be set to zero and the observed value can be arbitrary in [0,1].
        if i*j*k:
            for a,b,c,w,slope,intercept in cuts:
                for column,value in [(m,-intercept),(m+1+a,1.),(m+1+b,w),(m+1+c,-slope)]:
                    add(ub,nu,column,value)
                nu+=1
    for i,v in enumerate(obs):
        add(eq,2*n+i,nvar-1,-v)
    def sparse(mat,rows):
        rr,cc,vv=mat
        return coo_matrix((vv,(rr,cc)),shape=(rows,nvar)).tocsr()
    eqmat=sparse(eq,ne)
    ubmat=sparse(ub,nu)
    if systems_only:
        return eqmat[:,:-1],ubmat[:,:-1],rhs
    cost=np.zeros(nvar)
    cost[-1]=-1.
    res=linprog(cost,A_ub=ubmat,b_ub=np.zeros(nu),A_eq=eqmat,b_eq=rhs,
                bounds=(0,None),method='highs')
    assert res.success,res.message
    residual=max(np.max(np.abs(eqmat@res.x-rhs)),np.max(ubmat@res.x),-np.min(res.x))
    assert residual<3e-6 and abs(res.fun-rhs@res.eqlin.marginals)<4e-6
    if detailed:
        return res.x[-1], residual, res.eqlin.marginals.copy(), labels, pairs
    return res.x[-1]


if __name__=='__main__':
    for name,obs in [('atomic',atomic_ordered(discrete_pairs())),('binned',BinnedPairs().ordered)]:
        for ell in (1.,1.55,2.):
            edges=np.geomspace(.22,1.75,7)
            print(name,ell,[(m,extension(edges,ell,obs,m)) for m in ('geometry','schur','fermion')],flush=True)


class DualCut:
    """Turn LP multipliers into a continuum inequality independently of solver tolerances.

    All output coefficients and mark boundaries are rational. Each possible
    triple is rechecked using the exact support function of its three overlaps.
    Round sqrt UP to the nearest multiple of 10^-14 (integer arithmetic).
    Any excess is absorbed into all three vertex prices. Their total finite
    intensity is 3*sum I_J; every contributing triangle has an observed vertex.
    """
    def __init__(self, edges, ell, ordered):
        from fractions import Fraction as F
        from math import isqrt
        self.edges=np.asarray(edges)
        self.ell=ell
        scale,residual,y,labels,pairs=extension(edges,ell,ordered,'fermion',True)
        den=10**12
        rat=lambda z:F(round(float(z)*den),den)
        n=len(labels)
        central=[F(0),*map(rat,-y[:n])]
        endpoints=[F(0),*map(rat,-y[n:2*n])]
        short={pair:rat(v) for pair,v in zip(pairs,y[2*n:])}
        long={pair:rat(v) for pair,v in zip(pairs,y[2*n+len(pairs):])}
        def coeff(table,i,k):
            return table.get(tuple(sorted((i,k))),F(0))
        def support(x):
            pos=[v for v in x if v>0]
            neg=[v for v in x if v<0]
            if len(pos)!=2 or not neg:
                return sum(pos,F(0))
            a,b=pos
            l=-neg[0]
            u=min(F(1),max(F(0),((a*b/l)**2-(a-b)**2)/(4*a*b)))
            rad=(a-b)**2+4*a*b*u
            den=10**14
            upper=F(1+isqrt(rad.numerator*den*den//rad.denominator),den)
            return (a+b+upper)/2-l*u
        repair=F(0)
        for i,k in combinations_with_replacement(range(n+1),2):
            for j in range(n+1):
                tri=[coeff(short,i,j)/2,coeff(short,j,k)/2,coeff(long,i,k)]
                excess=support(tri)-central[j]-(endpoints[i]+endpoints[k])/2
                repair=max(repair,excess)
        bounds=[F(str(float(e))) for e in edges]
        # Convention for a mark on an interval boundary is immaterial in the
        # continuum. Use the same IEEE comparisons as histogramming for gridded prices.
        cap=sum(((a**-4-b**-4)/4)*(central[j+1]+endpoints[j+1]+3*repair)
                for j,(a,b) in enumerate(zip(bounds,bounds[1:])))
        assert cap>0
        self.repair=float(repair)
        self.cap=float(cap)
        self.scale=float(scale)
        self.residual=float(residual)
        self.tables=[]
        self.coefficients=[short,long]
        self.rational_cap=cap
        for table in (short,long):
            arr=np.zeros((n+1,n+1))
            for (i,j),v in table.items():
                arr[i,j]=arr[j,i]=float(v)
            self.tables.append(arr)

    def __call__(self,t,u):
        def label(z):
            idx=np.searchsorted(self.edges,z,side='right')
            return np.where(idx<len(self.edges),idx,0)
        ans=0.
        for ell,table in zip((1.,self.ell),self.tables):
            ans+=ell**4*table[label(u/ell),label(t*u/ell)]
        return ans/(2*np.pi*np.where(u>0,u,1.)**6*self.cap)

    def observed(self,ordered):
        labels=list(zip(self.edges,self.edges[1:]))
        return sum(np.array([float(v) for v in table.values()])@pair_hist(ordered,labels,ell)
                   for table,ell in zip(self.coefficients,(1.,self.ell)))/self.cap
