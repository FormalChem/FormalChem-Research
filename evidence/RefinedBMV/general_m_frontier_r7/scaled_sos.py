"""Equilibrate each Cholesky monomial square and recover the rational affine Gram."""
from cholesky_sos import *
from fractions import Fraction as Q
from math import isqrt,lcm
from scipy.linalg import qr

@cache
def layout(keys):
    gs=grouping(keys)
    cols=[];support=[]
    for g in gs:
        for i,j in combinations_with_replacement(range(len(g)),2):
            cc=Counter()
            for u,a in g[i].items():
                for v,b in g[j].items():cc[tuple(x+y for x,y in zip(u,v))]+=a*b*(1+(i!=j))
            cols.append(cc)
            support.append((g[i],g[j]))
    eqs=sorted(set(keys)|{k for c in cols for k in c})
    return gs,support,eqs,np.array([[c.get(k,0) for c in cols] for k in eqs])

def positive(target,do_exact=False):
    p={exp:v for exp,row in cells().items() if (v:=sum(c*target[w] for w,c in row.items()))}
    if not p:return {},'zero'
    gs,support,eqs,A=layout(tuple(sorted(p)))
    def weight(f):
        return max(float(p.get(tuple(2*x for x in u),0)) for u in f)
    scales=np.array([max(weight(f)*weight(h),1.e-300)**.5 for f,h in support])
    rows=np.c_[A*scales, np.array([float(p.get(k,0)) for k in eqs])]
    pt,du,info=solve(list(map(len,gs)),rows,130,tolerance=1e-10)
    if not do_exact or info['scaled_minimum_eigenvalue']<1e-8:return None,info
    # All coefficients small integers. Compute the pivot inverse once, then
    # correct the rounded solution by integer elimination with fixed columns.
    from polynomial_gram import rational_affine
    key=tuple(sorted(p))
    if key not in SOLVER:
        _,r,col=qr(A.astype(float),pivoting=True,mode='economic')
        rank=sum(abs(r.diagonal())>1e-8)
        main=col[:rank]
        _,_,row=qr(A[:,main].T.astype(float),pivoting=True,mode='economic')
        ind=row[:rank]
        T=A[np.ix_(ind,main)]
        # Use exact fraction-free Gauss Jordan on the small integer subsystem.
        augmented=[list(map(int,line))+[int(i==j) for j in range(rank)] for i,line in enumerate(T)]
        for i in range(rank):
            pivot=next(j for j in range(i,rank) if augmented[j][i])
            augmented[i],augmented[pivot]=augmented[pivot],augmented[i]
            v=Q(augmented[i][i]);augmented[i]=[x/v for x in augmented[i]]
            for j in range(rank):
                if j!=i and (z:=augmented[j][i]):
                    augmented[j]=[a-z*b for a,b in zip(augmented[j],augmented[i])]
        SOLVER[key]=(ind,main,[[(j,v) for j,v in enumerate(line[rank:]) if v] for line in augmented])
    ind,main,inv=SOLVER[key]
    for bits in (15,28,42,70,100):
        z=[Q.from_float(float(x*s)).limit_denominator(1<<bits) for x,s in zip(pt,scales)]
        diff=[p.get(eqs[i],0)-sum(int(A[i,j])*z[j] for j in np.flatnonzero(A[i])) for i in ind]
        for i,ls in zip(main,inv):
            z[i]+=sum(c*diff[j] for j,c in ls)
        if any(sum(int(A[i,j])*z[j] for j in np.flatnonzero(A[i]))!=p.get(k,0) for i,k in enumerate(eqs)):raise ArithmeticError('affine')
        idx=0;blocks=[]
        for group in gs:
            b=[[0]*len(group) for f in group]
            for i,j in combinations_with_replacement(range(len(b)),2):
                b[i][j]=b[j][i]=z[idx];idx+=1
            if not ldl(b):break
            blocks.append(dict(features=[[[*u,v] for u,v in f.items()] for f in group],upper=[str(b[i][j]) for i,j in combinations_with_replacement(range(len(b)),2)]))
        else:return blocks,info
    return None,info
SOLVER={}
if __name__=='__main__':
    for n in (6,7,8):
        for k in [2,6,13,20,5*n]:
            t=F(1,4);w={a:sum(v*t**j for j,v in enumerate(p)) for a,p in polys(5,n,k).items()}
            print(n,k,positive(w)[1],flush=True)
