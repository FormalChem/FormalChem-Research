"""Route I and II. Exact diagonal/rounded SOS and tensor Bernstein benchmarks."""
import json
import math
import resource
from collections import defaultdict
from fractions import Fraction as Q
from time import monotonic
import cvxpy as cp
import clarabel
import flint
import numpy as np
import sympy as sp
from finite import build, r5
from lean_probe import HERE

def homogeneous(p):
    groups=defaultdict(dict)
    for (i,j),w in p.terms():
        groups[int(i+j)][int(i)]=int(w)
    return [(d,min(g),[g.get(i,0) for i in range(min(g),max(g)+1)]) for d,g in sorted(groups.items())]

def rounded_sos(p):
    # After U=X^2,V=Y^2 take Gram basis X^i Y^(d-i). Transfer a common
    # fraction of the interior diagonal to the (i-1,i+1) pair in each slice.
    # Normalize by diag(sqrt(c_i)) only during proposal generation.
    chunks=homogeneous(p)
    constraints=[]
    lam=[]
    for d,i,c in chunks:
        if len(c)<3 or min(c)<=0:
            lam.append(None)
            continue
        a=cp.Variable()
        n=len(c)
        t=np.diag([0]+[-1]*(n-2)+[0]).astype(float)
        for j in range(1,n-1):
            t[j-1,j+1]=t[j+1,j-1]=c[j]/(2*math.sqrt(c[j-1]*c[j+1]))
        constraints.extend([a>=0, np.eye(n)+a*t >> 1.e-3*np.eye(n)])
        lam.append(a)
    program=cp.Problem(cp.Maximize(sum(a for a in lam if a is not None)),constraints)
    program.solve(solver='CLARABEL',max_iter=100)
    if program.status not in ('optimal','optimal_inaccurate'):
        raise ArithmeticError(program.status)
    enc=[]
    signs=[]
    nterms=0
    pairs=0
    for (d,i,c),a in zip(chunks,lam):
        f=Q(0) if a is None else Q(math.floor(1024*float(a.value)),1024)
        if not 0<=f<=1:
            raise ArithmeticError('outside [0,1]')
        m=len(c)
        diag=[Q(w) if j in (0,m-1) else (1-f)*w for j,w in enumerate(c)]
        off=[f*w/2 for w in c[1:-1]]
        # Check each anti-diagonal exactly. Permuting even/odd indices yields
        # two tridiagonal blocks, hence rational LDL without any square root.
        for j,w in enumerate(c):
            if w!=diag[j]+(2*off[j-1] if 0<j<m-1 else 0):
                raise ArithmeticError('mismatch')
            pivot=diag[j]
            if j>=2 and off[j-2]:
                pivot-=off[j-2]**2/diag[j-2]
            if pivot<0 or (pivot==0 and w!=0):
                raise ArithmeticError('failed rounding')
            diag[j]=pivot
            signs.append(pivot>0)
            nterms+=int(pivot>0)
        pairs+=sum(bool(v) for v in off)
        if f:enc.append([d,i,f.numerator,f.denominator])
    return dict(solver=program.status,weighted_squares=nterms,nonzero_offdiag=pairs,
                blocks=len(chunks),dyadic_transfers=enc)

def donors():
    U,V=sp.symbols('U V')
    out=[]
    for data in r5.circuit_data():
        r,s=map(Q,data['pair_bounds'])
        a,c=map(Q,data['allocated'])
        A,C=a/r,c/s
        D=C-Q(1,4)/A
        lhs=A*U**2-U*V+C*V**2
        rhs=A*(U-V/(2*A))**2+D*V**2
        if D<0 or sp.expand(lhs-rhs)!=0:raise ArithmeticError('donor')
        # Homogeneous two-variable form on U+V=1. The tight double root
        # would remain in the interior of every dyadic partition.
        leaves=[]
        def subdivide(l,h):
            def form(t):return A*t*t-t*(1-t)+C*(1-t)**2
            b=[form(l),2*form((l+h)/2)-(form(l)+form(h))/2,form(h)]
            if min(b)>=0:
                leaves.append([str(l),str(h),list(map(str,b))])
                return
            mid=(1+2*C)/(2*(A+C+1)) if D==0 else (l+h)/2
            if not l<mid<h:raise ArithmeticError('split')
            subdivide(l,mid)
            subdivide(mid,h)
        subdivide(Q(0),Q(1))
        out.append(dict(data,ldl=list(map(str,(A,-Q(1,2)/A,D))),leaves=leaves))
    return out

def bench():
    tic=monotonic()
    audit=r5.audit()
    d=donors()
    rows=[]
    proposals={}
    for n in (1,2,3,4,5,8,10,16):
        start=monotonic()
        orders=[]
        for name,f in build(n):
            # Exact compactification U=t/(1-t), V=w/(1-w). The tensor
            # Bernstein coefficients after clearing denominators are
            # c_ij / (binom(dx,i)*binom(dy,j)); only signs matter.
            count=sum(z<0 for z in f.coeffs())
            q=list(map(int,f.degrees()))
            orders.append(dict(name=name,degree=q,nonzero=len(f),negative=count,
                bernstein_slots=(q[0]+1)*(q[1]+1),initial_box_certified=count==0))
            if n==1:
                proposals[name]=rounded_sos(f)
        row=dict(n=n,records=orders,nonzero=sum(r['nonzero'] for r in orders),
                 dense_slots=sum(r['bernstein_slots'] for r in orders),
                 wall_s=round(monotonic()-start,3))
        print(n,row['nonzero'],row['dense_slots'],row['wall_s'],flush=True)
        rows.append(row)
    blob=json.dumps(dict(rounded=proposals,donors=d),separators=(',',':'))+'\n'
    (HERE/'rational_certificate.json').write_text(blob)
    result=dict(versions=dict(cvxpy=cp.__version__,clarabel=clarabel.__version__,
             sympy=sp.__version__,flint=flint.__version__),audit=audit,orders=rows,
             rounded_SOS_n1={key:sum(r[key] for r in proposals.values())
                    for key in ('weighted_squares','nonzero_offdiag','blocks')},
             donor_leaves=sum(len(t['leaves']) for t in d),certificate_bytes=len(blob.encode()),
             elapsed_s=round(monotonic()-tic,3),max_rss_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    (HERE/'rational.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':
    bench()
