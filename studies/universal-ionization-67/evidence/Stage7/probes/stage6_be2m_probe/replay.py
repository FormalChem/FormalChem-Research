"""Read-only arithmetic replay of stored radial thresholds and the Schur counterexample."""
import json
from pathlib import Path
import numpy as np
import schur,weighted,powers
from gmpy2 import mpq as Q
from flint import ctx
from ci import replay
from sdp import primitives
from weighted import bd
from functools import lru_cache
from math import prod

def radial(row,U):
    ctx.prec=160
    # Reconstruct all Laplace data with rational nodes and no optimizer.
    z=row['coefficients_micro']
    n=len(z)//2
    co=[];C=Q(0)
    for i in range(n):
        a,b=4*Q(i,n)**2,4*Q(i+1,n)**2
        m,u=Q(z[i],10**6),Q(z[n+i],10**6)
        x=(a*a+a*b+b*b)/3
        w=bd.lower(2*bd.A(b-a)*(-bd.A(u)).exp()/bd.arb.pi().sqrt())
        assert w>0 and m>=0 and u>=0
        C+=w*(1+u)*m*m/2
        co.append((x,w*(1+u)*m,Q(0),-w*(1+u)/2,-w))
    assert C==Q(row['constant'])
    p=Q(str(row['power']))
    b,d=Q(row['beta']),Q(row['d'])
    lam=Q(row.get('lambda_gradF','0'))
    D=d-3*lam*lam
    g=weighted.gram() if p==2 else powers.gram()
    assert g==row['gram']
    G=4-Q(g['gamma'])-p*lam/2
    edge=row['tail_start']
    assert edge==16 and p*D*edge>(p-1)*G
    tail=-Q(1,4)+(D*4**int(2*p)-G*4**int(2*p-2)-p*(p-1)/4*Q(4)**int(2*p-4))/b+sum(c+h/5 for x,a,f,c,h in co)
    assert tail==Q(row['tail_floor'])
    mesh=bd.cells(co,row['subdivisions'],edge,Q(0))
    values=[]
    assert [item[:2] for item in row['sturm']]==[[0,0],[0,1],[0,2],[1,0]]
    for l,j,v,c in row['sturm']:
        t=Q(v)
        assert t<tail
        actual=weighted.inertia(mesh,b,d,l,t,row['jensen']) if p==2 else powers.inertia(mesh,b,D,G,l,t)
        assert c==actual<=j
        values.extend([t]*(2 if l==0 and j<2 else 6))
    residual=b*(sum(sorted(values)[:6])-C+D-U)
    assert residual==Q(row['weighted_residual'])>0
    print('radial',p,'residual',residual,'deficit',d,flush=True)

def projections(W,U):
    S0,H0,G0,labels0=primitives()
    S,H,R=schur.radial()
    labels=schur.labels
    assert [list(l) for l in labels]==W['labels'] and [list(l) for l in schur.shells]==W['shells']
    assert labels[:9]==labels0
    N=len(labels)
    S=np.array([S[i] for i,_ in labels],object)
    HH=np.array([[H[i,j] if x==y else Q(0) for i,x in labels] for j,y in labels],object)
    G=np.full((N,)*4,Q(0),object)
    @lru_cache(None)
    def v(i,j,k,l,m):
        a,b=sorted([sorted([i,j]),sorted([k,l])])
        return R(*a,*b,m)
    for i,(a,x) in enumerate(labels):
        for j,(b,y) in enumerate(labels):
            for k,(c,z) in enumerate(labels):
                for l,(d,t) in enumerate(labels):
                    q=Q(0)
                    if x==y and z==t:q+=v(a,b,c,d,0)
                    if x*y*z*t:q+=Q(3*((x==z and y==t)+(x==t and y==z))-2*(x==y and z==t),25)*v(a,b,c,d,2)
                    if not x*y and not z*t and x+y==z+t and x+y:q+=v(a,b,c,d,1)/3
                    G[i,j,k,l]=q
    assert np.array_equal(G[:9,:9,:9,:9],G0) and np.array_equal(S[:9],S0) and np.array_equal(HH[:9,:9],H0)
    def det(d):return tuple(sorted(t//2+(t%2)*N for t in d))
    def sign(d):return (-1)**sum(1 for j,x in enumerate(d) for y in d[:j] if y%2>x%2)
    p=W['p']
    assert max(p)<18 and all(max(d)>=18 for d,c in W['q'])
    cs={det(d):sign(d)*Q(c) for d,c in W['q']}
    A,B,n,C,s=map(Q,[W['moments'][k] for k in ['P_energy','PHQ','Q_norm_sq','Q_energy_form','Schur_lower']])
    norm=lambda d:prod(S[j%N] for j in d)
    assert sum(c*c*norm(d) for d,c in cs.items())==n*norm(det(p))
    eq=replay(S,HH,G,cs)
    cs[det(p)]=sign(p)
    eall=replay(S,HH,G,cs)
    assert replay(S,HH,G,{det(p):Q(1)})==A
    assert eq*n==C and eall*(1+n)==A+2*B+C and C>U*n and s==B*B/(C-U*n)>Q(1,4)
    print('exact Stage 5 tensor and Rayleigh match',N,len(cs),'Schur >=',float(s),flush=True)

if __name__=='__main__':
    doc=json.loads(Path(__file__).with_name('results.json').read_text())
    U=Q(doc['threshold_upper']['rational'])
    for k in ['quadratic','power_three_halves']:radial(doc['route2'][k],U)
    projections(doc['route3']['witness'],U)
