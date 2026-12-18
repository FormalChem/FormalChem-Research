"""Restricted rotational 1-RDM moment SDP. PSD and hole constraints valid separately
for any compressed blocks. The reconstruction of p requires an invariant kernel."""
from local import *
import cvxpy as cp
from math import factorial as fac
from fractions import Fraction
from scipy.special import eval_legendre
def triple(l,k,L):
    s=(l+k+L)//2
    if 2*s!=l+k+L or s<max(l,k,L):return Fraction(0)
    return Fraction(fac(s)**2,fac(2*s+1))*np.prod([Fraction(fac(2*s-2*j),fac(s-j)**2) for j in (l,k,L)])
def solve_blocks(f,N,n,L,holes):
    r,m,a,_=nodes(f,N,n)
    I=m@a
    # Uniform rescaling of the overall quadrature mass has already occurred in nodes.
    hi=np.maximum(r[:,None],r)
    t=np.minimum(r[:,None],r)/hi
    c=2*np.arange(L+1)+1
    E=np.eye(n)
    g=[cp.Variable((n,n),symmetric=True) for l in c]
    X={(l,k):cp.Variable((n,n),symmetric=True) for l in range(L+1) for k in range(l,L+1)}
    def b(l,k):return X[min(l,k),max(l,k)]
    con=[sum(w*cp.diag(u) for w,u in zip(c,g))==m]
    for l,G in enumerate(g):
        con.extend([G>>0,E-G>>0,cp.sum(b(l,l),axis=1)<=cp.diag(G)])
    # Gram of the complex off-diagonal channel entries, including constant 1.
    for i in range(n):
        for j in range(i,n):
            con.append(cp.bmat([[1.]+[G[i,j] for G in g]]+[[g[l][i,j]]+
                [b(l,k)[i,j] for k in range(L+1)] for l in range(L+1)])>>0)
    co=[0]*(2*L+1)
    for (l,k),v in X.items():
        con.append(v>>0)
        if holes:
            D=cp.diag(cp.diag(g[l])); H=cp.diag(cp.diag(g[k]))
            con.extend([D-v>>0,H-v>>0,E-D-H+v>>0])
        for p in range(abs(l-k),l+k+1,2):
            co[p]+=int(c[l]*c[k]*(1+(l!=k)))*float(triple(l,k,p))*v
    # co[p] is (1/2)integral p(t)P_p(t)dt in the radial quadrature basis.
    con.append(cp.diag(sum((2*l+1)*v for l,v in enumerate(co)))==m*m)
    for z in np.linspace(-1,1,13):
        Y=sum((2*l+1)*eval_legendre(l,z)*v for l,v in enumerate(co))
        con.extend([Y>=0,Y<=np.outer(m,m)])
    if holes:
        for power in (0,1,2,3,6):
            u=(1-r)**power
            for k in (0,1,2,4):
                mass=m@u/(k+1)
                Y=sum((2*p+1)*(fac(k)**2/(fac(k-p)*fac(k+p+1)))**2*co[p] for p in range(min(2*L,k)+1))
                con.append(u@Y@u<=gates.capacity(mass))
    objective=sum(cp.sum(cp.multiply(t**p/(2*hi*I),v)) for p,v in enumerate(co))
    pr=cp.Problem(cp.Maximize(objective),con)
    pr.solve(solver='CLARABEL',max_threads=2,tol_gap_abs=5e-7,tol_gap_rel=5e-7,tol_feas=5e-7)
    return dict(n=n,L=L,multiplicities=c.tolist(),holes=holes,status=pr.status,C=pr.value,
        min_occ=min(np.linalg.eigvalsh(G.value)[0] for G in g),
        max_occ=max(np.linalg.eigvalsh(G.value)[-1] for G in g),
        occupancy=[w*np.trace(G.value) for G,w in zip(g,c)])
if __name__=='__main__':
    out=[]
    for f,N in CASES:
        L=2 if N<8 else (3 if N==8 else 5)
        row=dict(case=f,N=N)
        for holes in (False,True):
            try:
                res=solve_blocks(f,N,9,L,holes)
            except cp.error.SolverError:
                res=dict(status='failed')
            print(f,N,res,flush=True)
            row['QG' if holes else 'base']=res
        out.append(row)
    (ROOT/'restricted.json').write_text(json.dumps(out,allow_nan=False))
