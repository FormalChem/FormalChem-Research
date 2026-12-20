"""Compact sum of Hylleraas polynomials with several rational exponents."""
from core_fit import *

def fit_groups(config):
    ctx.prec=256
    z=-Q(72799134,10**7)
    basis=[(a,(i,j,k)) for a,d in config for i,j,k in product(range(d+1),repeat=3)
           if i+j+k<=d and j%2==0]
    R=[]
    for a,t in basis:
        p={t:Q(1)}
        R.append(hy.add(weak(p,a),hy.scale(hy.mul(hy.D,p),-z)))
    n=len(R)
    M=arb_mat(n,n)
    for i in range(n):
        for j in range(i+1):
            a=(basis[i][0]+basis[j][0])/2
            M[i,j]=M[j,i]=sum(hy.ball(c)*mono2(t,a) for t,c in hy.mul(R[i],R[j]).items())
    y=M.solve(arb_mat([[int(t==(0,0,0))] for a,t in basis]))
    den=sum(y[i,0] for i,(a,t) in enumerate(basis) if t==(0,0,0))
    p=defaultdict(dict)
    for i,(a,t) in enumerate(basis):
        p[a][t]=Q(int((y[i,0]/den*10**22).mid().floor().unique_fmpz()),10**22)
    return dict(p)

def metrics(p):
    v={a:hy.mul(hy.D,x) for a,x in p.items()}
    h={a:weak(x,a) for a,x in p.items()}
    def bilinear(P,R):
        return sum(hy.integrate(hy.mul(x,y),(a+b)/2) for a,x in P.items() for b,y in R.items())
    N=bilinear(p,v);E=bilinear(p,h)/N
    r={a:hy.add(h[a],hy.scale(v[a],-E)) for a in p}
    vs=sum(hy.combine(hy.square_terms(hy.mul(x,y),(a+b)/2)) for a,x in r.items() for b,y in r.items())
    var=hy.enclosure(vs/hy.ball(N),20)[1]
    def moment(n):
        w={(i,n-i,0):Q(comb(n,i),2**n) for i in range(0,n+1) if (n-i)%2==0}
        return bilinear(p,{a:hy.mul(x,w) for a,x in v.items()})/N
    return E,var,N,moment(2),moment(4)

CONFIG=[(Q(11,4),6),(Q(4),5),(Q(8),3),(Q(20),2),(Q(55),2)]
if __name__=='__main__':
    for config in (CONFIG,[(Q(5,2),7),(Q(7,2),6),(Q(5),4),(Q(10),3),(Q(24),3),(Q(70),2)]):
        p=fit_groups(config)
        print(sum(map(len,p.values())),list(map(float,metrics(p))),flush=True)
