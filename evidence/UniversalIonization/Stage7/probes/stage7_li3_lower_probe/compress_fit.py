"""Optional proposal search. No floating point solution is trusted by the replay."""
from density import Q, arb_mat, ctx, product, hy, weak, mono2, metrics, defaultdict


def sparse(config, stops=(60,55,50,45,40,35,30,25,22)):
    # For a Gram matrix G of (H-shift) and origin evaluation b, maximize
    # b^T G^-1 b. Deleting column i reduces this by (G^-1 b)_i^2 / (G^-1)_ii.
    # Rank-one downdates of midpoints are used only to choose coefficients.
    ctx.prec=256
    z=-Q(72799134,10**7)
    basis=[(Q(a), (i,j,k)) for a,d in config for i,j,k in product(range(d+1),repeat=3)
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
    G=M.inv().mid()
    active=list(range(n))
    b=arb_mat([[int(t==(0,0,0))] for a,t in basis])
    while True:
        y=G*b
        if len(active) in stops:
            den=(b.transpose()*y)[0,0]
            P=defaultdict(dict)
            for i in active:
                a,t=basis[i]
                P[a][t]=Q(int((y[i,0]/den*10**14).mid().floor().unique_fmpz()),10**14)
            yield dict(P)
        if len(active)<=min(stops):return
        j=min(active,key=lambda i:float(y[i,0]**2/G[i,i]))
        v=arb_mat([[G[i,j]] for i in range(n)])
        G=(G-(v/G[j,j])*v.transpose()).mid()
        active.remove(j)


if __name__=='__main__':
    for config in [[(Q(5,2),6),(6,6),(20,6)],[(Q(5,2),7),(6,6),(20,5)],
                   [(Q(5,2),7),(7,7),(30,5)], [(Q(8,3),7),(7,6),(23,5)]]:
        print(config,flush=True)
        for P in sparse(config):
            E,v,N,m2,m4=metrics(P)
            print(sum(map(len,P.values())),float(E),float(v),float(m2),flush=True)
