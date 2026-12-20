"""An exact three-star obstruction and an independent full-Schur certificate."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod

def check():
    n=17
    root=(Q(1),Q(11,12),Q(0))
    @cache
    def W(*ids):
        # Direct enumeration, omitting vanishing monomials at the zero root.
        n1=ids.count(0)
        n2=ids.count(1)
        def ways(s,k):
            return comb(s+k-1,k-1) if k else int(s==0)
        mean=sum(ways(n-j,n1)*ways(j,n2)*root[1]**(4*j) for j in range(n+1))
        return mean/comb(n+3,3)-prod(root[i] for i in ids)**n
    failed=[]
    for i,j,k in ((0,1,2),(1,2,0),(2,1,0)):
        # Direction x=0, y=1 in the necessary closed star comparison.
        excess=W(i,j,j,k)**2/W(i,j,j,j)-W(i,j,k,k)
        reserve2=W(j,j,k,k)*W(i,i,k,k)
        assert excess>0 and excess**2>reserve2
        failed.append({'singleton':i,'j':j,'k':k,'star_direction':[0,1],
                       'squared_ratio_lower_integer':int(excess**2/reserve2)})
    edges=((0,1),(0,2),(1,2))
    g=[(root[i]-root[j])*root[i]**(2*n-1) for i,j in edges]
    def det(A):
        return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(len(A)),2))*
                   prod(A[i][p[i]] for i in range(len(A))) for p in permutations(range(len(A))))
    def eval_at(coords,order):
        x,y,z=coords
        p=[Q(0)]*3
        for s,v in zip(order,(x+y+z,y+z,z)):p[s]=v/g[s]
        M=[[Q(0)]*3 for _ in p]
        v=[W(i,i,*[j for j in range(3) if j!=i]) for i in range(3)]
        c=Q(0)
        for e,(i,j) in enumerate(edges):
            h=W(i,i,j,j)/2;k=3-i-j
            M[i][i]+=W(i,i,i,j)*p[e];M[j][j]+=W(i,j,j,j)*p[e]
            M[i][j]=M[j][i]=h*p[e]
            c+=h*p[e]**2+v[k]*p[(e+1)%3]*p[(e+2)%3]
        bordered=[row+[v[i]] for i,row in enumerate(M)]+[[prod(p)*s for s in v]+[c]]
        return det(bordered),c*det(M)
    # Homogeneous polarization recovers ALL fifth-degree monomial coefficients.
    ratios=[]
    for pi in permutations(range(3)):
        values={(i,j,k):eval_at((i,j,k),pi) for i in range(6) for j in range(6-i) for k in range(6-i-j)}
        for i in range(6):
            for j in range(6-i):
                k=5-i-j
                cs=[0,0]
                for u,v,w in product(range(i+1),range(j+1),range(k+1)):
                    f=(-1)**(5-u-v-w)*comb(i,u)*comb(j,v)*comb(k,w)
                    for l in range(2):cs[l]+=f*values[u,v,w][l]
                if cs==[0,0]:continue
                assert cs[0]>0 and cs[1]>0
                ratios.append(cs[0]/cs[1])
    gamma=min(ratios)
    return {'n':n,'fourth_roots':['1','11/12','0'],'one_star_obstructions':failed,
            'full_Schur_strict_relative_margin_lower':str(Q(int(gamma*10**9),10**9)),
            'nonzero_chart_coefficients':len(ratios),'full_E_proved':True}
