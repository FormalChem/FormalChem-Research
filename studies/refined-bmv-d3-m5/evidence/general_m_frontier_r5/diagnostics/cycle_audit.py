"""Verify all complex Hermitian cycle multiplicities and a confluent transfer independently."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,permutations,product
from math import factorial,prod

EDGES=((0,1),(0,2),(1,2))

def cycles():
    # Independent variables are the three real diagonals and both oriented
    # copies of each complex edge. Conjugate copies remain distinct symbols.
    def b(i,j):return (i,j)
    def key(ids,monomial):return tuple(sorted(ids)),tuple(sorted(monomial))
    observed=Counter()
    for ids in product(range(3),repeat=4):
        observed[key(ids,tuple(zip(ids,ids[1:]+ids[:1])))]+=1
    expected=Counter()
    for i in range(3):expected[key([i]*4,[b(i,i)]*4)]+=1
    p=lambda i,j:[(i,j),(j,i)]
    for i,j in EDGES:
        for k,l in ((i,j),(j,i)):
            expected[key((k,k,k,l),[b(k,k)]*2+p(k,l))]+=4
        expected[key((i,i,j,j),[b(i,i),b(j,j)]+p(i,j))]+=4
        expected[key((i,i,j,j),p(i,j)*2)]+=2
    for i in range(3):
        j,k=[a for a in range(3) if a!=i]
        s=(i,i,j,k)
        expected[key(s,p(i,j)+p(i,k))]+=4
        for order in ((0,1,2),(0,2,1)):
            expected[key(s,[b(i,i)]+list(zip(order,order[1:]+order[:1])))]+=4
    assert observed==expected and sum(expected.values())==81
    return len(expected)

def det(matrix):
    n=len(matrix)
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2))*
               prod(matrix[i][p[i]] for i in range(n)) for p in permutations(range(n)))

def plane_charts():
    import continuum_plane as cp
    # Rational assignments to the four algebraically independent formal variables
    # verify the complete assembled chart values against a separate determinant.
    # The Cauchy/Newton positivity proof itself operates symbolically at all points.
    u,v,X,Y=Q(2,3),Q(3,4),Q(5,3),Q(7,4)
    logits=(0,4*u,4*(u+v));exps=(1,X**4,(X*Y)**4)
    def w(s):
        s=sorted(s)
        entries=[Q(exps[i]) for i in s]
        for d in range(1,4):
            entries=[(entries[j+1]-entries[j])/(logits[s[j+d]]-logits[s[j]]) if s[j+d]!=s[j]
                else Q(exps[s[j]],factorial(d)) for j in range(4-d)]
        return 6*entries[0]-X**(4-s.count(0))*Y**s.count(2)
    g=[u*X**2,(u+v)*(X*Y)**2,v*(X*Y)**2]
    D=64*(u*v*(u+v))**3
    polys=cp.raw()
    assignments={}
    pu=[u**d for d in range(32)];pv=[v**d for d in range(32)]
    px=[X**d for d in range(31)];py=[Y**d for d in range(31)]
    for p,values in polys.items():
        z=0
        for r,c in values.items():
            if r not in assignments:
                i,j,d,e=cp.decode(r);assignments[r]=px[i]*py[j]*pu[d]*pv[e]
            z+=c*assignments[r]
        polys[p]=z
    vec=[w([i,i,*[j for j in range(3) if i!=j]]) for i in range(3)]
    for p in permutations((Q(1),Q(2),Q(3))):
        M=[[0]*3 for _ in p];c=0
        for e,(i,j) in enumerate(EDGES):
            h=w((i,i,j,j))/2;M[i][j]=M[j][i]=h*p[e]
            M[i][i]+=w((i,i,i,j))*p[e];M[j][j]+=w((i,j,j,j))*p[e]
            c+=h*p[e]**2+vec[3-i-j]*p[(e+1)%3]*p[(e+2)%3]
        border=[row+[vec[i]] for i,row in enumerate(M)]+[[prod(p)*s for s in vec]+[c]]
        predicted=sum(z*prod((p[i]*g[i])**k[i] for i in range(3)) for k,z in polys.items())
        assert predicted==16*det(border)*D**4*prod(g)**4
    return {'four_cycle_terms':81,'distinct_oriented_monomials':cycles(),'bordered_determinants':6}
