"""Exclude the complete conventional quartic space for the specified Temple
separator, uniformly for every common exponent. Unitary dilation reduces
H to a² T + a V. Write x=a/(1+a); multiplying the Temple pencil by
(1-x)^4 gives a matrix Bernstein polynomial of degree four. Subdivide by
de Casteljau until all coefficient matrices have certified positive LDL pivots.
"""
from verify import *
from flint import arb_mat
def check():
    ms=[(d-j-k,j,k) for d in range(5) for j in range(0,d+1,2) for k in range(d-j+1)]
    p=[{m:Q(1)} for m in ms]
    v=[mul({(2,0,0):1,(0,2,0):-1,(1,0,1):-8},z) for z in p]
    t=[add(image(z,Q(1)),scale(x,-1)) for z,x in zip(p,v)]
    j=[mul(z,D) for z in p]
    def gram(a,b,sq=False):
        def entry(x,y):
            z=mul(x,y)
            return combine(square_terms(z,Q(1))) if sq else ball(integrate(z,Q(1)))
        return arb_mat([[entry(x,y) for y in b] for x in a])
    tv=gram(t,v,True)
    initial=[gram(p,j)*ball(target*beta),gram(p,v)*ball(-(target+beta)/4),
             (gram(v,v,True)-gram(p,t)*ball(target+beta))/6,
             (tv+tv.transpose())/4,gram(t,t,True)]
    def positive(m):
        a=m.tolist()
        for i in range(len(ms)):
            if not a[i][i]>0: return False
            for l in range(i+1,len(ms)):
                factor=a[l][i]/a[i][i]
                for k in range(i+1,l+1):
                    a[l][k]-=factor*a[k][i]
        return True
    leaves=[]
    def split(z,path):
        if all(positive(m) for m in z):
            leaves.append(path)
            return
        assert len(path)<18
        left=[z[0]]; right=[z[-1]]
        for _ in range(4):
            z=[(a+b)/2 for a,b in zip(z,z[1:])]
            left.append(z[0]); right.append(z[-1])
        split(left,path+"0")
        split(right[::-1],path+"1")
    split(initial,"")
    return dict(separator=beta,target=target,dimension=len(ms),positive_definite=True,
                dyadic_paths=leaves,coefficient_matrices=5*len(leaves))
if __name__=='__main__': print(check())
