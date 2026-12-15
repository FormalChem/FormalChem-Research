"""Confluent exponential-polynomial certificate after scaling the disappearing level."""
from collections import defaultdict
from functools import cache
from itertools import permutations
from math import factorial,comb
from finite_prefix import border_terms,emission
from face_newton import add,mul,scale

def verify(mult=1):
    # t=alpha/4. Polynomial encoding 128*exponential rate + ordinary t degree.
    @cache
    def W(s):
        k,j=s.count(1),s.count(2)
        if k*j==0:
            r=k+j
            poly={128*(4 if j else 0)+3:6*4**3//factorial(r-1)}
        else:
            poly={}
            for d in range(k):
                power=3-j-d
                poly[power]=(-1)**j*comb(j+d-1,d)*4**power*(6//factorial(k-d-1))
            for d in range(j):
                power=3-k-d
                poly[4*128+power]=(-1)**d*comb(k+d-1,d)*4**power*(6//factorial(j-d-1))
        if len(s)==k+j:poly=add(poly,{j*128+3:-4**3})
        return poly
    @cache
    def weights(s):
        return mul(W(s[0]),weights(s[1:])) if s else {0:1}
    ps={}
    for (p,s),f in border_terms().items():
        ps[p]=add(ps.get(p,{}),scale(weights(s),f))
    for p in ps:
        b,c=4-p[1],4-p[2]
        ps[p]=scale(ps[p],mult**c,2*(b+c)*128+c)
    rows=[]
    for pi in permutations(range(3)):
        coeffs={}
        for p,f in ps.items():
            for key,w in emission(p,pi).items():coeffs[key]=add(coeffs.get(key,{}),scale(f,w))
        for key,f in coeffs.items():
            pivots=[]
            least=0
            factors=[]
            while f:
                r=min(f)//128
                pivots.append(sum(v for i,v in f.items() if i%128==0));factors.append(r)
                new=defaultdict(int)
                for i,v in f.items():
                    rr,d=divmod(i,128);new[i]+=(rr-r)*v
                    if d:new[i-1]+=d*v
                f={i:v for i,v in new.items() if v}
            rows.append((pi,key,pivots,factors))
    return rows
if __name__=='__main__':
    import sys
    for m in map(int,sys.argv[1:]):
        rows=verify(m)
        print(m,len(rows),sum(any(s<0 for s in p) for _,_,p,_ in rows),max(len(p) for _,_,p,_ in rows),
              max(next(i for i,s in enumerate(p) if s>0) for _,_,p,_ in rows),flush=True)
