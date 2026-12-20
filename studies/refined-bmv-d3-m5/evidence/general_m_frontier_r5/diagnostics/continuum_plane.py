"""Cleared two-gap exponential polynomial for each full-Schur chart coefficient."""
from collections import defaultdict
from functools import cache
from itertools import permutations,product
from math import comb,factorial
from finite_prefix import border_terms,emission

# Four coordinates of a monomial are (rate_u,rate_v,degree_u,degree_v).
# All products in this module have each coordinate below 64.
def encode(i,j,d,e):return (((i*64+j)*64+d)*64+e)
def decode(r):return (r//64**3,(r//64**2)%64,(r//64)%64,r%64)

def add_shift(acc,p,scale=1,shift=0):
    for k,v in p.items():acc[k+shift]+=scale*v
def multiply(a,b):
    out=defaultdict(int)
    for k,v in a.items():add_shift(out,b,v,k)
    return {k:v for k,v in out.items() if v}
def powers(u,v,s):
    return {encode(0,0,u+i,v+s-i):comb(s,i) for i in range(s+1)}
@cache
def weight(slot):
    # 4^3[u v(u+v)]^3 W. Common spectral nodes are 0,4u,4u+4v.
    m=tuple(slot.count(i) for i in range(3))
    out=defaultdict(int)
    for i in set(slot):
        other=[j for j in set(slot) if i!=j]
        for orders in product(range(m[i]),repeat=len(other)):
            rem=m[i]-1-sum(orders)
            if rem<0: continue
            z=[3,3,3]
            c=6//factorial(rem)
            denom=0
            for j,r in zip(other,orders):
                pair=tuple(sorted((i,j)))
                edge={(0,1):0,(1,2):1,(0,2):2}[pair]
                k=m[j]+r;z[edge]-=k;denom+=k
                c*=(-1)**(r+(k if i<j else 0))*comb(m[j]+r-1,r)
            add_shift(out,powers(*z),c*4**(3-denom),encode(4*int(i>=1),4*int(i==2),0,0))
    add_shift(out,powers(3,3,3),-4**3,encode(m[1]+m[2],m[2],0,0))
    return {k:v for k,v in out.items() if v}

def raw():
    pol=defaultdict(lambda:defaultdict(int))
    @cache
    def pair(pair):return multiply(weight(pair[0]),weight(pair[1]))
    for (p,s),f in border_terms().items():
        v=multiply(pair(s[:2]),pair(s[2:]))
        add_shift(pol[p],v,f)
    for p in pol:
        g=tuple(4-z for z in p)
        z=multiply(pol[p],powers(g[0],g[2],g[1]))
        shift=encode(2*sum(g),2*(g[1]+g[2]),0,0)
        pol[p]={k+shift:v for k,v in z.items() if v}
    return pol

def plane_rows():
    pol=raw()
    seen=set()
    for pi in permutations(range(3)):
        rows=defaultdict(dict)
        for p,v in pol.items():
            for key,f in emission(p,pi).items():rows[key][p]=f
        for key,co in rows.items():
            ident=tuple(sorted(co.items()))
            if ident in seen:continue
            seen.add(ident)
            out=defaultdict(int)
            for p,f in co.items():add_shift(out,pol[p],f)
            yield pi,key,{decode(k):v for k,v in out.items() if v}

if __name__=='__main__':
    import sys
    for pi,key,f in plane_rows():
        print(pi,key,len(f),[(min(k[d] for k in f),max(k[d] for k in f)) for d in range(4)],flush=True)
        if 'first' in sys.argv:break

def reduce_factors(f):
    shifts=tuple(map(min,zip(*f)))
    groups=defaultdict(dict)
    for k,c in f.items():
        i,j,d,e=[z-s for z,s in zip(k,shifts)]
        groups[i,j,d+e][d]=c
    def divide(v):
        a=v.copy();out={}
        for d in range(max(a),0,-1):
            c=a.get(d,0)
            if c:out[d-1]=c;a[d-1]=a.get(d-1,0)-c
        return out if a.get(0,0)==0 else None
    divs=0
    while True:
        q={}
        for (i,j,l),v in groups.items():
            t=divide(v)
            if t is None:break
            q[i,j,l-1]=t
        else:
            groups=q;divs+=1;continue
        break
    return {(i,j,d,l-d):v for (i,j,l),p in groups.items() for d,v in p.items()},shifts,divs

def verify_plane_row(f):
    poly,shifts,den=reduce_factors(f)
    deg=[{},{}]
    for i,j,d,e in poly:
        for a,r,t in ((0,i,d),(1,j,e)):deg[a][r]=max(deg[a].get(r,0),t)
    seq=[[r for r,maxd in sorted(ds.items()) for _ in range(maxd+1)] for ds in deg]
    # Each operator increases the coefficient l1 norm by at most rate span + degree.
    bound=sum(map(abs,poly.values()))
    for ds,s in zip(deg,seq):bound*=(max(ds)+max(ds.values())+1)**len(s)
    bits=8*((bound.bit_length()+8)//8);base=1<<bits
    sign=((1<<(bits*len(seq[1])))-1)//(base-1)*(base//2)
    packed={}
    for j,dd in deg[1].items():
        # Coefficients of prod (D+j-r) truncated above dd.
        q=[1]+[0]*dd
        matrix=[[] for _ in q]
        for r in seq[1]:
            for e,v in enumerate(q):matrix[e].append(v*factorial(e))
            q=[(j-r)*v+(q[e-1] if e else 0) for e,v in enumerate(q)]
            if not any(q):break
        for e,row in enumerate(matrix):
            packed[j,e]=int.from_bytes(b''.join(v.to_bytes(bits//8,'little') for v in row),'little')
    xs={i:[0]*(d+2) for i,d in deg[0].items()}
    for (i,j,d,e),c in poly.items():xs[i][d]+=c*packed[j,e]
    positive=0
    first_joint=None
    last_u_first_v=None
    for idx,r in enumerate(seq[0]):
        v=sum(row[0] for row in xs.values())
        if v<0 or v&sign:
            return dict(passed=False,pivot_u=idx,shift=shifts,den=den,shape=list(map(len,seq)))
        if v:
            j=((v&-v).bit_length()-1)//bits
            if first_joint is None or idx+j<sum(first_joint):first_joint=(idx,j)
            if idx+1==len(seq[0]):last_u_first_v=j
        # All signed digits within (-base/2, base/2).
        positive+=((v+sign-sign//(base//2))&sign).bit_count()
        for i,row in xs.items():
            if i<r:continue
            for d in range(len(row)-1):row[d]=row[d]*(i-r)+(d+1)*row[d+1]
    assert positive>0 and last_u_first_v is not None
    return dict(passed=True,positive=positive,shape=list(map(len,seq)),shift=shifts,den=den,
                first_joint=first_joint,last_u_first_v=last_u_first_v,top_u_rate=max(deg[0])+shifts[0])
