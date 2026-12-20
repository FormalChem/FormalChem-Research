"""Two-rate Newton positivity for signed quintic occupation weights, using exact integers."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial, gcd, prod
from pathlib import Path
import json
from quintic import SLOTS,walks

HERE=Path(__file__).resolve().parent
EDGES=((0,1),(0,2),(1,2))
GAPS=((5,0),(5,5),(0,5))
LEVEL=((0,0),(1,0),(1,1))

def rows():
    out=defaultdict(Counter)
    for (slot,ds,edges,t),m in walks().items():
        if slot not in SLOTS:
            continue
        for k in product(*(range(d+1) for d in ds)):
            out[k][slot]+=(-1)**t*m*prod(comb(d,i)*2**(d-i) for d,i in zip(ds,k))
    return {k:tuple(r[s] for s in SLOTS) for k,r in sorted(out.items())}

@cache
def terms(slot):
    terms=[]
    for i,count in enumerate(slot):
        if not count:
            continue
        others=[j for j,c in enumerate(slot) if c and j!=i]
        for ks in product(range(count),repeat=len(others)):
            d=count-1-sum(ks)
            if d<0:
                continue
            den=[0]*3
            sign=1
            for j,k in zip(others,ks):
                b=slot[j]+k
                den[EDGES.index(tuple(sorted((i,j))))]=b
                sign*=(-1)**(k+(i<j)*b)*comb(b-1,k)
            a,b=LEVEL[i]
            terms.append(((5*a,5*b,5*a*(4-d)-5*den[2],5*b*(4-d)),tuple(den),d,sign))
    terms.append(((5-slot[0],slot[2],0,0),(0,0,0),4,-1))
    return terms

@cache
def gap_product(p):
    out=Counter()
    for i,j,k in product(*(range(v+1) for v in p)):
        coeff=prod(comb(v,l)*(-1)**(v-l) for v,l in zip(p,(i,j,k)))
        out[5*(i+j),5*(j+k)]+=coeff
    return out

def source(row):
    # For each affine rate/offset pair store coefficients in binom(n+4,d).
    acc=defaultdict(lambda:[0]*5)
    active=[(s,c) for s,c in zip(SLOTS,row) if c]
    common=tuple(max(den[j] for s,c in active for _,den,_,_ in terms(s)) for j in range(3))
    for s,c in active:
        for (i,j,p,q),den,d,v in terms(s):
            for (a,b),w in gap_product(tuple(t-k for t,k in zip(common,den))).items():
                acc[i,j,p+a,q+b][d]+=v*w*c
    return {k:v for k,v in acc.items() if any(v)},common

def pivots(entries,axis,affine=False):
    items=entries.copy()
    for key in axis:
        yield sum(items.values())
        items.pop(key,None)
        for other in items:
            items[other]*=other-key

def matrix(source,n):
    table=defaultdict(Counter)
    for (i,j,p,q),v in source.items():
        table[i*n+p][j*n+q]+=sum(a*comb(n+4,d) for d,a in enumerate(v))
    filtered={i:{j:c for j,c in r.items() if c} for i,r in table.items() if any(r.values())}
    ax=sorted(filtered)
    ay=sorted({j for row in filtered.values() for j in row})
    right={i:list(pivots(v,ay)) for i,v in filtered.items()}
    return [[p for p in pivots({i:r[l] for i,r in right.items()},ax)] for l in range(len(ay))]

def finite(source,n):
    arr=matrix(source,n)
    vals=[v for row in arr for v in row]
    return (min(vals,default=0),sum(v>0 for v in vals),sum(v<0 for v in vals))

def uniform(source,N):
    # Signed Kronecker packing of the coefficient polynomials in M=n-N.
    ax=sorted({(i,p) for i,j,p,q in source})
    ay=sorted({(j,q) for i,j,p,q in source})
    for aa in (ax,ay):
        assert all((a*N+b)<(c*N+d) for (a,b),(c,d) in zip(aa,aa[1:]))
    # Scale source polynomials by 24, hence each has integer coefficients.
    height=24*sum(sum(abs(c)*comb(N+5,d) for d,c in enumerate(v)) for v in source.values())
    for aa in (ax,ay):
        rates=[a*(N+1)+b for a,b in aa]
        height*=max(1,max(rates)-min(rates))**(len(aa)-1)
    bits=height.bit_length()+3
    base=1<<bits
    n=base+N
    choose=[24*comb(n+4,d) for d in range(5)]
    table=defaultdict(dict)
    for (i,j,p,q),v in source.items():
        table[i*n+p][j*n+q]=sum(a*b for a,b in zip(v,choose))
    xx=[a*n+b for a,b in ax]
    yy=[a*n+b for a,b in ay]
    across={i:list(pivots(r,yy)) for i,r in table.items()}
    pos=neg=zero=0
    first=None
    for l in range(len(yy)):
        for k,v in enumerate(pivots({i:rr[l] for i,rr in across.items()},xx)):
            for d in range(5+l+k):
                c=((v+base//2)&(base-1))-base//2
                v=(v-c)>>bits
                pos+=c>0
                zero+=c==0
                neg+=c<0
                if c<0 and first is None:
                    first=[k,l,d,str(c)]
            assert v==0
    return dict(N=N,shape=[len(xx),len(yy)],positive=pos,negative=neg,zero=zero,first_negative=first)

if __name__=='__main__':
    from argparse import ArgumentParser
    ap=ArgumentParser()
    ap.add_argument('--uniform',action='store_true')
    opts=ap.parse_args()
    for label,row in rows().items():
        if min(row)>=0:
            continue
        co,common=source(row)
        signs=[finite(co,n) for n in range(1,41)]
        rec=dict(label=label,row=row,den=common,finite_negative=[v[2] for v in signs],
                 positive_counts=[v[1] for v in signs])
        if opts.uniform and all(v[0]>=0 for v in signs):
            rec['uniform']=uniform(co,41)
        print(json.dumps(rec,separators=(',',':')),flush=True)
