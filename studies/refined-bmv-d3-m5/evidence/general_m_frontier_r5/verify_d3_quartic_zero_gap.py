#!/usr/bin/env python3
"""Self-contained exact certificate for the d=3 quartic, finite and continuous.

Run with python3 -B. The embedded C++ backend uses only system libgmp.so.10.
All symbolic expressions are regenerated from the four-cycle expansion.
"""
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
from pathlib import Path
from time import monotonic
import json
import os
import resource
import subprocess
import sys
import tempfile


# Exact finite pole expansion and the original-chart pilot.

EDGES = ((0, 1), (0, 2), (1, 2))


ROOT_POWERS = ((0, 0), (1, 0), (1, 1))


ZERO = (0, 0, 0)


@cache
def border():
    mat = [[[] for _ in range(4)] for _ in range(4)]
    def slot(*args):
        return tuple(sorted(args))
    v = [slot(i, 0, 1, 2) for i in range(3)]
    for e, (i, j) in enumerate(EDGES):
        p = tuple(int(a == e) for a in range(3))
        h = slot(i, i, j, j)
        mat[i][i].append((p, slot(i, i, i, j), 2))
        mat[j][j].append((p, slot(i, j, j, j), 2))
        mat[i][j] = mat[j][i] = [(p, h, 1)]
        mat[3][3] += [(tuple(2*z for z in p), h, 1), (tuple(1-z for z in p), v[3-i-j], 2)]
    for i in range(3):
        mat[i][3] = [(ZERO, v[i], 2)]
        mat[3][i] = [((1, 1, 1), v[i], 2)]
    out = Counter()
    for pi in permutations(range(4)):
        sign = (-1)**sum(pi[i] > pi[j] for i, j in combinations(range(4), 2))
        for items in product(*(mat[i][pi[i]] for i in range(4))):
            p, slots, c = zip(*items)
            out[tuple(map(sum, zip(*p))), tuple(sorted(slots))] += sign*prod(c)
    return {key:c for key,c in out.items() if c}


@cache
def charts():
    rows = {}
    for pi in permutations(range(3)):
        for i in range(6):
            for j in range(6-i):
                entries = []
                for p in sorted({p for p, _ in border()}):
                    a, b, _ = (p[k] for k in pi)
                    if i <= a and j <= a-i+b:
                        entries.append((p, comb(a, i)*comb(a-i+b, j)))
                if entries:
                    rows[pi, (i,j,5-i-j)] = tuple(entries)
    return rows


def mul(a,b):
    out = defaultdict(int)
    for k,c in a.items():
        for l,d in b.items():
            out[k+l] += c*d
    return {k:c for k,c in out.items() if c}


def key(i,j,p,q):
    return ((i*64+j)*512+p)*512+q


def unpack(k):
    k, q = divmod(k+256, 512)
    k, p = divmod(k+256, 512)
    i, j = divmod(k, 64)
    return i,j,p-256,q-256


def gaps(powers, step):
    val = {0:1}
    for (a,b),k in zip(((1,0),(1,1),(0,1)),powers):
        val = mul(val,{key(0,0,a*h*step,b*h*step):(-1)**(k-h)*comb(k,h) for h in range(k+1)})
    return val


def pole_data(slot):
    m = Counter(slot)
    for i in m:
        others = [j for j in m if j != i]
        for orders in product(range(m[i]), repeat=len(others)):
            d = m[i]-1-sum(orders)
            if d<0:
                continue
            den = [0,0,0]
            sign = 1
            for j,k in zip(others,orders):
                h = m[j]+k
                den[EDGES.index(tuple(sorted((i,j))))] = h
                sign *= (-1)**(k+h*(i<j))*comb(m[j]+k-1,k)
            a,b = ROOT_POWERS[i]
            yield (4*a,4*b,4*a*(3-d)-4*den[2],4*b*(3-d)),tuple(den),sign,d
    yield (4-m[0],m[2],0,0),ZERO,-1,3


@cache
def local(slot):
    terms = list(pole_data(slot))
    den = tuple(map(max,zip(*(z[1] for z in terms))))
    return terms,den


def expansion(n, chart, gain_step=1):
    """Return exact sparse sum evaluated only in its coefficient variable n."""
    rows = dict(chart)
    products = [(p,ss,c*rows[p]) for (p,ss),c in border().items() if p in rows]
    def denom(ss):
        return tuple(map(sum,zip(*(local(s)[1] for s in ss))))
    common = tuple(map(max,zip(*(denom(ss) for p,ss,c in products))))
    gmin = tuple(min(4-p[j] for p in rows) for j in range(3))

    @cache
    def weight(s):
        terms,md = local(s)
        out = Counter()
        for rate,ds,sign,d in terms:
            z = gaps(tuple(x-y for x,y in zip(md,ds)),4)
            for k,c in z.items():
                out[k+key(*rate)] += 6*sign*comb(n+3,d)*c
        return {k:c for k,c in out.items() if c}

    @cache
    def pair(s,t):
        return mul(weight(s),weight(t))

    groups = defaultdict(Counter)
    for p,ss,c in products:
        w = mul(pair(*ss[:2]),pair(*ss[2:]))
        out = groups[p,denom(ss)]
        for k,d in w.items():
            out[k] += c*d

    result = Counter()
    for (p,ds),w in groups.items():
        g = [4-z-a for z,a in zip(p,gmin)]
        shift = key(2*sum(g),2*(g[1]+g[2]),-gain_step*(g[0]+g[1]),-gain_step*(g[1]+g[2]))
        extra = mul(gaps(tuple(x-y for x,y in zip(common,ds)),4),gaps(g,gain_step))
        for k,c in mul({k:c for k,c in w.items() if c},extra).items():
            result[k+shift] += c
    return {unpack(k):c for k,c in result.items() if c},common,gmin


def source_bound(N, chart):
    """l1 norm bound in M before any signed radix decoding."""
    largest = max(comb(N+4,j) for j in range(4))
    return (6*8*largest*2**9)**4 * 1026 * max(abs(c) for _,c in chart) * 2**43


def coefficients(value,base,degree):
    out = []
    width = base.bit_length()-1
    for _ in range(degree+1):
        digit = ((value+base//2) & (base-1))-base//2
        out.append(digit)
        value = (value-digit)>>width
    if value:
        raise ArithmeticError('radix overflow')
    return out


def pilot(N=64):
    pi,mon = (0,1,2),(4,1,0)
    radix = 1<<256
    co,common,gmin = expansion(N+radix,charts()[pi,mon])
    table = {k:coefficients(y,radix,12) for k,y in co.items()}
    axes = [sorted({(k[a],k[a+2]) for k in table}) for a in (0,1)]
    bound = sum(sum(map(abs,p)) for p in table.values())
    # All signs in the pole polynomials before expansion, evaluated at |M|=1.
    # This independent absolute majorant applies before balanced unpacking.
    height = source_bound(N,charts()[pi,mon])
    if 2*height>=radix:
        raise ArithmeticError('coefficient width')
    for axis in axes:
        if any(N*(b[0]-a[0])+b[1]-a[1]<=0 for a,b in zip(axis,axis[1:])):
            raise ArithmeticError('crossed affine rates')
        vals=[(N+1)*i+p for i,p in axis]
        bound *= max(1,max(vals)-min(vals))**(len(axis)-1)
    width=8*((bound.bit_length()+8)//8)
    base=1<<width
    def pack(p):
        v=0
        for c in reversed(p):
            v=v*base+c
        return v
    terms=defaultdict(dict)
    for (i,j,p,q),poly in table.items():
        terms[i,p][j,q]=pack(poly)
    def pivots(entries,axis):
        entries=entries.copy()
        for j,(a,p) in enumerate(axis):
            yield sum(entries.values())
            entries.pop((a,p),None)
            for (b,q),v in entries.items():
                entries[b,q]=(v*(b-a)<<width)+v*(N*(b-a)+q-p)
    across={k:list(pivots(z,axes[1])) for k,z in terms.items()}
    pos=zero=negative=0
    max_degree=-1
    first=None
    for l in range(len(axes[1])):
        for k,v in enumerate(pivots({a:z[l] for a,z in across.items()},axes[0])):
            ds=coefficients(v,base,12+k+l)
            max_degree=max([max_degree]+[i for i,c in enumerate(ds) if c])
            for d,c in enumerate(ds):
                if c<0:
                    negative+=1
                    if first is None:first=(k,l,d,str(c))
                elif c>0:pos+=1
                else:zero+=1
    return dict(sector=pi,monomial=mon,N=N,terms=len(table),denominators=common,removed_gains=gmin,
                shape=list(map(len,axes)),degree=max_degree,positive=pos,zero=zero,negative=negative,first_negative=first)



# Independent construction of the bordered matrix and its three-variable charts.

edges=((0,1),(0,2),(1,2))


unit=tuple(tuple(int(k==j) for k in range(3)) for j in range(3))


zero=(0,0,0)


@cache
def border_terms():
    # 2*C( n+3,3 ) times each M, v, c entry. Leave each W as a symbol.
    w=lambda *i: tuple(sorted(i))
    vs=[w(i,i,*[k for k in range(3) if i!=k]) for i in range(3)]
    mat=[[[] for _ in range(4)] for _ in range(4)]
    for e,(i,j) in enumerate(edges):
        k=3-i-j
        p=unit[e]
        mat[i][i].append((p,w(i,i,i,j),2))
        mat[j][j].append((p,w(i,j,j,j),2))
        mat[i][j]=mat[j][i]=[(p,w(i,i,j,j),1)]
        mat[3][3].extend([(tuple(2*t for t in p),w(i,i,j,j),1),
                          (tuple(1-t for t in p),vs[k],2)])
    for i in range(3):
        mat[i][3]=[(zero,vs[i],2)]
        mat[3][i]=[((1,1,1),vs[i],2)]
    terms=defaultdict(int)
    for pi in permutations(range(4)):
        sign=(-1)**sum(pi[i]>pi[j] for i,j in combinations(range(4),2))
        for factors in product(*(mat[i][pi[i]] for i in range(4))):
            powers,slots,mults=zip(*factors)
            terms[tuple(map(sum,zip(*powers))),tuple(sorted(slots))]+=sign*prod(mults)
    return {k:t for k,t in terms.items() if t}


@cache
def emission(p,pi):
    # q[pi[0]]=X+Y+Z, q[pi[1]]=Y+Z, q[pi[2]]=Z.
    a,b,c=(p[j] for j in pi)
    return {(i,j,5-i-j):comb(a,i)*comb(a-i+b,j)
            for i in range(a+1) for j in range(a-i+b+1)}



# Discrete and affine Newton transforms.

def axes_of(co):
    return [sorted({(k[a],k[a+2]) for k in co}) for a in (0,1)]


def transform(co, axes, n, shape=None, values=False):
    rates=[[a*n+b for a,b in ax] for ax in axes]
    if any(any(a>=b for a,b in zip(ax,ax[1:])) for ax in rates):
        raise ValueError('affine knots crossed or coincided')
    if shape is None:
        shape = tuple(map(len,rates))
    ks,lt=shape
    h=sum(abs(c) for c in co.values())
    for r,k in zip(rates,shape):
        h*=max(1,r[-1]-r[0])**(k-1)
    width=(h.bit_length()+8)//8
    bit=8*width
    ix=[{v:i for i,v in enumerate(ax)} for ax in axes]
    sparse=[[] for _ in axes[0]]
    for (i,j,p,q),c in co.items():
        sparse[ix[0][i,p]].append((ix[1][j,q],c))
    pos=zero=0
    matrix=[[] for _ in range(ks)] if values else None
    # Consecutive columns are encoded in disjoint radix digits. Each block is
    # independent and small enough for the row accumulator to stay in memory.
    for lo in range(0,lt,64):
        hi=min(lt,lo+64)
        packed=[]
        for j,r in enumerate(rates[1]):
            w=1;data=bytearray()
            for k in range(min(hi,j+1)):
                if k>=lo:
                    data.extend(w.to_bytes(width,'little'))
                w*=r-rates[1][k]
            packed.append(int.from_bytes(data,'little'))
        acc=[sum(c*packed[j] for j,c in row) for row in sparse]
        ones=((1<<(bit*(hi-lo)))-1)//((1<<bit)-1)
        sign=ones<<(bit-1)
        for k,r in enumerate(rates[0][:ks]):
            v=sum(acc[k:])
            if values:
                data=(v+sign).to_bytes(width*(hi-lo),'little')
                half=1<<(bit-1)
                matrix[k].extend(int.from_bytes(data[j:j+width],'little')-half for j in range(0,len(data),width))
            else:
                if v<0 or v&sign:
                    digits=coefficients(v,1<<bit,hi-lo-1)
                    return dict(passed=False,first_negative=[k,lo+next(i for i,c in enumerate(digits) if c<0)])
                count=((v+sign-ones)&sign).bit_count()
                pos+=count;zero+=hi-lo-count
            for i in range(k+1,len(acc)):
                acc[i]*=rates[0][i]-r
    return matrix if values else dict(passed=True,positive=pos,zero=zero)



# Uniform integer backend and its source polynomial bounds.

def start_order(chart, floor=64, gain_step=4):
    height=source_bound(floor,chart)
    bits=((height.bit_length()+64)//64)*64
    co,_,_=expansion(floor+(1<<bits),chart,gain_step)
    minimum=max([1]+[1+(p-q)//(b-a) for axis in axes_of(co)
                      for (a,p),(b,q) in zip(axis,axis[1:]) if b>a])
    return minimum,max(floor,minimum)


def uniform_run(binary, chart, N, gain_step=1):
    source_height = source_bound(N,chart)
    source_bits = ((source_height.bit_length()+64)//64)*64
    base = 1<<source_bits
    co,den,removed = expansion(N+base,chart,gain_step)
    axes=axes_of(co)
    for ax in axes:
        if any((b[0]-a[0])*N+b[1]-a[1]<=0 for a,b in zip(ax,ax[1:])):
            raise ValueError(('crossing at chosen threshold',N))
    poly={k:coefficients(z,base,12) for k,z in co.items()}
    bound=sum(sum(map(abs,p)) for p in poly.values())
    for ax in axes:
        r=[(N+1)*i+p for i,p in ax]
        bound*=max(1,r[-1]-r[0])**(len(r)-1)
    bits=((bound.bit_length()+64)//64)*64
    idx=[{r:i for i,r in enumerate(ax)} for ax in axes]
    proc=subprocess.Popen([str(binary)],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    try:
        print(*(len(ax) for ax in axes),len(poly),N,bits,file=proc.stdin)
        for ax in axes:
            for pair in ax:print(*pair,file=proc.stdin)
        for (i,j,p,q),z in poly.items():
            print(idx[0][i,p],idx[1][j,q],*reversed(z),file=proc.stdin)
        proc.stdin.close()
        fields=proc.stdout.read().split()
        rc=proc.wait()
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
    info=dict(N=N,gain_step=gain_step,shape=list(map(len,axes)),terms=len(poly),denominators=den,removed_gains=removed,radix_bits=bits)
    if rc==2 and len(fields)==4 and fields[0]=='negative':
        return dict(**info,passed=False,negative_location=list(map(int,fields[1:])))
    if rc or len(fields)!=5 or fields[0]!='passed':
        raise ArithmeticError(('incomplete GMP transform',rc,fields))
    positive,zero,nz,degree=map(int,fields[1:])
    a,b=info['shape']
    if positive+zero!=a*b*(24+a+b)//2 or not (0<nz<=a*b):
        raise ArithmeticError('inconsistent polynomial count')
    return dict(**info,passed=True,positive_coefficients=positive,zero_coefficients=zero,nonzero_pivots=nz,max_degree=degree)



# Three weighted AM-GM comparisons.

POS=("311","221","212")


def edge_exponent(s):
    return tuple(map(int,s))


def packed_chart(p,g,r):
    return ((edge_exponent(p),r.denominator),(edge_exponent(g),r.numerator))


PAIRS=(('113','212',Q(1,8)),('113','014',Q(1)),
       ('122','212',Q(1)),('122','032',Q(3,2)),
       ('131','221',Q(2,3)),('131','041',Q(6)))


def weights_ok(pairs):
    amounts={('113','212'):Q(1,16),('113','014'):Q(1),
             ('122','212'):Q(15,16),('122','032'):Q(1),
             ('131','221'):Q(1),('131','041'):Q(1)}
    total=defaultdict(Q)
    for target in ('113','122','131'):
        (a,ra),(b,rb)=[(d,r) for p,d,r in pairs if p==target]
        if any(int(a[k])+int(b[k])!=2*int(target[k]) for k in range(3)):
            raise ArithmeticError('non-midpoint')
        if ra*rb>4*amounts[target,a]*amounts[target,b]:
            return False
        total[a]+=amounts[target,a]
        total[b]+=amounts[target,b]
    return all(v<=1 for v in total.values())


def certificate_rows(pairs=PAIRS):
    for p in POS:
        yield p,((edge_exponent(p),1),)
    for p,g,r in pairs:
        yield p+'+'+str(r)+'*'+g,packed_chart(p,g,r)


def bridge(chart,start=1,stop=63):
    base=1<<256
    if 2*source_bound(0,chart)>=base:
        raise ArithmeticError('coefficient decoding')
    co,_,_=expansion(base,chart,4)
    pol={k:coefficients(z,base,12) for k,z in co.items()}
    out=[]
    for n in range(start,stop+1):
        at=defaultdict(int)
        for (i,j,p,q),poly in pol.items():
            z=0
            for c in reversed(poly):z=z*n+c
            at[0,0,i*n+p,j*n+q]+=z
        at={k:c for k,c in at.items() if c}
        axes=axes_of(at)
        sign=transform(at,axes,0)
        out.append(dict(n=n,shape=list(map(len,axes)),**sign))
    return out



# Independent continuum certificate in the two log gaps.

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



# Oriented cycles and a second bordered determinant calculation.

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
    polys=raw()
    assignments={}
    pu=[u**d for d in range(32)];pv=[v**d for d in range(32)]
    px=[X**d for d in range(31)];py=[Y**d for d in range(31)]
    for p,values in polys.items():
        z=0
        for r,c in values.items():
            if r not in assignments:
                i,j,d,e=decode(r);assignments[r]=px[i]*py[j]*pu[d]*pv[e]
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



# Binary matrix proof, rational checks and derivations.

def binary():
    """Taylor coefficients of the two-vertex continuous diagonal block."""
    for k in range(10):
        m=comb(k+3,3)
        a=Q(1,m)-Q(1,4)**k
        b=Q(comb(k+2,2),m)-Q(3,4)**k
        h=(Q(k+1,m)-Q(1,2)**k)/2
        if k<2:
            assert (a,b,h)==(0,0,0)
        else:
            assert a>0 and b>0 and a*b>h*h
    k=10
    assert comb(k+3,3)*Q(1,4)**k<=Q(1,4)
    assert comb(k+3,3)*Q(3,4)**k/comb(k+2,2)<=Q(1,4)
    assert comb(k+3,3)*Q(1,2)**k<=k+1
    # For each next k, the ratios of the three relative subtractions are
    # (k+4)/(4(k+1)), 3(k+4)/(4(k+3)), (k+4)/(2(k+2)), all <=1 at k>=10.
    assert Q(9,16)>Q(1,2)
    return True


def direct_weights(roots,n):
    @cache
    def weight(slot):
        h=[1]+[0]*n
        for i in slot:
            for j in range(1,n+1):h[j]+=roots[i]**4*h[j-1]
        return h[n]-comb(n+3,3)*prod(roots[i] for i in slot)**n
    return weight


def audit():
    if not __debug__:raise ArithmeticError('enabled assertions required')
    assert border()==border_terms()
    assert all(v==tuple((p,emission(p,pi)[m]) for p in sorted({p for p,s in border()}) if m in emission(p,pi))
               for (pi,m),v in charts().items())
    powers={p for p,s in border()}
    assert len(powers)==18 and all(sum(p)==5 and max(p)<=4 for p in powers)
    assert sum(abs(c) for c in border().values())==1026
    slots={s for _,ss in border() for s in ss}
    for s in slots:
        terms,d=local(s)
        assert sum(abs(c) for _,_,c,_ in terms)<=8 and sum(d)<=9 and all(0<=k<=3 for k in d)
        for (i,j,p,q),ds,_,degree in terms:
            assert 0<=j<=i<=4 and max(map(abs,(p,q)))<=12 and 0<=degree<=3
    # Numeric assignments are an independent transcription check in addition to
    # the divided-difference and bordered determinant identities.
    cases=0
    for n,x,y in ((1,2,3),(4,3,2),(18,2,2)):
        roots=(1,x,x*y);W=direct_weights(roots,n)
        gaps=(x**4-1,(x*y)**4-1,y**4-1)
        for slot in slots:
            total=Q(0)
            for (i,j,a,b),ds,c,d in pole_data(slot):
                total+=c*comb(n+3,d)*Q(x)**(i*n+a)*Q(y)**(j*n+b)/prod(z**e for z,e in zip(gaps,ds))
            assert total==W(slot)
        for step,row in ((1,charts()[(0,1,2),(4,1,0)]),(4,(((1,3,1),3),((2,2,1),2)))):
            co,den,removed=expansion(n,row,step)
            # Permit negative affine offsets in a symbolic Laurent polynomial.
            least_x=min(0,min(i*n+p for i,j,p,q in co))
            least_y=min(0,min(j*n+q for i,j,p,q in co))
            actual=Q(sum(c*x**(i*n+p-least_x)*y**(j*n+q-least_y) for (i,j,p,q),c in co.items()),
                     x**(-least_x)*y**(-least_y))
            gain=[Q((roots[j]**step-roots[i]**step)*roots[j]**(2*n),roots[j]**step) for i,j in EDGES]
            gaps=(x**4-1,(x*y)**4-1,y**4-1)
            encoded=dict(row)
            expected=sum(encoded.get(p,0)*c*prod(6*W(s) for s in ss)*
                         prod(z**(4-e-r) for z,e,r in zip(gain,p,removed))
                         for (p,ss),c in border().items() if p in encoded)*prod(z**r for z,r in zip(gaps,den))
            assert actual==expected
            cases+=1
    return dict(four_cycles=81,oriented_cycle_monomials=cycles(),border_terms=len(border()),
                distinct_raw_monomials=len(powers),boundary_raw=sum(0 in p for p in powers),
                chart_projections=len(charts()),distinct_projections=len(set(charts().values())),
                rational_kernel_crosschecks=cases,rational_slot_crosschecks=3*len(slots),binary_positive_definite=binary())


PROOF={
 'cycle_weight':[
    'For the coefficient normalized by the average of the words with n copies of A and four copies of B, mark one B and rotate inside the trace. This gives the uniform mean over the C_n=binom(n+3,3) weak compositions of n into four parts. For each oriented cycle with slots I the defect weight is W_I=h_n(a_I)/C_n-(prod_{i in I} r_i)^n, a_i=r_i^4.',
    'The uniform Dirichlet(1,1,1,1) integral of (sum S_i a_i)^n equals h_n(a_I)/C_n by the multinomial formula and the simplex monomial integral. Jensen and AM-GM give W_I>=0. Pure slots vanish.',
    'p_ij=|B_ij|^2, z_i=B_ii, tau=Re(B01 B12 B20), v_i=W_{i012}. The 81 cycles give defect/4=z^T M z+2 tau v^T z+c. M_ii=sum_j W_iiij p_ij, M_ij=W_iijj p_ij/2; c=sum_{i<j} W_iijj p_ij^2/2+sum_i v_i p_ij p_ik (j,k distinct from i).',
    'For positive edges and strict positive spectrum M is positive definite. Since tau^2<=p01*p02*p12, completing the square reduces the trace to P=c det M-(p01*p02*p12) v^T adj(M)v>=0. The 4x4 bordered matrix with blocks 2M, 2v, 2(p01*p02*p12)v^T, 2c has determinant 16P.'
 ],
 'binary_matrix':[
    'Translate the lower of the two n-scaled logits to zero and denote their gap by s. In the finite-continuum difference of the 2x2 edge block the Beta densities factor as 3[(1-u),u]^T[(1-u),u]. Its scalar multiplier (1-u+u exp(s/n))^n-exp(su) is nonnegative by AM-GM.',
    'With m=binom(k+3,3), the coefficients of s^k/k! in the continuum edge block are a=1/m-4^(-k), b=binom(k+2,2)/m-(3/4)^k, h=((k+1)/m-2^(-k))/2. For k=0,1 all vanish and for k=2,...,9 the checker verifies ab>h^2 and a,b>0.',
    'For k>=10 the two relative diagonal subtractions are <=1/4 and h>=0 as checked at 10 and by the decreasing successive ratios recorded in algebra.py. Then ab>=(9/16)binom(k+2,2)/m^2 and h^2<= (1/2)binom(k+2,2)/m^2. This proves strict positivity of the binary block for s>0.',
    'Each full M is a sum of edge matrices p_e L_e L_e^*. Cauchy-Binet expands det M using squared minors with nonnegative coefficients in p. Since c also has nonnegative coefficients, every coefficient of P whose exponent triple has a zero is nonnegative: the adjugate term is divisible by p01*p02*p12. The checker enumerates twelve such triples.'
 ],
 'finite_poles':[
    'In the positive strict interior normalize and order fourth roots as (1,x,xy) with x=exp(s), y=exp(t), s,t>0. Homogeneity of degree n in A justifies this scaling. For multiplicities m_i, h_n=[a_I] z^(n+3), as follows by taking [v^n] of prod(1-a_i v)^(-m_i) or by the residues of z^(n+3)/prod(z-a_i)^m_i.',
    'At pole i let r_j>=0 for j!=i, d=m_i-1-sum r_j>=0. Its contribution is binom(n+3,d) a_i^(n+3-d) prod_j (-1)^r_j binom(m_j+r_j-1,r_j)/(a_i-a_j)^(m_j+r_j). Subtract C_n times (prod r_i)^n. Multiplying each weight by 6 C_n makes every binomial factor polynomial integral in n. The numerator from a_2-a_1=x^4(y^4-1) uses the x^(-4k) offset.',
    'For a positive integral combination of raw edge monomials use the actual common denominators in (x^4-1,(xy)^4-1,y^4-1). For step h=1 or 4 set g_ij=(1-(r_i/r_j)^h)r_j^(2n). Substitute p_e=q_e/g_e and multiply by prod g_e^4. Remove common positive powers of the g_e before expanding. The formal exponents are (in+p,jn+q), i,j<=30, with polynomial amplitudes of degree at most 12.',
    'All Laurent exponent encodings are linear. Individual pole offsets have magnitude at most 12, each weight gains at most 36 in either offset from its local denominator expansion, and four weights together with the common denominators can be bounded more sharply: four bare pole offsets have magnitude <=48; the final total powers of the three common gaps are <=36, adding at most 144 in either variable; the seven gains add at most 28 more in absolute value. Thus final offsets lie strictly inside (-256,256), and the slope coordinates are in [0,30].',
    'At n=N+M the source polynomial coefficients have l1 norm bounded before extraction by 1026*max(row multiplier)*(6*8*max_{0<=d<=3} binom(N+4,d)*2^9)^4*2^43. Here a single slot has at most eight pole/balanced entries; the absolute sum of their integer multiplicity factors is bounded separately in the audit. Each local gap tuple has total degree <=9, the extra common gaps have degree <=36, and there are at most seven gains.'
 ],
 'newton':[
    'For rates lambda_0<...<lambda_{k-1}, set F_0=F and F_{j+1}=(d/ds-lambda_j)F_j. F_k=0. If all F_j(0)>=0, backward integration of (exp(-lambda_j s)F_j(s))\u0027=exp(-lambda_j s)F_{j+1}(s) proves F(s)>=0 on s>=0. Apply this first in t to the s-initial functions and then in s at every t.',
    'At fixed n equal rate pairs are combined and zeros removed. At n=N+M the checker verifies every adjacent intercept difference at N is positive and slopes are ordered. Every successive mixed initial polynomial is a sum of a source polynomial times affine differences in the two axes.',
    'Let H be the sum of the l1 norms of all source amplitude polynomials multiplied by (axis span at N+1)^(number of rates-1) on each axis. Each nonzero affine difference has l1 norm equal to its value at M=1. All signed coefficients after every operation are bounded by H. Evaluate at M=2^w>2H. A negative polynomial integer or a sign bit in any fixed-width digit rejects. With neither, every coefficient is nonnegative: at the least negative coefficient all lower digits have no borrow. GMP integer arithmetic recomputes the full arrays. Partial jet rectangles only provide local indices and cannot establish an entire row.'
 ],
 'closure':[
    'The positive interior result extends to repeated, zero and coincident eigenvalues of PSD A and zero edges of B by continuity in the fourth roots and matrix entries. Unitary diagonalization covers all complex Hermitian A>=0.',
    'At fixed real logits h take a_i=exp(h_i/n). For each slot the finite mean is E_S (sum S_i exp(h_i/n))^n, converging boundedly to E_S exp(sum S_i h_i) while the balanced term stays exp(sum h_i/4). Thus all finite orders imply C_4 for every pair of log gaps. If zero base eigenvalues are included in the multiplicative continuum convention, the same bounded convergence applies as positive eigenvalues decrease to zero.'
 ]
}



CPP_SOURCE = r'''// Integer Newton transforms in two log gaps. Every digit is an M-polynomial coefficient.
#include <algorithm>
#include <climits>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
extern "C" {
struct Z { int alloc,sz; unsigned long* data; };
extern const int __gmp_bits_per_limb;
void __gmpz_init(Z*); void __gmpz_clear(Z*); void __gmpz_set(Z*,const Z*);
void __gmpz_set_ui(Z*,unsigned long); int __gmpz_set_str(Z*,const char*,int);
void __gmpz_add(Z*,const Z*,const Z*); void __gmpz_addmul_ui(Z*,const Z*,unsigned long);
void __gmpz_mul_ui(Z*,const Z*,unsigned long); void __gmpz_mul_2exp(Z*,const Z*,unsigned long);
}
struct Int : Z {
    Int(){__gmpz_init(this);}
    ~Int(){__gmpz_clear(this);}
    Int(const Int&)=delete;
    Int& operator=(const Int&)=delete;
};
struct Rate {int slope, intercept;};
struct Term {int x,y; Int val;};

void advance(Int& val, const Rate& high, const Rate& low, int n, int bits, Int& temp){
    unsigned long slope=high.slope-low.slope;
    long offset=long(slope)*n+high.intercept-low.intercept;
    if(high.slope<low.slope || offset<=0)throw runtime_error("crossed rates");
    if(!val.sz)return;
    if(!slope){__gmpz_mul_ui(&val,&val,offset);return;}
    __gmpz_mul_ui(&temp,&val,slope);
    __gmpz_mul_2exp(&temp,&temp,bits);
    __gmpz_addmul_ui(&temp,&val,offset);
    swap(static_cast<Z&>(temp),static_cast<Z&>(val));
}
int main(){
    if(CHAR_BIT!=8 || sizeof(unsigned long)!=8 || __gmp_bits_per_limb!=64)return 3;
    ios::sync_with_stdio(false);
    int nx,ny,nz,n,bits;
    if(!(cin>>nx>>ny>>nz>>n>>bits) || bits<=0 || bits%64 || nx<1 || ny<1 || nz<1)return 3;
    vector<Rate> x(nx),y(ny);
    for(auto* axis:{&x,&y})for(auto& r:*axis)cin>>r.slope>>r.intercept;
    vector<Term> table(nz);
    Int temp,sum;
    for(auto& cell:table){
        cin>>cell.x>>cell.y;
        if(cell.x<0 || cell.x>=nx || cell.y<0 || cell.y>=ny)return 3;
        for(int d=12;d>=0;--d){
            string s;
            if(!(cin>>s) || __gmpz_set_str(&temp,s.c_str(),10))return 3;
            __gmpz_mul_2exp(&cell.val,&cell.val,bits);
            __gmpz_add(&cell.val,&cell.val,&temp);
        }
    }
    vector<Int> row(nx);
    uint64_t positive=0, zeros=0, nonzero=0;
    int degree=-1, stride=bits/64;
    for(int l=0;l<ny;++l){
        for(auto& a:row)__gmpz_set_ui(&a,0);
        for(auto& cell:table){
            if(cell.y<l)continue;
            __gmpz_add(&row[cell.x],&row[cell.x],&cell.val);
            if(cell.y>l)advance(cell.val,y[cell.y],y[l],n,bits,temp);
        }
        for(int k=0;k<nx;++k){
            __gmpz_set_ui(&sum,0);
            for(int i=k;i<nx;++i)__gmpz_add(&sum,&sum,&row[i]);
            if(sum.sz<0){
                cout<<"negative "<<k<<" "<<l<<" -1\n";return 2;
            }
            int digits=(sum.sz+stride-1)/stride;
            if(digits>13+k+l)return 3;
            for(int d=0;d<digits;++d){
                int end=min(sum.sz,(d+1)*stride);
                if(end==(d+1)*stride && (sum.data[end-1]>>63)){
                    cout<<"negative "<<k<<" "<<l<<" "<<d<<"\n";return 2;
                }
                bool present=false;
                for(int j=d*stride;j<end && !present;++j)present=bool(sum.data[j]);
                if(present)++positive;else ++zeros;
            }
            zeros+=13+k+l-digits;
            if(digits){++nonzero;degree=max(degree,digits-1);}
            for(int i=k+1;i<nx;++i)advance(row[i],x[i],x[k],n,bits,temp);
        }
    }
    cout<<"passed "<<positive<<" "<<zeros<<" "<<nonzero<<" "<<degree<<"\n";
}
'''


ROOT=Path(__file__).resolve().parent
N=64
COMMAND='OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B verify_d3_quartic_zero_gap.py'


def require(condition,message):
    if not condition:
        raise ArithmeticError(message)


def atomic_result(result):
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        path=Path(tmp)/'result.json'
        path.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
        path.replace(ROOT/'FINDINGS_R5.json')


def circuit_data():
    powers={p for p,s in border()}
    targets={p for p,g,r in PAIRS}
    exceptional={tuple(map(int,s)) for s in (*targets,*POS)}
    require({p for p in powers if 0 not in p}==exceptional,'unaccounted interior monomial')
    require(all(r>0 and g not in targets and tuple(map(int,g)) in powers for p,g,r in PAIRS),
            'invalid donor')
    require(weights_ok(PAIRS),'insufficient donor budget')
    amounts={('113','212'):Q(1,16),('113','014'):Q(1),
             ('122','212'):Q(15,16),('122','032'):Q(1),
             ('131','221'):Q(1),('131','041'):Q(1)}
    data=[]
    used={}
    for p in sorted(targets):
        (g,r),(h,s)=[(g,r) for t,g,r in PAIRS if t==p]
        a,b=amounts[p,g],amounts[p,h]
        require(a>0 and b>0 and r*s<=4*a*b,'invalid AM-GM comparison')
        used[g]=used.get(g,0)+a;used[h]=used.get(h,0)+b
        data.append(dict(target=edge_exponent(p),donors=[edge_exponent(g),edge_exponent(h)],
                         pair_bounds=[str(r),str(s)],allocated=[str(a),str(b)],
                         squared_bound=str(r*s),squared_available=str(4*a*b)))
    require(all(v<=1 for v in used.values()),'positive monomial spent more than once')
    return data


def finite_replay(rows,starts):
    prefix={}
    for key,chart in rows.items():
        stop=starts[key][1]-1
        rr=bridge(chart,1,stop)
        require([r['n'] for r in rr]==list(range(1,stop+1)),'gap in fixed orders')
        require(all(r['passed'] and r['positive']>0 and
                    r['positive']+r['zero']==r['shape'][0]*r['shape'][1] for r in rr),
                ('finite certificate failed',key,[r for r in rr if not r['passed']]))
        prefix[key]=rr
    return prefix


def continuum_replay():
    checked={}
    for pi,mon,f in plane_rows():
        r=verify_plane_row(f)
        require(r['passed'] and r['positive']>0,('continuum chart',pi,mon))
        ident=charts()[pi,mon]
        require(ident not in checked,'repeated continuum chart')
        checked[ident]=dict(sector=pi,monomial=mon,**r)
    require(set(checked)==set(charts().values()),'incomplete continuum projection family')
    return dict(rows=list(checked.values()),integer_mixed_pivots=sum(r['shape'][0]*r['shape'][1] for r in checked.values()),
                positive_pivots=sum(r['positive'] for r in checked.values()),negative_pivots=0,independent_audit=plane_charts())


def replay(log,result):
    def emit(item):
        line=json.dumps(item,separators=(',',':'),sort_keys=True)
        log.write(line+'\n');log.flush()
        print(line,flush=True)

    emit(dict(entry=Path(__file__).name,command=COMMAND,threshold=N))
    result['algebra']=audit()
    result['circuits']=circuit_data()
    for item in result['circuits']:emit(item)
    rows=dict(certificate_rows())
    require(len(rows)==9,'incomplete certificate family')
    starts={k:start_order(chart,N) for k,chart in rows.items()}
    result['affine_thresholds']={k:dict(minimum_strict_lexicographic_order=a,certified_from=b) for k,(a,b) in starts.items()}
    emit(dict(affine_thresholds=result['affine_thresholds']))
    result['uniform_certificates']={}
    # One worker replays the finite and continuum checks while GMP checks the tail.
    # On these nine rows the parent and auxiliary Python workers each use <250 MiB.
    with tempfile.TemporaryDirectory(dir=ROOT) as d, ProcessPoolExecutor(max_workers=1) as pool:
        tmp=Path(d);exe=tmp/'uniform'
        (tmp/'uniform.cpp').write_text(CPP_SOURCE)
        subprocess.run(['g++','-std=c++17','-O2',str(tmp/'uniform.cpp'),'-l:libgmp.so.10','-o',str(exe)],
                       env={**os.environ,'TMPDIR':d},check=True)
        finite=pool.submit(finite_replay,rows,starts)
        continuum=pool.submit(continuum_replay)
        # Independent Python implementation of the same full affine array on
        # a representative original Schur coefficient, with the original gain.
        key=((0,1,2),(4,1,0))
        p=pilot(N)
        u=uniform_run(exe,charts()[key],N)
        require(p['negative']==0 and u['passed'] and p['shape']==u['shape'] and
                p['positive']==u['positive_coefficients'] and p['zero']==u['zero_coefficients']
                and p['degree']==u['max_degree'],'independent GMP/Python pilot mismatch')
        result['representative_original_chart']=p
        emit(dict(python_gmp_pilot=p))
        result['additional_original_pilots']=[pilot(t) for t in (128,256)]
        for extra in result['additional_original_pilots']:
            require(extra['negative']==0 and extra['positive']>0,'additional pilot failed')
            emit(dict(original_pilot=extra))
        for key,chart in rows.items():
            first=starts[key][1]
            r=uniform_run(exe,chart,first,gain_step=4)
            witness_order=first+1
            bound=source_bound(first,chart)
            test_radix=1<<(64*((bound.bit_length()+64)//64))
            support,_,_=expansion(first+test_radix,chart,4)
            fixed,_,_=expansion(witness_order,chart,4)
            witness=transform(fixed,axes_of(support),witness_order)
            require(witness['passed'] and witness['positive']==r['nonzero_pivots'],
                    ('independent fixed-order support count mismatch',key))
            r['independent_fixed_order_check']=dict(n=witness_order,**witness)
            result['uniform_certificates'][key]=r
            emit(dict(uniform=key,**r))
            require(r['passed'] and r['N']==first and r['gain_step']==4,('uniform failure',key,r))
        result['finite_prefix_certificates']=finite.result()
        for key,rr in result['finite_prefix_certificates'].items():
            emit(dict(prefix=key,first=1,last=rr[-1]['n'],positive=sum(r['positive'] for r in rr),
                      zero=sum(r['zero'] for r in rr)))
        result['independent_continuum']=continuum.result()
        emit({k:v for k,v in result['independent_continuum'].items() if k!='rows'})
    require(set(rows)==set(result['uniform_certificates'])==set(result['finite_prefix_certificates']),
            'certificate identity mismatch')
    prefix=result['finite_prefix_certificates']
    tail=result['uniform_certificates']
    result['counts']=dict(certificates=len(rows),fixed_order_rows=sum(map(len,prefix.values())),
        fixed_mixed_pivots=sum(r['positive']+r['zero'] for rr in prefix.values() for r in rr),
        fixed_positive_pivots=sum(r['positive'] for rr in prefix.values() for r in rr),
        affine_mixed_pivot_polynomials=sum(r['shape'][0]*r['shape'][1] for r in tail.values()),
        nonzero_affine_mixed_pivot_polynomials=sum(r['nonzero_pivots'] for r in tail.values()),
        positive_integer_M_coefficients=sum(r['positive_coefficients'] for r in tail.values()),
        zero_integer_M_coefficients=sum(r['zero_coefficients'] for r in tail.values()),
        negative_integer_M_coefficients=0)
    for key in rows:
        require(prefix[key][-1]['n']+1==tail[key]['N'],'fixed/affine ranges do not meet')
    common=max(r['N'] for r in tail.values())
    result['coverage']=dict(finite_prefix=[1,common-1],uniform_tail=dict(first=common,parameter='row-specific M=n-N >= 0'),
        threshold_transition='At n=64 the 122+3/2*032 pair is checked at fixed order; the other eight rows already use their affine certificate.',
        continuum='Dirichlet-multinomial limit at fixed logits',
        log_gaps='[0,infinity) x [0,infinity)',edge_domain='nonnegative orthant',
        sector_orders=list(permutations(range(3))),semidefinite_boundary='continuity in the fourth roots',
        B='arbitrary complex Hermitian 3 by 3',unresolved_orders=[],unresolved_spectra=[])
    require(len(result['coverage']['sector_orders'])==6,'incomplete sector cover')
    result.update(status='proved',full_quarter_plane_all_n_verified=True)
    emit(result['counts'])
    emit(dict(status='proved',full_quarter_plane_all_n_verified=True,coverage=result['coverage']))


def main():
    if len(sys.argv)!=1 or not __debug__:
        print('Run without arguments and with Python assertions enabled.',file=sys.stderr);return 2
    os.environ.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
    if os.nice(0)<10:os.nice(10-os.nice(0))
    soft,hard=resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS,(min([2300*1024**2]+[v for v in (soft,hard) if v>=0]),hard))
    result=dict(status='in_progress',lean='not_run',full_quarter_plane_all_n_verified=False,
                statement='(E_{n,4}) for all integers n>=1 and C_4 in dimension three.',
                entry_command=COMMAND,dependencies='Python 3.9+, C++17 compiler g++, 64-bit libgmp.so.10 and Linux. The verifier embeds all sources and reads no stored certificate.',
                derivations=dict(PROOF))
    result['method']={'finite_gain':'g_ij=(1-(r_i/r_j)^4)r_j^(2n)', 'edge_order':['01','02','12'],
        'uniform_parameter':'M=n-N with the strict-order threshold checked separately for each array',
        'original_pilot_gain':'g_ij=(1-r_i/r_j)r_j^(2n)',
        'independent_checks':['direct homogeneous sums','oriented cycle enumeration','two border constructions',
            'Python/GMP affine pilot','Python fixed-order transform at M=1 for every uniform rectangle',
            '88 continuous charts and a separate closed-form limit']}
    result['derivations']['independent_continuum_replay']=[
        'With h=(0,4u,4u+4v), multiply the continuum weight by 64[u v(u+v)]^3. The simplex exponential mean is six times the confluent divided difference of exp on the four nodes. The pole expansion in weight() follows from the partial fractions of prod(z-h_i)^(-m_i), taking the exponential derivative of residual order m_i-1-sum r_j at each pole.',
        'At positive gaps use gains u exp(2u),(u+v)exp(2u+2v),v exp(2u+2v). Factor positive ordinary powers, exponentials and (u+v) from the row. A rate r with polynomial degree d is repeated d+1 times, since (D-r)(x^d exp(rx))=d x^(d-1) exp(rx). Backward integration works unchanged. The packed column radix exceeds twice an a priori bound on every mixed value. All 120 nonstructural projections are enumerated; only identical coefficient vectors are deduplicated.'
    ]
    result['derivations']['three_AM_GM_comparisons']=[
        'Write C_p for the raw coefficient of q^p in the bordered determinant after positive rescaling with g_ij=(1-(r_i/r_j)^4)r_j^(2n). Twelve C_p with a zero exponent are nonnegative by Cauchy-Binet. Three further C_p (311,221,212 in edge order 01,02,12) have direct certificates. These triples denote exponents, not vertex indices.',
        'For each of the three remaining powers b there are two certified inequalities C_b+r C_u>=0 and C_b+s C_v>=0. The verified integer powers obey u+v=2b. Thus max(0,-C_b)^2 <= rs C_u C_v. With the stated positive allocations a,c the two donor terms a C_u q^u+c C_v q^v are at least 2 sqrt(ac C_u C_v) q^b >= max(0,-C_b) q^b. Each donor is allocated at most once in total.',
        'The comparisons hold on the full nonnegative q orthant, so they apply on each of the six closed ordering sectors. This shorter certificate checks nine complete mixed-pivot arrays, without requiring coefficientwise positivity of each separately expanded ordering chart.'
    ]
    atomic_result(result)
    start=monotonic()
    with (ROOT/'verify_d3_quartic_zero_gap.log').open('w') as log:
        try:
            replay(log,result)
        except Exception as exc:
            result.update(status='incomplete',full_quarter_plane_all_n_verified=False,error=repr(exc))
            print(json.dumps({'status':'incomplete','error':repr(exc)}),file=log,flush=True)
            print(repr(exc),file=sys.stderr)
        result['elapsed_seconds']=round(monotonic()-start,3)
        result['peak_rss_kib_self']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        result['peak_rss_kib_largest_child']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(json.dumps({k:result[k] for k in ('elapsed_seconds','peak_rss_kib_self','peak_rss_kib_largest_child')}),file=log)
    atomic_result(result)
    return 0 if result['full_quarter_plane_all_n_verified'] and result['status']=='proved' else 2


if __name__=='__main__':
    sys.exit(main())
