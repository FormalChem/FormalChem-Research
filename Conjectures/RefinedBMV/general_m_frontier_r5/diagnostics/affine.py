"""Exact pole expansion for projective Schur coefficients, with per-row denominators."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod

EDGES = ((0, 1), (0, 2), (1, 2))
ROOT = ((0, 0), (1, 0), (1, 1))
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


# Linearly add the encoded four coordinates. Decode only after products are complete.
# Each complete product has 0<=i,j<=30. Offsets may be signed.
def key(i,j,p,q):
    return ((i*64+j)*512+p)*512+q


def unpack(k):
    k, q = divmod(k+256, 512)
    k, p = divmod(k+256, 512)
    i, j = divmod(k, 64)
    return i,j,p-256,q-256


# gap coordinates for edges 01,02,12: x-1, xy-1, y-1.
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
            a,b = ROOT[i]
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


if __name__ == '__main__':
    import json,sys
    for n in map(int,sys.argv[1:] or [64]):
        print(json.dumps(pilot(n)),flush=True)
