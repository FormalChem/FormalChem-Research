"""Integer Newton--annihilator transforms for a fixed order or a polynomial window."""
from collections import defaultdict
from math import comb
from affine import charts, coefficients, expansion, source_bound

MIXED = ((0,1,2),(3,1,1))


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


def fixed(n=64, label=MIXED):
    co,den,gain=expansion(n,charts()[label])
    # Use genuine fixed-order rates. Equal exponent pairs can be combined at
    # small n even when the affine labels have a different order.
    merged=defaultdict(int)
    for (i,j,p,q),c in co.items():
        merged[0,0,i*n+p,j*n+q]+=c
    merged={k:c for k,c in merged.items() if c}
    axes=axes_of(merged)
    return dict(n=n,chart=label,terms=len(merged),shape=list(map(len,axes)),den=den,removed_gains=gain,
                **transform(merged,axes,0))


if __name__=='__main__':
    import json,sys
    for n in map(int,sys.argv[1:]):
        print(json.dumps(fixed(n)),flush=True)


def polynomial_window(N=64,shape=(36,29)):
    """Recover every M-monomial in an explicitly bounded mixed-index rectangle."""
    from math import factorial
    from time import monotonic
    radix=1<<256
    h=source_bound(N,charts()[MIXED])
    if h*2>=radix:
        raise ArithmeticError('insufficient coefficient radix')
    co,den,g=expansion(N+radix,charts()[MIXED])
    axes=axes_of(co)
    if any(any((b[0]-a[0])*N+b[1]-a[1]<=0 for a,b in zip(ax,ax[1:])) for ax in axes):
        raise ArithmeticError('affine ordering failed')
    pol={k:coefficients(v,radix,12) for k,v in co.items()}
    def evaluate(p,m):
        v=0
        for c in reversed(p):
            v=v*m+c
        return v
    degree=12+sum(shape)-2
    size=shape[0]*shape[1]
    # Interpolation from D+1 consecutive integers is an identity for degrees <=D.
    data=[]
    for m in range(degree+1):
        at={k:evaluate(p,m) for k,p in pol.items()}
        vals=transform(at,axes,N+m,shape,True)
        data.append([v for row in vals for v in row])
    diffs=[]
    while data:
        diffs.append(data[0])
        data=[[b-a for a,b in zip(left,right)] for left,right in zip(data,data[1:])]
    denom=factorial(degree)
    standard=[[0]*(degree+1) for _ in range(size)]
    falling=[1]
    for d,ds in enumerate(diffs):
        multiplier=denom//factorial(d)
        scaled=[c*multiplier for c in falling]
        for row,val in zip(standard,ds):
            if val:
                for i,c in enumerate(scaled):
                    row[i]+=val*c
        falling=[(falling[k-1] if k else 0)-d*(falling[k] if k<len(falling) else 0) for k in range(len(falling)+1)]
    pos=zero=negative=nonzero=0
    max_degree=-1
    first=None
    for idx,row in enumerate(standard):
        k,l=divmod(idx,shape[1])
        cap=12+k+l
        if any(row[cap+1:]) or any(v%denom for v in row[:cap+1]):
            raise ArithmeticError('nonintegral interpolant or degree bound')
        nonzero+=any(row)
        for d,c in enumerate(row[:cap+1]):
            if c>0:pos+=1
            elif c<0:
                negative+=1
                if first is None:first=[k,l,d,str(c//denom)]
            else:zero+=1
            if c:max_degree=max(max_degree,d)
    return dict(chart=MIXED,N=N,terms=len(co),full_shape=list(map(len,axes)),verified_shape=shape,
                denominators=den,removed_gains=g,max_degree=max_degree,nonzero_pivots=nonzero,
                positive_coefficients=pos,zero_coefficients=zero,negative_coefficients=negative,
                first_negative=first)
