"""Independent rational-function and signed-integer replay of the all-n spectral rows."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb,prod,gcd
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
EDGES=((0,1),(0,2),(1,2))
L=((0,0),(5,0),(5,5))
SLOTS=sorted((a,b,5-a-b) for a in range(6) for b in range(6-a) if max(a,b,5-a-b)<5)

def atoms(r):
    # [z^n] prod(1-t_i z)^-s_i at a pole, using u=1-t_i*z:
    # each other factor becomes t_i^s_j / (t_i-t_j+t_j*u)^s_j.
    parts=[]
    for s,w in zip(SLOTS,r):
        if not w:
            continue
        parts.append(((5-s[0],s[2],0,0),(0,0,0),4,-w))
        for i,m in enumerate(s):
            if not m:
                continue
            js=[j for j in range(3) if j!=i and s[j]]
            for orders in product(range(m),repeat=len(js)):
                d=m-1-sum(orders)
                if d<0:
                    continue
                gaps=[0]*3
                a,b=L[i]
                p,q=a*(5-m),b*(5-m)
                coeff=w
                for j,k in zip(js,orders):
                    power=s[j]+k
                    gaps[EDGES.index(tuple(sorted((i,j))))]=power
                    p+=L[j][0]*k
                    q+=L[j][1]*k
                    coeff*=(-1)**(k+(j>i)*power)*comb(s[j]+k-1,k)
                p-=5*gaps[2]
                parts.append(((a,b,p,q),tuple(gaps),d,coeff))
    common=tuple(max(v[j] for _,v,_,_ in parts) for j in range(3))
    co=defaultdict(Counter)
    for (a,b,p,q),powers,d,c in parts:
        k=tuple(m-e for m,e in zip(common,powers))
        for u,v,w in product(*(range(h+1) for h in k)):
            t=c*prod(comb(h,j)*(-1)**(h-j) for h,j in zip(k,(u,v,w)))
            co[a,b,p+5*(u+v),q+5*(v+w)][d]+=t
    # All local binomials are binom(n+d,d), including the balanced d=4 term.
    return {k:dict((d,v) for d,v in rr.items() if v) for k,rr in co.items() if any(rr.values())},common

def value(r,n):
    return sum(c*comb(n+d,d) for d,c in r.items())

def original_residual(co,r,common,shear):
    # Compare to the independently generated divided-difference pole formula,
    # as polynomials in n for each of the four-index Laurent keys.
    from affine import source
    other,den=source(r)
    assert tuple(common)==tuple(den)
    keys=co.keys()|other.keys()
    for n in range(5): # coefficient degree <=4
        assert all(value(co.get(k,{}),n)==sum(c*comb(n+4,d) for d,c in enumerate(other.get(k,()))) for k in keys)
    a,b=shear
    assert (a,b) in ((0,0),(1,0),(0,1))
    return {(i+a*j,j+b*i,p+a*q,q+b*p):v for (i,j,p,q),v in co.items()}

def triangular(table,xs,ys,accept,bits=0):
    # Direct Newton basis product for each entry, grouped by its y coordinate.
    xrows=defaultdict(dict)
    base=1<<bits
    def linear_scale(v,factor):
        slope=(factor+base//2)>>bits
        return ((v*slope)<<bits)+v*(factor-slope*base)
    for (x,y),v in table.items():
        if bits:
            ds=[]
            for d in range(5):
                c=((v+base//2)&(base-1))-base//2
                if c: ds.append((d*bits,c))
                v=(v-c)>>bits
            assert v==0
            xrows[x][y]=ds
        else:
            xrows[x][y]=v
    yweights={y:1 for y in ys}
    for l,y in enumerate(ys):
        if bits:
            col={x:sum((yweights[t]*c)<<shift for t,ds in r.items() if t in yweights for shift,c in ds)
                 for x,r in xrows.items()}
        else:
            col={x:sum(v*yweights.get(t,0) for t,v in r.items()) for x,r in xrows.items()}
        for t in ys[l+1:]:
            yweights[t]=linear_scale(yweights[t],t-y) if bits else yweights[t]*(t-y)
        del yweights[y]
        for k,x in enumerate(xs):
            accept(k,l,sum(col.values()))
            col.pop(x,None)
            for u in col:
                col[u]=linear_scale(col[u],u-x) if bits else col[u]*(u-x)

def check(r,N,shear):
    raw,common=atoms(r)
    co=original_residual(raw,r,common,shear)
    def small_accept(k,l,v):
        assert v>=0,(k,l,v)
    for n in range(1,N):
        box=Counter()
        for (a,b,p,q),rr in co.items():
            box[a*n+p,b*n+q]+=value(rr,n)
        box={k:v for k,v in box.items() if v}
        xs=sorted({i for i,j in box})
        ys=sorted({j for i,j in box})
        triangular(box,xs,ys,small_accept)
    ax=sorted({(a,p) for a,b,p,q in co})
    ay=sorted({(b,q) for a,b,p,q in co})
    bound=24*sum(abs(c)*comb(N+1+d,d) for rr in co.values() for d,c in rr.items())
    for axis in (ax,ay):
        assert all(a*N+p<b*N+q for (a,p),(b,q) in zip(axis,axis[1:]))
        knots=[a*(N+1)+b for a,b in axis]
        bound*=max(1,knots[-1]-knots[0])**(len(axis)-1)
    bits=bound.bit_length()+3
    base=1<<bits
    n=N+base
    box={(a*n+p,b*n+q):24*value(rr,n) for (a,b,p,q),rr in co.items()}
    masks=[((base**(d+1)-1)//(base-1))<<(bits-1) for d in range(5+len(ax)+len(ay))]
    entries=0
    def uniform_accept(k,l,v):
        nonlocal entries
        degree=4+k+l
        assert v>=0 and v.bit_length()<=(degree+1)*bits and not (v&masks[degree]),(k,l)
        entries+=degree+1
    triangular(box,[a*n+p for a,p in ax],[b*n+q for b,q in ay],uniform_accept,bits)
    return dict(N=N,shear=shear,finite_orders=N-1,affine_knots=[len(ax),len(ay)],integer_coefficients=entries,
                negative=0,pole_polynomial_residual=0)

def chart():
    # Direct enumeration of edge products with z=(2+s+u,2+s,2+s+v)
    # at unit off-diagonal and worst real phase, independent of chart expansion.
    polys=defaultdict(Counter)
    choices=[[(0,0,0,2),(1,0,0,1),(0,1,0,1)],[(0,0,0,2),(1,0,0,1)],
             [(0,0,0,2),(1,0,0,1),(0,0,1,1)]]
    for w in product(range(3),repeat=5):
        s=tuple(w.count(i) for i in range(3))
        if s not in SLOTS:
            continue
        factors=[choices[i] if i==j else [(0,0,0,-1)] for i,j in zip(w,w[1:]+w[:1])]
        for term in product(*factors):
            a,b,c,d=zip(*term)
            polys[sum(a),sum(b),sum(c)][s]+=prod(d)
    out={}
    for key,p in polys.items():
        values=[p[s] for s in SLOTS]
        if min(values)<0:
            out[key]=[c//gcd(*values) for c in values]
    return out

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    rows=chart()
    master_path=HERE/'FINDINGS_R6.json'
    family=json.loads(master_path.read_text())['track_B']['new_all_n_results'] if master_path.exists() else None
    stored=family['affine_certificate_rows'] if family else [json.loads(s) for s in (HERE/'diagonal_shifts.log').read_text().splitlines()]
    assert rows=={tuple(s['powers']):s['row'] for s in stored}
    for label,r in sorted(rows.items()):
        print(json.dumps(dict(chart=label,**check(r,41,(0,0)))),flush=True)
    for kind,c,N,shear in [('outer',4,41,(0,0))]:
        r=[(-1 if max(s)==3 else -2) if min(s) else (c if (s[1]==0)==(kind=='outer') else 0) for s in SLOTS]
        print(json.dumps(dict(comparison=kind,constant=c,**check(r,N,shear))),flush=True)
    adjacent=([a for a in family['additional_scalar_certificates'] if 'shear' in a] if family else
              [json.loads(s) for s in (HERE/'edge_sectors.log').read_text().splitlines()])
    for c in sorted({a['c'] for a in adjacent}):
        cases=[a for a in adjacent if a['c']==c and a.get('uniform',{}).get('negative')==0]
        if sorted(a['shear'] for a in cases)!=[[0,1],[1,0]]:
            continue
        r=[(-1 if max(s)==3 else -2) if min(s) else (c if s[1] else 0) for s in SLOTS]
        for case in cases:
            print(json.dumps(dict(comparison='adjacent',constant=c,**check(r,case['N'],case['shear']))),flush=True)
        break
