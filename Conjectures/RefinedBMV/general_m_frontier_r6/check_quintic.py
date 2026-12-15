"""Symbolic trace multiplication and exact checks on both branches of the phase boundary."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb,prod
from pathlib import Path
import json
from certificate_data import read
from spectral_bounds import endpoint

HERE=Path(__file__).resolve().parent
EDGES=((0,1),(0,2),(1,2))

def expansion():
    # Matrix-valued polynomial (diag(X) B)^5; symbols B_ij are independent here.
    oriented=Counter()
    for start in range(3):
        states={(start,(0,)*9):1}
        for step in range(5):
            nxt=Counter()
            for (v,e),c in states.items():
                for w in range(3):
                    f=list(e)
                    f[3*v+w]+=1
                    nxt[w,tuple(f)]+=c
            states=nxt
        for (v,e),c in states.items():
            if v==start:
                oriented[e]+=c
    out=Counter()
    for e,c in oriented.items():
        visits=tuple(sum(e[3*i:3*i+3]) for i in range(3))
        z=tuple(e[4*i] for i in range(3))
        p=tuple(min(e[3*i+j],e[3*j+i]) for i,j in EDGES)
        flux=[e[3*i+j]-e[3*j+i] for i,j in [(0,1),(1,2),(2,0)]]
        assert len(set(flux))==1 and abs(flux[0])<=1
        tri=abs(flux[0])
        if tri:
            assert oriented[tuple(e[(j%3)*3+j//3] for j in range(9))]==c
        out[visits,z,p,tri]+=c
    data=read('quintic_expansion.json')
    expected={(tuple(a['visits']),tuple(a['diagonal']),tuple(a['edge_pairs']),a['triangle']):a['multiplicity'] for a in data}
    assert dict(out)==expected and sum(out.values())==243
    # Check v^2 D(complex) - D(real comparison) monomial by monomial.
    # Tau=-v^3 R. All off-diagonal magnitudes in the comparator are multiplied by v.
    for (slot,z,p,t),c in out.items():
        if max(slot)==5:
            continue
        order=2*sum(p)+3*t
        raw=Counter()
        raw[2+3*t]+=(-1)**t
        raw[order]-=(-1)**t
        pred=Counter()
        if order==4:
            pred.update({2:1,4:-1})
        if order==3:
            pred.update({3:1,5:-1})
        assert all(raw[k]==pred[k] for k in set(raw)|set(pred))
    return out

def weights(spectra,n,slots):
    out={}
    for s in slots:
        h=[x for x,k in zip(spectra,s) for _ in range(k)]
        if n=='inf':
            out[s]=endpoint(tuple(h),n)
        else:
            total=0
            for bars in combinations(range(n+4),4):
                a=(-1,)+bars+(n+4,)
                total+=prod(x**(5*(j-i-1)) for x,i,j in zip(h,a,a[1:]))
            w=Q(total,comb(n+4,4))-prod(h)**n
            out[s]=(w,w)
    return out

def boundary(rows):
    slots=sorted({k[0] for k in rows})
    cases=[(n,h) for n in range(1,8) for h in ((0,1,3),(1,2,5),(3,3,4))]
    cases += [('inf',h) for h in ((0,1,3),(0,2,7),(0,0,4))]
    table=[weights(h,n,slots) for n,h in cases]
    records=[Counter() for _ in cases]
    for z in ((1,1,1),(2,3,4),(5,1,1)):
        for r in product(map(Q,['0','1/4','1/2','3/4','1']),repeat=3):
            p=tuple(x*x*z[i]*z[j] for x,(i,j) in zip(r,EDGES))
            R=prod(z)*prod(r)
            detfloor=(z[0]*p[2]+z[1]*p[1]+z[2]*p[0]-prod(z))/2
            tau=max(-R,detfloor)
            if tau>R:
                continue
            bits=Counter()
            for (s,d,e,t),mult in rows.items():
                bits[s]+=mult*prod(a**j for a,j in zip(z,d))*prod(a**j for a,j in zip(p,e))*tau**t
            for ww,rec in zip(table,records):
                val=sum(c*ww[k][int(c<0)] for k,c in bits.items())
                upper=sum(c*ww[k][int(c>0)] for k,c in bits.items())
                assert val>=0 and (val>0 or upper==0)
                rec['absolute_phase' if tau==-R else 'determinant']+=1
                rec['strict' if val else 'zero']+=1
    return [dict(n=n,spectrum=h,**r) for (n,h),r in zip(cases,records)]

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    r=expansion()
    print(json.dumps(dict(exact_trace_terms=39,oriented_walks=sum(r.values()),phase_walks=sum(c for k,c in r.items() if k[-1]),
                          expansion_residual=0,negative_phase_reduction_residual=0)))
    for rec in boundary(r):
        print(json.dumps(rec))
