"""Exact all-n certificates on fixed rational matrix pairs by pole expansion."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb,factorial,prod
import json

from structure import mat, mean, power
import numpy as np


def histogram(b,m):
    d=len(b)
    weights=defaultdict(int)
    for w in product(range(d),repeat=m):
        weight=prod(b[w[i-1],w[i]] for i in range(m))
        if weight:
            weights[tuple(w.count(i) for i in range(d))]+=weight
    return {c:v for c,v in weights.items() if v}


def pole_coefficients(roots,weights,m):
    physical=[x**m for x in roots]
    exp_poly=defaultdict(lambda:[F(0)]*m)
    for counts,tau in weights.items():
        base=prod(root**k for root,k in zip(roots,counts))
        exp_poly[base][-1]-=tau
        for i,k in enumerate(counts):
            if not k:
                continue
            Taylor=[F(1)]+[F(0)]*(k-1)
            for j,l in enumerate(counts):
                if i==j or not l:
                    continue
                rat=physical[j]/physical[i]
                coeff=[(1-rat)**(-l)*comb(l+h-1,h)*(-rat/(1-rat))**h for h in range(k)]
                Taylor=[sum(Taylor[h-u]*coeff[u] for u in range(h+1)) for h in range(k)]
            for h in range(k):
                exp_poly[physical[i]][k-h-1]+=tau*Taylor[h]
    return {base:cs for base,cs in exp_poly.items() if any(cs)}


def value(cs,n):
    return sum(c*comb(n+j,j) for j,c in enumerate(cs))


def certify(m,b,family):
    roots=[F(1),F(3,4),F(2,3),F(1,2),F(1,3)]
    a=np.diag(mat([t**m for t in roots]))
    weights=histogram(b,m)
    ps=pole_coefficients(roots,weights,m)
    leading=ps[F(1)]
    deg=max(j for j,c in enumerate(leading) if c)
    exponent=m-1-deg
    limiting=factorial(m-1)*leading[deg]/factorial(deg)
    rb=np.diag(mat([1/(1-t**m) for t in roots[1:]]))
    coupling=b[:1,1:]
    middle=(coupling@rb@coupling.T)[0,0]
    expected=(m*(m-1)*b[0,0]**(m-2)*middle if b[0,0] else
              F(2*factorial(m-1),factorial(m//2-1))*middle**(m//2))
    assert (exponent,limiting)==(1 if b[0,0] else m//2,expected)
    n=1
    while True:
        diff=[value(leading,n+j) for j in range(deg+1)]
        forward=[]
        while diff:
            forward.append(diff[0])
            diff=[y-x for x,y in zip(diff,diff[1:])]
        err=sum(base**n*value(list(map(abs,cs)),n) for base,cs in ps.items() if base<1)
        monotone=all(base*(n+j+1)<=n+1 for base,cs in ps.items() if base<1
                     for j,c in enumerate(cs) if c)
        if min(forward)>=0 and forward[0]>err and monotone:
            break
        n*=2
    vals=[]
    for j in range(1,max(n,13)):
        d=sum(base**j*value(cs,j) for base,cs in ps.items())/comb(j+m-1,m-1)
        assert d>0
        if j<=12:
            g=np.diag(mat([t**j for t in roots]))
            assert d==mean_fractional(a,b,j,m)-np.trace(power(g@b,m))
        if j<n:
            vals.append(d)
    return dict(m=m,family=family,roots=list(map(str,roots)),B=b.tolist(),physical_spectrum="roots^m",
                exact_bases=len(ps),expansion={str(base):list(map(str,cs)) for base,cs in ps.items()},
                limit_of_n_to_power_times_defect=dict(power=exponent,value=str(limiting)),
                tail_from=n,dominant_forward_differences=list(map(str,forward)),
                absolute_tail_bound_at_cutoff=str(err),prefix_n=[1,n-1],
                exact_prefix_min=str(min(vals)) if vals else None,independent_word_DP_n=[1,12])


def mean_fractional(a,b,n,m):
    row={(0,0):np.eye(len(a),dtype=object)}
    for i,j in product(range(n+1),range(m+1)):
        if i+j:
            left=row[i-1,j]@a if i else np.zeros_like(a)
            right=row[i,j-1]@b if j else np.zeros_like(b)
            row[i,j]=left+right
    return np.trace(row[n,m])/comb(n+m,m)


if __name__=="__main__":
    v=mat([[1,0,0],[1,3,0],[1,-3,0],[1,1,2],[-1,2,1]])
    positive=v@v.T+np.eye(5,dtype=object)
    signed=mat([[0,1,-2,1,1],[1,-2,1,0,1],[-2,1,3,1,1],[1,0,1,-1,2],[1,1,1,2,1]])
    out=[certify(m,positive,"positive_definite") for m in (4,5,6)]
    out.extend(certify(m,signed,"Hermitian_zero_top_compression") for m in (4,6))
    print(json.dumps(out,indent=2))
