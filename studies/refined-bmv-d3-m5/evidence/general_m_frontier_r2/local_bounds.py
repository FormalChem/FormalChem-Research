"""Exact arithmetic for the dimension-free quartic small-log-width theorem."""
from fractions import Fraction as Q
from itertools import product
from math import comb,prod
import json

import numpy as np
from intervals import exponential,quartic_weight
from quartic import nested_moment

def compositions(n,m):
    if m==1:
        yield (n,)
        return
    for i in range(n+1):
        for rest in compositions(n-i,m-1):
            yield (i,)+rest


def check():
    h = (-1,0,1)
    b = np.array([[-3,2,1],[2,4,-1],[1,-1,2]],dtype=object)
    k = np.diag(np.array(h,dtype=object))
    c = k@b-b@k
    q = k@b@b-b@b@k
    norm = sum(x*x for x in (b@c).flat)
    exact = Q(norm+sum(x*x for x in q.flat),40)
    for n in (1,2,4,7,19,32):
        counts = tuple(compositions(n,4))
        assert len(counts)==comb(n+3,3)
        actual = Q(0)
        for idx in product(range(3),repeat=4):
            u = [h[i] for i in idx]
            mean_square = Q(sum(sum(x*y for x,y in zip(v,u))**2 for v in counts),len(counts)*n*n)
            weight = (mean_square-Q(sum(u),4)**2)/2
            actual += weight*prod(b[i,j] for i,j in zip(idx,idx[1:]+idx[:1]))
        assert actual == (1+Q(4,n))*exact
        print(json.dumps(dict(n=n,second_coefficient=str(actual),continuous_second=str(exact),
                              norm_B_commutator_squared=str(norm))))
    r = Q(1,1000)
    # exp(r) <= 1/(1-r); wholly rational positive margin.
    tail = 6*((1+3*r+r*r)/(1-r)-1)
    assert tail < Q(1,40)
    print(json.dumps(dict(centered_radius=str(r),tail_upper=str(tail),
                          normalized_gap_lower=str(Q(1,40)-tail))))
    b = [[2,1,-1],[1,20,1],[-1,1,2]]
    w = nested_moment(1,1)
    val = sum(w(*idx)*prod(b[i][j] for i,j in zip(idx,idx[1:]+idx[:1]))
              for idx in product(range(3),repeat=4))
    det = 2*(20*2-1)-(2+1)-(1+20)
    assert det==54 and val==-Q(9,20)
    print(json.dumps(dict(check='mixed_gap_PD_example',B=b,leading_minors=[2,39,det],coefficient=str(val))))
    # Even giving all repeated-path diagonals to endpoints (i,j) and half off-diagonals
    # does not suffice as a uniform quartic Gram construction.
    i,j = -10,-5
    x,z = -10,0
    a=quartic_weight(tuple(sorted((i,j,x,x))),None)
    cross=quartic_weight(tuple(sorted((i,j,x,z))),None)
    d=quartic_weight(tuple(sorted((i,j,z,z))),None)
    det_interval=(a*d)-(cross*cross)*type(a).point(Q(1,4))
    lo,hi=det_interval.bounds()
    print(json.dumps(dict(check='half_offdiagonal_minor',endpoints=[i,j],intermediates=[x,z],
                          determinant_bounds=[str(lo),str(hi)],sign=(hi>0)-(hi<0))))
    assert hi<0


if __name__=='__main__':
    check()
