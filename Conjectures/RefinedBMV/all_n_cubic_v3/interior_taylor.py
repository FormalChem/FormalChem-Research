"""Exact Taylor coefficients and exponential tail tests for the interior polynomial."""

from collections import defaultdict
from math import comb, lcm

from finite_form import interior_square


BETA_SHIFT = 21
GAP_SHIFT = 8


def rate_polynomials(polynomial):
    """Expand only the L powers, retaining polynomial dependence on n."""
    denominator = lcm(*(c.denominator for c in polynomial.values()))
    min_degree = min(y+z-e for (m,r,u,v,x,y,z,e) in polynomial)
    beta_expanded = defaultdict(int)
    for (m,r,u,v,x,y,z,e),c in polynomial.items():
        assert x == 0
        c = int(denominator*c)
        degree = y+z-e-min_degree
        for i in range(y+1):
            beta_expanded[m,r,u+i,v,z,degree] += (-1)**i*comb(y,i)*c
    expanded = defaultdict(int)
    for (m,r,u,v,z,degree),c in beta_expanded.items():
        if c:
            for j in range(z+1):
                expanded[m,r,u,v+j,degree] += (-1)**j*comb(z,j)*c
    return {key:c for key,c in expanded.items() if c}


def discrete_rates(n, expanded):
    result = defaultdict(int)
    powers = [n**e for e in range(1+max(t[-1] for t in expanded))]
    for (m,r,u,v,e),c in expanded.items():
        b = (3*BETA_SHIFT+m)*n-3*u
        q = (3*GAP_SHIFT+r)*n-3*v
        assert b > 0 and q > 0
        result[b,q] += c*powers[e]
    return {key:c for key,c in result.items() if c}


def strip_leaders(rates, count):
    """For each fixed beta order, determine the largest surviving gap base."""
    terms = [(b,q,c) for (b,q),c in rates.items()]
    largest = []
    for _ in range(count):
        rows = defaultdict(int)
        for b,q,c in terms:
            rows[q] += c
        largest.append(max(((q,c) for q,c in rows.items() if c), default=(0,0)))
        terms = [(b,q,c*b) for b,q,c in terms]
    return largest


def exact_coefficient(rates, k, l):
    b_powers = {b:b**k for b,_ in rates}
    q_powers = {q:q**l for _,q in rates}
    return sum(c*b_powers[b]*q_powers[q] for (b,q),c in rates.items())


if __name__ == '__main__':
    p = rate_polynomials(interior_square())
    print('nonzero rate polynomial terms',len(p),flush=True)
    for n in (36,100,1000,1000000):
        rates = discrete_rates(n,p)
        for axis,r in [('beta',rates),('q',{(q,b):c for (b,q),c in rates.items()})]:
            leaders = strip_leaders(r,80)
            print(n,axis,'zero', [i for i,(_,c) in enumerate(leaders) if c == 0],
                  'negative',[(i,rate) for i,(rate,c) in enumerate(leaders) if c < 0],flush=True)
        print(n,'coefficients',[(k,l,(c>0)-(c<0)) for k,l in
              ((2,18),(12,20),(18,13),(18,100),(40,250),(400,5),(500,250))
              for c in (exact_coefficient(rates,k,l),)],flush=True)


def axis_bound(order, epsilon0, shift, positive, negative):
    """Compare two nonnegative origin-derivative integrands by coupling L factors."""
    from fractions import Fraction as Q
    from math import perm
    m, u, d = positive
    p, v, k = negative
    largest = Q(shift)+Q(m,3)
    smallest = largest-epsilon0*(u+d)
    if smallest <= 0 or order < max(d,k):
        return None
    if Q(shift)+Q(p,3)-epsilon0*(v+k) <= 0:
        return None
    # Raise the lower L degree one finite difference at a time. The
    # inequality is valid at eps=0 by continuity as well.
    difference_bound = None
    degree_gap = Q(m-p,3)+epsilon0*min(0,v-u)
    if k <= d and degree_gap >= 0:
        difference_bound = ((epsilon0+largest/(order-d+1))**(d-k)
                            *(1-degree_gap/largest)**(order-k))
    gap = Q(m-p,3)+epsilon0*min(0,v-u-max(d-k,0))
    if gap < 0:
        return difference_bound
    ratio = 1-gap/largest
    if k > d and ratio*(order-d+1) > order-k+1:
        return None
    factor = (largest**(d-k)/perm(order-k,d-k) if k <= d else
              Q(perm(order-d,k-d))/smallest**(k-d))
    coupled = factor*ratio**(order-max(d,k))
    return coupled if difference_bound is None else min(coupled,difference_bound)


def rectangle_certificate(polynomial, threshold, k, l):
    """Certify the whole rectangle i>=k, j>=l, all eps in [0,1/threshold]."""
    from fractions import Fraction as Q
    eps = Q(1,threshold)
    anchors = {key:c for key,c in polynomial.items()
               if key[0:2] == (-2,0) and key[-1] == 0 and c > 0}
    assert all(key[4] == 0 for key in polynomial)
    cache_b,cache_q = {},{}
    precision = 2**96
    charges = defaultdict(int)
    missing = []

    def rounded_axis(cache, order, shift, key):
        if key not in cache:
            bound = axis_bound(order,eps,shift,*key)
            cache[key] = (None if bound is None else
                          -(-precision*bound.numerator//bound.denominator))
        return cache[key]

    for negative,c in polynomial.items():
        if c >= 0:
            continue
        m,r,u,v,_,y,z,e = negative
        best = None
        for positive,d in anchors.items():
            pm,pr,pu,pv,_,py,pz,_ = positive
            key_b,key_q = ((pm,pu,py),(m,u,y)),((pr,pv,pz),(r,v,z))
            b = rounded_axis(cache_b,k,BETA_SHIFT,key_b)
            q = rounded_axis(cache_q,l,GAP_SHIFT,key_q)
            if b is None or q is None:
                continue
            bound = Q(b*q)/d
            if best is None or bound < best[0]:
                best = (bound,positive)
        if best is None:
            missing.append(negative)
        else:
            bound,anchor = best
            charge = -c*eps**e*bound/precision
            charges[anchor] += -(-charge.numerator//charge.denominator)
    return missing, {key:Q(value,precision) for key,value in charges.items()}
