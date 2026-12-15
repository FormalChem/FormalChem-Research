"""Certificates for the large-q strip and compact transfer to finite degree."""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial, lcm, perm

import boundary_uniform
from finite_form import boundary_square, interior_square
from small_b import BETA0, N0


GAP0 = 3**43000
# The eventual degree threshold is 3**(10*GAP0). Keep it in symbolic form.


def large_gap_chart(polynomial):
    """On r=0 the replacement R=exp(-eps*q)/Lq gives C/Lq^6 polynomial in R."""
    chart = defaultdict(Q)
    for (m,r,u,v,x,y,z,e),c in polynomial.items():
        if r != 0:
            continue
        assert x == 0 and z+v <= 6
        power = 6-z-v
        for j in range(power+1):
            chart[m,u,y,e+power-j,v+j] += c*comb(power,j)
    return {key:c for key,c in chart.items() if c}


def reduce_beta(polynomial):
    """Verify identities after L_beta=(1-exp(-eps*beta))/eps."""
    result = defaultdict(Q)
    for (m,u,y,e),c in polynomial.items():
        for j in range(y+1):
            result[m,u+j,e-y] += c*(-1)**j*comb(y,j)
    return {key:c for key,c in result.items() if c}


def boundary_lower_coefficient(polynomial):
    order = 18
    groups = boundary_uniform.moment_groups(polynomial,order)
    coeffs = boundary_uniform.derivative_polynomial(groups,order)
    denominator = 3**order*factorial(order)*lcm(*(c.denominator for c in polynomial.values()))
    while coeffs[-1] == 0:
        coeffs.pop()
    degree = len(coeffs)-1
    # Bernstein control points on [0,1/N0].
    bernstein = [sum(Q(coeffs[j]*comb(i,j),N0**j*comb(degree,j))
                     for j in range(i+1))/denominator for i in range(degree+1)]
    assert 16*min(bernstein) > Q(1,3**100)
    return min(bernstein)


def beta_moment(m,u,y):
    rate = Q(-m,3)+Q(u+y,N0)
    return sum(comb(18,j)*perm(y,j)*BETA0**(y-j)*rate**(18-j)
               for j in range(min(y,18)+1))/factorial(18)


def verify_large_gap(polynomial, boundary):
    chart = large_gap_chart(polynomial)
    zero = {(m,u,y,e):c for (m,u,y,e,j),c in chart.items() if j == 0}
    expected = {(m,u,y,e):16*c for (m,r,u,v,x,y,z,e),c in boundary.items()}
    assert reduce_beta(zero) == reduce_beta(expected)
    bound = Q(0)
    moments = {}
    for (m,u,y,e,j),c in chart.items():
        if j:
            key = (m,u,y)
            if key not in moments:
                moments[key] = beta_moment(*key)
            bound += abs(c)*Q(1,N0)**e*moments[key]
    for (m,r,u,v,x,y,z,e),c in polynomial.items():
        if r == 0:
            continue
        assert x == 0 and r < 0
        excess = max(z-6,0)+1
        q_factor = 2**max(6-z,0)*Q(3*excess,-r)**excess
        key = (m,u,y)
        if key not in moments:
            moments[key] = beta_moment(*key)
        bound += abs(c)*Q(1,N0)**e*moments[key]*q_factor
    assert bound < 3**500
    boundary_lower_coefficient(boundary)
    assert GAP0 > 3**(500+21*BETA0+100)
    return len(chart)


def verify_compact_bound(polynomial):
    """Bound ninth-order perturbation after the two axial Taylor factors."""
    assert all(m <= 0 and r <= 0 and x == 0 and u >= 0 and v >= 0 and e >= 0
               for m,r,u,v,x,y,z,e in polynomial)
    # On [0,BETA0] x [0,GAP0], the derivative in eps introduces one
    # extra polynomial degree. Every remaining exponential has magnitude <= 1.
    assert all(y+z+1 <= 40 for m,r,u,v,x,y,z,e in polynomial)
    assert max(e for m,r,u,v,x,y,z,e in polynomial) <= 40
    assert max(max(Q(-m,3)+Q(u+y,N0),Q(-r,3)+Q(v+z,N0))
               for m,r,u,v,x,y,z,e in polynomial) < 100
    assert max(u+y+v+z for m,r,u,v,x,y,z,e in polynomial) < 100
    assert sum(abs(c) for c in polynomial.values()) < 3**100
    # Leibniz and the integral representation. Each differentiation costs
    # at most 2*100 before the degree bound GAP0^40 is applied.
    assert 3**100*140*200**31 < 3**10000
    assert 43000*40+10000+21*BETA0+1000+8 < GAP0


def verify_limit_margin(limit_module):
    polynomial = limit_module.squared_numerator()
    terms = limit_module.derivative_terms(polynomial,21,8)
    for k,l in ((18,13),(26,5)):
        value = sum(limit_module.term_value(t,k,l) for t in terms)
        coefficient = Q(value,5184*3**(k+l)*factorial(k)*factorial(l))
        assert coefficient > Q(1,3**1000)*(2**7)
    return True


def check_beta_divisibility(rate_terms):
    """Exact vanishing through beta order 17 separately at every gap rate."""
    powers = {}
    for m,r,u,v,e in rate_terms:
        key = (m,u)
        if key not in powers:
            powers[key] = [(m**j,(-3*u)**j) for j in range(18)]
    for order in range(18):
        jets = defaultdict(int)
        factors = [comb(order,j) for j in range(order+1)]
        for (m,r,u,v,e),c in rate_terms.items():
            power = powers[m,u]
            for j,choose in enumerate(factors):
                jets[r,v,e+j] += c*choose*power[j][0]*power[order-j][1]
        assert all(c == 0 for c in jets.values()), order
