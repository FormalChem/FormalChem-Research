"""Exact remainder bounds beyond a fixed lower bound on the scaled log beta."""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial, perm

from finite_form import (A, B, LA, LB, LQ, MASS, add, derivative, interior_square,
                         monomial, multiply, scale, shifted, substitute_la)
from interior_taylor import rate_polynomials


N0 = 36
BETA0 = 2000


def check_q_divisibility(rate_terms):
    # Differentiate at q=0 and collect by the exact remaining beta exponent
    # and by powers of n. These are finite Laurent polynomial identities.
    for order in range(5):
        jets = defaultdict(int)
        for (m,r,u,v,e),c in rate_terms.items():
            for j in range(order+1):
                jets[m,u,e+j] += c*comb(order,j)*r**j*(-3*v)**(order-j)
        assert all(c == 0 for c in jets.values()), order


def check_leading_sector(polynomial):
    """Compare the leading sector to the analytical first variation."""
    first = add(scale(Q(1,2),multiply(LA,LB)),scale(-1,multiply(A,LB)),
                scale(-1,multiply(B,LA)))

    def second_operator(numerator):
        action = add(shifted(numerator),scale(-1,derivative(numerator,q=True)))
        return add(multiply(LB,action),scale(-2,multiply(B,numerator)))

    variation = scale(Q(1,2),multiply(MASS,add(multiply(LB,LB,monomial(-2)),
                       multiply(LA,LA,monomial(-2,-2)),
                       scale(-2,multiply(LA,LB,monomial(-2,-1))))))
    varied_first = add(multiply(LA,LB,shifted(variation)),
                       scale(-1,multiply(add(multiply(A,LB),multiply(B,LA)),variation)))
    expected = scale(32,multiply(LQ,LQ,LQ,LQ,second_operator(first),
                                 second_operator(varied_first)))
    assert substitute_la(expected) == {key:c for key,c in polynomial.items() if key[0] == -2}


def check_remainders(polynomial, beta0=BETA0, n0=N0):
    epsilon0 = Q(1,n0)
    assert beta0 >= 100 and n0 >= 2
    far, near = Q(0), Q(0)
    peak = 0
    for (m,r,u,v,x,y,z,e),c in polynomial.items():
        assert x == 0 and m <= -2 and r <= 0
        if m == -2:
            continue
        # Each occurrence of L_beta is <= beta. The exponent loss is >= 1/3.
        # For q>=1 retain L_a^2 L_beta^6 L_q^4 in the leading term.
        excess = max(z-4,0)
        if r == 0:
            assert excess <= 2 and u >= excess
            q_factor = 2**max(4-z,0)
        elif excess:
            q_factor = Q(3*excess,-r)**excess
        else:
            q_factor = 2**(4-z)
        far += abs(c)*epsilon0**e*beta0**max(y-6,0)*q_factor
        # For q<=1 use five derivatives of the exact q-Taylor remainder.
        rate = Q(-r,3)+(v+z)*epsilon0
        moment = sum(comb(5,j)*perm(z,j)*rate**(5-j) for j in range(min(z,5)+1))
        near += abs(c)*epsilon0**e*beta0**y*moment/factorial(5)
        peak = max(peak,y)
    assert beta0 >= 3*peak
    exponential_lower = Q(beta0,3)**200/factorial(200)
    assert 1500*far < exponential_lower
    assert 24000*near < exponential_lower
    return peak


def verify():
    polynomial = interior_square()
    check_q_divisibility(rate_polynomials(polynomial))
    check_leading_sector(polynomial)
    print(f'Interior q orders 0 through 4 vanish separately at each beta rate',flush=True)
    print(f'Uniform small-b strip: n >= {N0}, beta >= {BETA0}, all q > 0; '
          f'exact remainder bound, maximum beta power {check_remainders(polynomial)}',flush=True)


if __name__ == '__main__':
    verify()
