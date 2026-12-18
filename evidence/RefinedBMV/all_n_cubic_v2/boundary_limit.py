"""Exponential-polynomial representation for the c=0 scaling limit."""

from cmath import exp
from collections import defaultdict
from math import comb, perm


def add(*polynomials):
    result = defaultdict(int)
    for polynomial in polynomials:
        for degree, coefficient in polynomial.items():
            result[degree] += coefficient
    return {degree: coefficient for degree, coefficient in result.items() if coefficient}


def mul(*polynomials):
    result = {(0, 0): 1}
    for polynomial in polynomials:
        product = defaultdict(int)
        for (a, b), u in result.items():
            for (c, d), v in polynomial.items():
                product[a + c, b + d] += u * v
        result = {degree: coefficient for degree, coefficient in product.items() if coefficient}
    return result


def certificate_polynomial():
    """Return coefficients in (v,w), with v=exp(w/3)."""
    z = {(3, 2): 1, (3, 1): -4, (3, 0): 8, (0, 2): -1, (0, 1): -4, (0, 0): -8}
    b = {(3, 0): 2, (0, 0): -2, (0, 1): -2, (1, 2): -1}
    s3 = {(3, 0): 12, (0, 0): -12, (0, 1): -12, (0, 2): -6, (1, 3): -2}
    t9 = {
        (3, 0): 108, (0, 0): -108, (0, 1): -108,
        (0, 2): -54, (0, 3): -18, (1, 4): -4,
    }
    p9 = add(mul({(0, 0): 2}, b, t9), mul({(0, 0): -1}, s3, s3),
             mul({(0, 1): -6}, b, s3), mul({(0, 2): 9}, b, b))
    return add(mul({(0, 0): 162}, z, z, b, b, b), mul({(3, 0): -1}, p9, p9))


def derivative_terms(polynomial, shift):
    """Scale the k-th derivative by 3^k to obtain an integer."""
    return [(e + 3*shift, d, coefficient*3**d)
            for (e, d), coefficient in polynomial.items()]


def term_at_order(term, k):
    exponent, degree, coefficient = term
    if degree > k:
        return 0
    return coefficient*perm(k, degree)*exponent**(k-degree)


def finite_boundary_value(n, w):
    """Return a rescaled finite boundary polynomial and its w derivative."""
    N = comb(n+2, 2)
    exponents = [(i/n, exp(-(i/n)*w)) for i in range(n+1)]
    z = sum((1-2*x)**2*y for x,y in exponents)/(n+1)
    dz = sum(-x*(1-2*x)**2*y for x,y in exponents)/(n+1)
    central = exp(-2*w/3)
    b,s,t,u = [
        sum((i+1)*x**k*y for i,(x,y) in enumerate(exponents))/N - (2/3)**k*central
        for k in range(4)
    ]
    db,ds,dt = -s,-t,-u
    p = 2*b*t-s*s-2*b*s+b*b
    dp = 2*(db*t+b*dt)-2*s*ds-2*(db*s+b*ds)+2*b*db
    mass = N/(n+1)**2
    f = z*z*b**3-mass*p*p
    df = 2*z*dz*b**3+3*z*z*b*b*db-2*mass*p*dp
    factor = exp(2*w/3)*w**12
    return factor*f, factor*(df+(2/3+12/w)*f)


def finite_zero(n, start):
    """Find a complex zero locally in w=n log(1+v) for degrees divisible by 3."""
    assert n%3 == 0
    for _ in range(30):
        f, df = finite_boundary_value(n, start)
        step = f/df
        start -= step
        if abs(step) < 1e-10:
            return start, exp(start/n)-1, abs(step)
    raise ArithmeticError('Newton iteration did not settle')

def scan():
    polynomial = certificate_polynomial()
    leading = max(e for e, _ in polynomial)
    print('terms:', len(polynomial), 'leading:', {d:c for (e,d),c in polynomial.items() if e == leading})
    for shift in (0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 30, 40, 50, 75, 100):
        terms = derivative_terms(polynomial, shift)
        bad = [k for k in range(501) if sum(term_at_order(t, k) for t in terms) < 0]
        print(shift, len(bad), bad[:2], bad[-2:])
    for n,start in [(129,8.15+1.12j),(300,8.26+0.90j)]:
        print(n, 'numerical zero in (w, v), final Newton step:', finite_zero(n,start))


if __name__ == '__main__':
    scan()
