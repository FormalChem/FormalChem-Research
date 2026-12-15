"""Finite exponential polynomials with the geometric denominators kept factored."""

from collections import defaultdict
from fractions import Fraction as Q


def monomial(m=0, r=0, u=0, v=0, x=0, y=0, z=0, e=0):
    # exp((m beta + r q)/3 - eps*(u beta + v q))*La^x*Lb^y*Lq^z*eps^e
    return {(m, r, u, v, x, y, z, e): 1}


ONE = monomial()
EPS = monomial(e=1)
LA, LB, LQ = monomial(x=1), monomial(y=1), monomial(z=1)
A, B, V = monomial(u=1, v=1), monomial(u=1), monomial(v=1)
MASS = {(0, 0, 0, 0, 0, 0, 0, 0): Q(1, 2),
        (0, 0, 0, 0, 0, 0, 0, 1): Q(3, 2),
        (0, 0, 0, 0, 0, 0, 0, 2): 1}


def add(*polynomials):
    result = defaultdict(int)
    for polynomial in polynomials:
        for key, coefficient in polynomial.items():
            result[key] += coefficient
    return {key: c for key, c in result.items() if c}


def scale(c, polynomial):
    return {key: c * value for key, value in polynomial.items() if c * value}


def multiply(*polynomials):
    result = ONE
    for polynomial in polynomials:
        product = defaultdict(int)
        for (m, r, u, v, x, y, z, e), c in result.items():
            for (p, s, a, b, i, j, k, f), d in polynomial.items():
                product[m+p, r+s, u+a, v+b, x+i, y+j, z+k, e+f] += c*d
        result = {key: c for key, c in product.items() if c}
    return result


def derivative(polynomial, q=False):
    result = defaultdict(int)
    for (m, r, u, v, x, y, z, e), c in polynomial.items():
        rate = r if q else m
        step = v if q else u
        if rate:
            result[m, r, u, v, x, y, z, e] += Q(rate, 3)*c
        if step:
            result[m, r, u, v, x, y, z, e+1] -= step*c
        if x:
            result[m, r, u+1, v+1, x-1, y, z, e] += x*c
        if y and not q:
            result[m, r, u+1, v, x, y-1, z, e] += y*c
        if z and q:
            result[m, r, u, v+1, x, y, z-1, e] += z*c
    return {key: c for key, c in result.items() if c}


def shifted(polynomial):
    return add(derivative(polynomial), scale(Q(1, 2), polynomial))


def diagonal_numerator(gap, exponential, central):
    return add(ONE, scale(-1, multiply(exponential, add(ONE, multiply(add(ONE, EPS), gap)))),
               scale(-1, multiply(MASS, gap, gap, central)))


def interior_parts():
    exp_a, exp_b = monomial(-3, -3, 1, 1), monomial(-3, 0, 1)
    ua = diagonal_numerator(LA, exp_a, monomial(-2, -2))
    ub = diagonal_numerator(LB, exp_b, monomial(-2))
    d = add(LQ, scale(-1, multiply(LA, exp_b)), multiply(LB, exp_a, V),
            scale(-1, multiply(MASS, LA, LB, LQ, monomial(-2, -1))))
    first = add(multiply(LA, LB, shifted(d)),
                scale(-1, multiply(add(multiply(A, LB), multiply(B, LA)), d)))
    z = add(multiply(LB, LQ, add(shifted(first), scale(-1, derivative(first, q=True)))),
            multiply(add(multiply(LB, V), scale(-2, multiply(B, LQ))), first))
    ua_prime, ub_prime = derivative(ua, q=True), derivative(ub)
    va = add(multiply(LA, ua_prime), scale(-2, multiply(A, ua)))
    vb = add(multiply(LB, ub_prime), scale(-2, multiply(B, ub)))
    wb = add(multiply(LB, LB, derivative(ub_prime)),
             scale(-4, multiply(LB, B, ub_prime)),
             multiply(add(scale(6, multiply(B, B)), scale(2, multiply(EPS, B, LB))), ub))
    mb = add(vb, multiply(LB, ub))
    p = add(multiply(add(multiply(LB, ub, va), multiply(LA, ua, mb)), mb),
            scale(2, multiply(LA, ua, add(multiply(ub, wb), scale(-1, multiply(vb, vb))))))
    return d, ua, ub, scale(4, z), p


def interior_square():
    _, ua, ub, z4, p = interior_parts()
    polynomial = add(multiply(z4, z4, ua, ub, ub, ub),
                     scale(-1, multiply(LQ, LQ, LQ, LQ, p, p)))
    return substitute_la(polynomial)


def substitute_la(polynomial):
    """Apply La=Lb+exp(-eps*beta)*Lq."""
    result = defaultdict(int)
    from math import comb
    for (m, r, u, v, x, y, z, e), c in polynomial.items():
        for i in range(x+1):
            result[m, r, u+i, v, 0, y+x-i, z+i, e] += comb(x,i)*c
    return {key: c for key, c in result.items() if c}


def boundary_parts():
    u = B
    ell = LB
    tail = monomial(-3, 0, 1)
    h = diagonal_numerator(ell, tail, monomial(-2))
    base = add(ONE, scale(-1, tail))
    m = add(scale(Q(1, 2), ell), scale(-1, u))
    t = add(scale(Q(1, 4), multiply(ell, ell)), scale(-1, multiply(ell, u)),
            multiply(EPS, ell, u), scale(2, multiply(u, u)))
    z = add(multiply(t, base), scale(2, multiply(ell, m, derivative(base))),
            multiply(ell, ell, derivative(derivative(base))))
    dh = derivative(h)
    p = add(multiply(t, h, h), multiply(ell, m, h, dh),
            multiply(ell, ell, add(scale(Q(1, 2), multiply(h, derivative(dh))),
                                   scale(Q(-1, 4), multiply(dh, dh)))))
    return h, z, p


def boundary_square():
    h, z, p = boundary_parts()
    return add(multiply(z, z, h, h, h), scale(-1, multiply(p, p)))


def evaluate(polynomial, n, root_b, root_ratio):
    """Exact evaluation with b=root_b^3, a/b=root_ratio^3, eps=1/n."""
    eps = Q(1,n)
    b, ratio = root_b**3, root_ratio**3
    la, lb, lq = n*(1-b*ratio), n*(1-b), n*(1-ratio)
    return sum(c*root_b**(-m*n)*root_ratio**(-r*n)*b**u*ratio**v
               *la**x*lb**y*lq**z*eps**e
               for (m,r,u,v,x,y,z,e),c in polynomial.items())


if __name__ == '__main__':
    from collections import Counter
    for name, polynomial in (('boundary', boundary_square()), ('interior', interior_square())):
        print(name, len(polynomial), sorted(Counter((m,r) for m,r,*_ in polynomial).items()))
