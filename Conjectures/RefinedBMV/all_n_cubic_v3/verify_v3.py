"""Exact verification of the finite formulas and the claims in result_v3.json."""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import comb
from pathlib import Path

import boundary_uniform
import finite_form as finite
import interior_taylor as interior
import small_b
import uniform_interior


HERE = Path(__file__).resolve().parent


def load_source(name, path):
    spec = spec_from_file_location(name, HERE / path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def verify_limits(c_boundary, c_interior):
    ref_boundary = load_source('boundary_limit', '../all_n_cubic_v2/boundary_limit.py')
    ref_interior = load_source('interior_limit', '../all_n_cubic_v2/interior_limit.py')
    boundary, interior_limit = defaultdict(Q), defaultdict(Q)
    for (m,r,u,v,x,y,z,e),c in c_boundary.items():
        assert r == v == x == z == 0
        if not e:
            boundary[m+15,y] += 20736*c
    assert {k:c for k,c in boundary.items() if c} == ref_boundary.certificate_polynomial()
    for (m,r,u,v,x,y,z,e),c in c_interior.items():
        assert x == 0
        if not e:
            interior_limit[m,r,y,z] += 5184*c
    assert {k:c for k,c in interior_limit.items() if c} == ref_interior.squared_numerator()
    print('Limits: exact termwise equality to exp(-5w)*C0/20736 and C_infinity/5184',flush=True)


def verify_boundary_finite():
    source = load_source('boundary_coefficients', '../all_n_cubic/boundary_coefficients.py')
    parts = finite.boundary_parts()
    root_b = Q(2,3)
    for n in (1,3,10,129):
        exp_root = 1 if n%3 == 0 else 3
        m = n*exp_root
        t = 1/root_b**(3//exp_root)
        gap = t-1
        ell = n*(1-root_b**3)
        h,z,p = [finite.evaluate(poly,n,root_b,Q(1)) for poly in parts]
        expected = h**3*z*z-p*p
        expected *= t**(8*m-6)*16*m**4*n**8/(ell**12*gap**6)
        coefficients = source.boundary_coefficients(n,exp_root)
        result = 0
        for coefficient in reversed(coefficients):
            result = result*gap+coefficient
        assert result == expected
    print('Finite boundary: exact equality with prior integer gap polynomials at n=1,3,10,129',
          flush=True)
    for n in range(1,boundary_uniform.N0):
        exp_root = 1 if n%3 == 0 else 3
        coefficients = source.boundary_coefficients(n,exp_root)
        assert all(c >= 0 for c in coefficients)
        assert any(c > 0 for c in coefficients)
    print(f'Finite boundary gap: every degree 1 through {boundary_uniform.N0-1} has '
          'an exact nonnegative polynomial with a positive coefficient',flush=True)


def composition_jets(n, a, b, orders):
    """Direct composition enumeration using one integer denominator per input pair."""
    # a and b are cube roots of the physical input ratios.
    ap = [a.numerator**(3*i)*a.denominator**(3*(n-i)) for i in range(n+1)]
    bp = [b.numerator**(3*j)*b.denominator**(3*(n-j)) for j in range(n+1)]
    denominator = (a.denominator*b.denominator)**(3*n)
    accum = [0]*len(orders)
    for i in range(n+1):
        for j in range(n+1-i):
            coefficient = ap[i]*bp[j]
            for k,(s,t) in enumerate(orders):
                accum[k] += (-i)**s*(-j)**t*coefficient
    center = comb(n+2,2)*(a*b)**n
    return {order: Q(value,denominator*n**sum(order))-(-Q(1,3))**sum(order)*center
            for order,value in zip(orders,accum,strict=True)}


def diagonal_jets(n, a, reverse=False):
    x = a**3
    root = -Q(1 if reverse else 2,3)
    center = comb(n+2,2)*a**(n if reverse else 2*n)
    values = [(n+1-k if reverse else k+1)*x**k for k in range(n+1)]
    return tuple(sum((-Q(k,n))**i*value for k,value in enumerate(values))-root**i*center
                 for i in range(3))


def logarithm_jets(f):
    value,first,second = f
    slope = first/(2*value)
    return slope, second/(2*value)-2*slope*slope


def verify_interior_finite():
    dense_parts = finite.interior_parts()
    root_b,root_q = Q(4,5),Q(5,6)
    root_a = root_b*root_q
    orders = ((0,0),(1,0),(0,1),(1,1),(0,2))
    for n in (1,2,3,4,10,37,129):
        a,b,q = root_a**3,root_b**3,root_q**3
        la,lb,lq = n*(1-a),n*(1-b),n*(1-q)
        jet = {k:v/n**2 for k,v in composition_jets(n,root_a,root_b,orders).items()}
        fa = tuple(x/n**2 for x in diagonal_jets(n,root_a))
        fb = tuple(x/n**2 for x in diagonal_jets(n,root_b))
        slope_a,_ = logarithm_jets(fa)
        slope_b,slope_b_prime = logarithm_jets(fb)
        z = (jet[1,1]+jet[0,2]+jet[1,0]/2+jet[0,1]+jet[0,0]/4)
        ua,ub = la**2*fa[0],lb**2*fb[0]
        p = 4*la*lb**2*ua*ub**2*((slope_a+slope_b+Q(1,2))*(slope_b+Q(1,2))+slope_b_prime)
        expected = (la*lb*lq*jet[0,0],ua,ub,4*la**2*lb**3*lq**2*z,p)
        observed = [finite.evaluate(poly,n,root_b,root_q) for poly in dense_parts]
        assert tuple(observed) == expected, n
    print('Finite interior: all five exact constituents match direct composition '
          'sums at n=1,2,3,4,10,37,129',flush=True)


def rational_candidates(n,a,b):
    orders = ((0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(2,1),(1,2))
    jet = composition_jets(n,a,b,orders)
    fa,fb = diagonal_jets(n,a),diagonal_jets(n,b)
    la,dla = logarithm_jets(fa)
    lb,dlb = logarithm_jets(fb)
    h = Q(1,2)
    diag = fa[0]*fb[0]
    assert diag > 0

    def compare(vs,ys):
        z = jet[1,1]+jet[0,2]+vs*jet[0,1]+ys*(jet[1,0]+jet[0,1])+vs*ys*jet[0,0]
        p = (la+lb+vs)*(lb+ys)+dlb
        return z,p

    z,p = compare(h,h)
    za = jet[2,1]+jet[1,2]+h*(jet[2,0]+2*jet[1,1])+h*h*jet[1,0]
    results = []
    for j in (3,2):
        results.append((za+z/j,dla*(lb+h)+(la+Q(1,j))*p))
    for reverse in (False,True):
        wa,_ = logarithm_jets(diagonal_jets(n,a,reverse))
        wq,_ = logarithm_jets(diagonal_jets(n,a/b,reverse))
        results.append(compare(h-wa,h+wq))
    return diag,results


def sign_comparison(z,p,diag):
    if z >= 0 and p <= 0:
        return int(z > 0 or p < 0)
    if z <= 0 and p >= 0:
        return -int(z < 0 or p > 0)
    gap = z*z-diag*p*p
    return ((gap > 0)-(gap < 0))*(1 if z > 0 else -1)


def verify_candidate_points():
    counts = defaultdict(int)
    for n in (1,2,3,10,36,129,1000):
        for a,b in ((Q(1,32),Q(1,16)),(Q(1,2),Q(3,4)),
                    (Q(10000*n-2,10000*n),Q(10000*n-1,10000*n))):
            if n == 1000 and a.denominator > 32:
                # Still use exact jet enumeration, at a moderate denominator.
                a,b = Q(62,64),Q(63,64)
            diag,results = rational_candidates(n,a,b)
            for label,(z,p) in zip(('dx_exp_3','dx_exp_2','diagonal_weight','reverse_weight'),
                                    results,strict=True):
                s = sign_comparison(z,p,diag)
                assert s > 0, (n,a,b,label,s)
                counts[label] += 1
    print('Four candidate inequalities: exact strict signs at these finite samples (counts)',
          dict(counts),flush=True)


def verify_finite_interior_gap(first=1,last=42):
    import flint
    flint.ctx.threads = 1
    source = load_source('verify_ordered', '../assault_cubic/verify_ordered.py')
    for n in range(first,last+1):
        result = source.certificate(n,1 if n%3 == 0 else 3)
        square = result['integer_polynomial_coefficients']['Z_squared_Q0_cubed_minus_P0_squared']
        print(f'Ordered interior n={n}: {square["positive_coefficients"]} positive, '
              f'{square["negative_coefficients"]} negative coefficients',flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--ordered-gap',action='store_true',
                        help='also rerun the 42 finite ordered certificates (requires python-flint)')
    parser.add_argument('--exact-candidates',action='store_true',
                        help='also rerun rational candidate stress points')
    parser.add_argument('--v2-limit',action='store_true',
                        help='also rerun the prior infinite bivariate Taylor certificate')
    args = parser.parse_args()
    c_boundary,c_interior = finite.boundary_square(),finite.interior_square()
    verify_limits(c_boundary,c_interior)
    verify_boundary_finite()
    verify_interior_finite()
    ok,bernstein_count = boundary_uniform.prefix_certificate(
        boundary_uniform.TAIL_ORDER,boundary_uniform.N0,c_boundary)
    assert ok is None
    assert boundary_uniform.tail_certificate(boundary_uniform.TAIL_ORDER,boundary_uniform.N0,c_boundary)
    print(f'Uniform boundary Taylor certificate: eps <= 1/{boundary_uniform.N0}, '
          f'{boundary_uniform.TAIL_ORDER} prefix orders, {bernstein_count} Bernstein checks, '
          'and exact infinite tail',flush=True)
    rate_terms = interior.rate_polynomials(c_interior)
    small_b.check_q_divisibility(rate_terms)
    print('Interior q orders 0 through 4 vanish separately at each beta rate',flush=True)
    uniform_interior.check_beta_divisibility(rate_terms)
    print('Interior beta orders 0 through 17 vanish separately at each gap rate',flush=True)
    small_b.check_leading_sector(c_interior)
    print('Interior geometric first variation: exact equality with the leading beta sector',
          flush=True)
    assert small_b.check_remainders(c_interior) == 17
    print(f'Uniform interior small-b strip: n >= {small_b.N0}, beta >= {small_b.BETA0}, all q > 0',flush=True)
    missing,charges = interior.rectangle_certificate(c_interior,36,1000,600)
    assert not missing and max(charges.values()) < 1
    charge_bound = (1000*max(charges.values())).__ceil__()
    print(f'Uniform interior Taylor rectangle K >= 1000, L >= 600: no unmatched negative '
          f'terms, maximum exact charge at most {charge_bound}/1000',flush=True)
    chart_count = uniform_interior.verify_large_gap(c_interior,c_boundary)
    print(f'Uniform large-gap strip: n >= 36, 0 < beta <= 2000, q >= 3**43000; '
          f'{chart_count} exact chart terms',flush=True)
    uniform_interior.verify_compact_bound(c_interior)
    limit_module = load_source('interior_limit','../all_n_cubic_v2/interior_limit.py')
    assert uniform_interior.verify_limit_margin(limit_module)
    print('Compact transfer: exact bounds for all eps in [0, 3**(-10*3**43000)]',flush=True)
    if args.v2_limit:
        limit_module.verify_interior()
    if args.exact_candidates:
        verify_candidate_points()
    if args.ordered_gap:
        verify_finite_interior_gap()
    print('PASS: requested exact certificates',flush=True)


if __name__ == '__main__':
    main()
