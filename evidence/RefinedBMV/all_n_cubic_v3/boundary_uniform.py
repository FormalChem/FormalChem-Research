"""Uniform Taylor bounds on the finite zero-center curvature numerator."""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb, lcm, perm

from finite_form import boundary_square


SHIFT = 21
N0 = 36
TAIL_ORDER = 400


def tail_charges(polynomial, threshold, order):
    """Return the exact sum of upper bounds for the negative terms."""
    eps = Q(1, threshold)
    lead_base = Q(SHIFT) - Q(2, 3)
    charges = defaultdict(Q)
    for (m, r, u, v, x, d, z, e), c in polynomial.items():
        assert r == v == x == z == 0
        if c >= 0:
            continue
        # Couple the first min(d,6) integration variables of the two L powers.
        base_loss = Q(-2-m, 3) + eps*min(0, u-max(6-d, 0))
        assert base_loss >= 0
        assert Q(SHIFT) + Q(m, 3) - eps*(u+d) > 0
        exponent = order - max(d, 6)
        ratio = (1-base_loss/lead_base)**exponent
        if d <= 6:
            ratio *= lead_base**(6-d)/perm(order-d,6-d)
        else:
            min_lead_base = lead_base - 6*eps
            ratio *= Q(perm(order-6,d-6))/min_lead_base**(d-6)
            # For d>6, check that the ratio remains nonincreasing in order.
            assert (1-base_loss/lead_base)*(order-5) <= order-d+1
        charges[m] -= c*eps**e*ratio
    return charges


def moment_groups(polynomial, max_order):
    denominator = lcm(*(Q(c).denominator for c in polynomial.values()))
    groups = defaultdict(lambda: defaultdict(int))
    for (m, r, u, v, x, d, z, e), c in polynomial.items():
        assert r == v == x == z == 0
        for i in range(d+1):
            groups[3*SHIFT+m, e-d][-3*(u+i)] += int(c*denominator)*(-1)**i*comb(d,i)
    result = []
    for (base, offset), terms in groups.items():
        moments = [0] * (max_order+1)
        for rate, c in terms.items():
            power = c
            for j in range(max_order+1):
                moments[j] += power
                power *= rate
        result.append((base, offset, moments))
    return result


def derivative_polynomial(groups, order):
    """Coefficient list for a positive integer multiple of the origin derivative."""
    min_offset = min(offset for _,offset,_ in groups)
    max_offset = max(offset for _,offset,_ in groups)
    result = [0] * (order+max_offset-min_offset+1)
    for base, offset, moments in groups:
        factor = base**order
        choose = 1
        for j in range(order+1):
            result[j+offset-min_offset] += factor*choose*moments[j]
            if j < order:
                factor //= base
                choose = choose*(order-j)//(j+1)
    assert all(x == 0 for x in result[:-min_offset])
    return result[-min_offset:]


def power_bound(coefficients, threshold):
    """A lower bound after discarding positive power coefficients above order zero."""
    result = 0
    scale = 1
    for coefficient in reversed(coefficients[1:]):
        result += min(0,coefficient)*scale
        scale *= threshold
    return coefficients[0]*scale + result


def bernstein_bound(coefficients, threshold):
    """Exact signs after eps=t/(threshold*(1+t)), with denominators cleared."""
    degree = len(coefficients)-1
    scaled = [c*threshold**(degree-j) for j,c in enumerate(coefficients)]
    for i in range(degree+1):
        choose = 1
        value = 0
        for j in range(i,-1,-1):
            value += choose*scaled[j]
            choose = choose*(degree-j+1)//(i-j+1)
        if value <= 0:
            return False
    return True


def tail_certificate(order, threshold, polynomial=None):
    polynomial = boundary_square() if polynomial is None else polynomial
    assert polynomial[-2, 0, 0, 0, 0, 6, 0, 0] == Q(1,288)
    return sum(tail_charges(polynomial,threshold,order).values()) < Q(1,288)


def prefix_certificate(order, threshold, polynomial=None):
    polynomial = boundary_square() if polynomial is None else polynomial
    groups = moment_groups(polynomial,order-1)
    first_positive = None
    rescued = 0
    for k in range(order):
        coefficients = derivative_polynomial(groups,k)
        while coefficients and not coefficients[-1]:
            coefficients.pop()
        if not coefficients:
            continue
        if first_positive is None:
            first_positive = k
        if power_bound(coefficients,threshold) <= 0:
            if not bernstein_bound(coefficients,threshold):
                return k, rescued
            rescued += 1
    assert first_positive == 18
    return None, rescued


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument('threshold', type=int)
    parser.add_argument('order', type=int)
    parser.add_argument('--tail-only', action='store_true')
    args = parser.parse_args()
    c = boundary_square()
    print('tail', tail_certificate(args.order,args.threshold,c), flush=True)
    if not args.tail_only:
        print('prefix (failed order, number using Bernstein)',
              prefix_certificate(args.order,args.threshold,c), flush=True)
