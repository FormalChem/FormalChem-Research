from fractions import Fraction
from itertools import product

from kernel_sdp import compositions


def centered(x, z, s, t, *, pure=False):
    # Unnormalized h_4(x,s,z,t) - 35*x*s*z*t convention.
    anti = (x-z)**2 * (x+z+s) * (x+z+t)
    commutator = x*z*(x-z)**2
    gram_difference = (x*z-s*s) * (x*z-t*t)
    power_difference = (x-z)**2 * s*t
    # A nonnegative center-dependent coefficient multiplies an outer product.
    first = 0
    if x+z:
        first = ((x-z)/(x+z))**2 * (x+s)*(z+s)*(x+t)*(z+t)/16

    def mixed(c, d):
        if s+t == 0:
            # The simultaneous positive-shift limit is a separate Gram block.
            return c*c*d*d/16
        # Diagonal congruences of the Laplace Gram kernels 1/(s+t)^2
        # and 1/(s+t) on positive nodes. A single zero argument gives zero.
        return (s*t*(s-c)*(t-c)*(s+d)*(t+d)/(4*(s+t)**2)
                + d*s*t*(s-c)*(t-c)/(2*(s+t)))

    if pure:
        p = x+z
        q = (x-z)**2
        polynomial = (3*(s*s-x*z+q/3)*(t*t-x*z+q/3)
                      + 3*q*(s+2*p/3)*(t+2*p/3) + q*(p*p+16*x*z)/3)
    else:
        polynomial = 2*anti + 2*commutator + 5*gram_difference + power_difference
    return polynomial + 32*first + 16*(mixed(x,z) + mixed(z,x))


def schur(x, y, z, w):
    # Rank one on ordered pairs. For PSD B the Schur multiplier is
    # B tensor conjugate(B), with test-vector entries B_ij.
    return 2*(x*x-y*y)*(z*z-w*w)


def coefficient(x, y, z, w, *, pure=False):
    direct = (centered(x, z, y, w, pure=pure) + centered(y, w, z, x, pure=pure))/2
    if pure:
        return direct
    cycle = (x, y, z, w)
    aware = 0
    for order in (cycle, cycle[::-1]):
        for shift in range(4):
            a, b, c, d = order[shift:] + order[:shift]
            aware += schur(b, a, c, d)/8
    return direct + aware


def defect(nodes):
    x, y, z, w = nodes
    return sum(x**i*y**j*z**k*w**l for i, j, k, l in compositions(4, 4)) - 35*x*y*z*w


def verify():
    # The common denominator is (x+z)^2*(y+w)^2. The remaining polynomial
    # has total degree at most 8, so nine nodes per coordinate are sufficient.
    count = 0
    for x, y, z, w in product(map(Fraction, range(1, 10)), repeat=4):
        nodes = (x, y, z, w)
        denominator = (x+z)**2 * (y+w)**2
        assert denominator * coefficient(*nodes) == denominator * defect(nodes)
        assert denominator * coefficient(*nodes, pure=True) == denominator * defect(nodes)
        count += 1
    # The definitions at zero are the common positive-shift limits of the
    # individual kernels, including when an opposite pair is simultaneously zero.
    for nodes in product(map(Fraction, range(4)), repeat=4):
        assert coefficient(*nodes) == defect(nodes)
        assert coefficient(*nodes, pure=True) == defect(nodes)
    return {"case": [4, 4], "forms": ["opposite_vertices", "opposite_vertices_plus_opposite_edges_schur"],
            "cleared_polynomial_degree_bound": 8, "positive_tensor_grid_points": count,
            "nonnegative_rational_grid_points": 4**4, "exact_max_coefficient_residual": "0"}


if __name__ == "__main__":
    import json

    print(json.dumps(verify(), indent=2))
