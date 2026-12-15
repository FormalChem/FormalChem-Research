"""Search log-curvature monotonicity and weight candidates using scalar arithmetic."""

from itertools import accumulate
from math import comb, exp, sqrt
from random import Random


ORDERS = ((0, 0), (0, 1), (1, 0), (0, 2), (1, 1), (2, 0), (1, 2), (2, 1))


def jets(n, root_a, root_b, *, shell=False):
    """Differentiate in x = -log(a), y = -log(b) through the required orders."""
    r = type(root_a)(n) / 3
    a, b = root_a**3, root_b**3
    ap = [a**i for i in range(n + 1)]
    bp = [b**j for j in range(n + 1)]
    central = (3*n if shell else comb(n + 2, 2)) * (root_a * root_b)**n
    # Reversed prefix sums give the inner complete-polynomial sums in linear time.
    inner = [list(accumulate((-j)**k * bp[j] for j in range(n + 1)))[::-1]
             for k in range(3)]
    if shell:
        indices = [(i, 0) for i in range(n + 1)]
        indices += [(0, j) for j in range(1, n + 1)]
        indices += [(i, n-i) for i in range(1, n)]
        return {
            (p, q): sum((-i)**p * (-j)**q * ap[i] * bp[j] for i,j in indices)
            - (-r)**(p + q) * central
            for p,q in ORDERS
        }
    return {
        (p, q): sum((-i)**p * ap[i] * inner[q][i] for i in range(n + 1))
        - (-r)**(p + q) * central
        for p, q in ORDERS
    }


def diagonal(n, root, reverse=False, *, shell=False):
    """Value and first two log derivatives of D(a,a,1) or D(a,1,1)."""
    a = root**3
    scale = type(root)(n) / 3
    center = (3*n if shell else comb(n + 2, 2)) * root**(n if reverse else 2*n)
    mean = scale if reverse else 2*scale
    values = [
        (n + 1 - j if reverse else j + 1) * a**j for j in range(n + 1)
    ]
    if shell:
        weights = [1] + [2]*(n-1) + [n+1]
        if reverse:
            weights.reverse()
        values = [weight * a**j for j,weight in enumerate(weights)]
    return tuple(
        sum((-j)**k * values[j] for j in range(n + 1)) - (-mean)**k * center
        for k in range(3)
    )


def log_sqrt(diag):
    value, first, second = diag
    slope = first / (2 * value)
    return slope, second / (2 * value) - 2 * slope**2


def diagnostics(n, root_a, root_b, *, shell=False):
    """Return each candidate as u + v*sqrt(Q), with nonnegativity predicted."""
    d = jets(n, root_a, root_b, shell=shell)
    A, B = diagonal(n, root_a, shell=shell), diagonal(n, root_b, shell=shell)
    l_x, l_x_prime = log_sqrt(A)
    l_y, l_y_prime = log_sqrt(B)
    h = type(root_a)(n) / 2
    d_v = d[1, 0] + d[0, 1]
    d_yv = d[1, 1] + d[0, 2]
    z = d_yv + h * (d_v + d[0, 1]) + h**2 * d[0, 0]
    z_x = d[2, 1] + d[1, 2] + h * (d[2, 0] + 2*d[1, 1]) + h**2 * d[1, 0]
    v = (l_x + l_y + h) * (l_y + h) + l_y_prime
    v_x = l_x_prime * (l_y + h)
    results = {
        "curvature": (z, -v),
        "raw_dx": (z_x, -(v_x + l_x*v)),
        "normalized_dx": (z_x - l_x*z, -v_x),
        "rho_decreasing": (v*z_x - (v_x + l_x*v)*z, 0),
    }
    for denominator in (12, 6, 3, 2):
        shift = type(root_a)(n) / denominator
        results[f"dx_exp_{denominator}"] = (z_x + shift*z, -(v_x + (l_x + shift)*v))
    ratio_root = root_a / root_b
    # w(s) = s^(n/2) k(log(s/c)); slope is d/dlog(s/c) log(k).
    weights = {
        "diagonal_weight": (l_x, log_sqrt(diagonal(n, ratio_root, shell=shell))[0]),
        "reverse_weight": (
            log_sqrt(diagonal(n, root_a, reverse=True, shell=shell))[0],
            log_sqrt(diagonal(n, ratio_root, reverse=True, shell=shell))[0],
        ),
        "gap_weight": (
            root_a**3 / (1 - root_a**3),
            ratio_root**3 / (1 - ratio_root**3),
        ),
    }
    for label, (at_x, at_gap) in weights.items():
        v_shift = h - at_x
        y_shift = h + at_gap
        poly = d_yv + v_shift * d[0, 1] + y_shift * d_v + v_shift * y_shift * d[0, 0]
        geom = (l_x + l_y + v_shift) * (l_y + y_shift) + l_y_prime
        results[label] = (poly, -geom)
    return A[0]*B[0], results


def scan():
    random = Random(46)
    witnesses = {}
    for n in (1, 2, 3, 4, 8, 16, 32, 96, 192):
        for _ in range(180):
            x, y = sorted(exp(random.uniform(-5, 3))/n for _ in range(2))[::-1]
            a, b = exp(-x/3), exp(-y/3)
            Q, values = diagnostics(n, a, b)
            for name, (u, v) in values.items():
                margin = u + v*sqrt(Q)
                if margin < -1e-8 * (abs(u) + abs(v)*sqrt(Q)):
                    old = witnesses.setdefault(name, {})
                    old.setdefault(n, (a, b, margin))
    for name, examples in sorted(witnesses.items()):
        print(name, examples)


if __name__ == "__main__":
    scan()
