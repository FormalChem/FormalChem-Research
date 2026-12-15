"""Exact rational Slater–Condon trial energies for neutral Be to Ne."""
from fractions import Fraction as F
from math import comb, factorial


def moment(n, a):
    return factorial(n) / a**(n + 1)


def overlap(left, right, power):
    return sum(a * b * moment(i + j + power, p + q)
               for a, i, p in left for b, j, q in right)


def derivative(orbital):
    return [(c * (i + 1), i, a) for c, i, a in orbital] + [
        (-c * a, i + 1, a) for c, i, a in orbital]


def triangular(i, a, j, b):
    inner = moment(i, a) - sum(b**k * moment(i + k, a + b) / factorial(k)
                              for k in range(j + 1))
    return moment(j, b) * inner


def product(left, right):
    return [(a * b, i + j + 2, p + q)
            for a, i, p in left for b, j, q in right]


def repulsion(left, right, ell=0, exchange=False):
    if exchange:
        left_product = right_product = product(left, right)
    else:
        left_product, right_product = product(left, left), product(right, right)
    integral = sum(c * d * (triangular(i - ell - 1, a, j + ell, b)
                            + triangular(j - ell - 1, b, i + ell, a))
                   for c, i, a in left_product for d, j, b in right_product)
    return integral / (overlap(left, left, 2) * overlap(right, right, 2))


def one_body(z, orbital, ell):
    du = derivative(orbital)
    numerator = (overlap(du, du, 0) + ell * (ell + 1) * overlap(orbital, orbital, 0)) / 2
    return (numerator - z * overlap(orbital, orbital, 1)) / overlap(orbital, orbital, 2)


def energy(z, a, b, d):
    s1 = [(F(1), 0, a)]
    s2 = [(F(1), 1, b)]
    projection = overlap(s1, s2, 2) / overlap(s1, s1, 2)
    s2.append((-projection, 0, a))
    p = [(F(1), 1, d)]
    energy_core = (2 * (one_body(z, s1, 0) + one_body(z, s2, 0))
                   + repulsion(s1, s1) + repulsion(s2, s2) + 4 * repulsion(s1, s2)
                   - 2 * repulsion(s1, s2, exchange=True))
    n_p = z - 4
    same_spin = comb(min(n_p, 3), 2) + comb(max(n_p - 3, 0), 2)
    return (energy_core + n_p * (one_body(z, p, 1)
                                + 2 * (repulsion(s1, p) + repulsion(s2, p))
                                - (repulsion(s1, p, 1, True) + repulsion(s2, p, 1, True)) / 3)
            + comb(n_p, 2) * repulsion(p, p)
            - F(same_spin, 5) * repulsion(p, p, 2))


PARAMETERS = {
    4: ("4", "1", "1"),
    5: ("4.7", "1.3", "1.2"),
    6: ("5.7", "1.6", "1.6"),
    7: ("6.7", "1.9", "1.9"),
    8: ("7.7", "2.25", "2.2"),
    9: ("8.7", "2.6", "2.55"),
    10: ("9.7", "2.9", "2.9"),
}


def neutral(z):
    return energy(z, *map(F, PARAMETERS[z]))


if __name__ == "__main__":
    for charge in PARAMETERS:
        upper = neutral(charge)
        print(charge, float(upper), upper)
