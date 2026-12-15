"""Symbolic Jacobians and Hurwitz formulas from Vassena, arXiv:2608.27081v2.

Pass parameters as a sequence in the corresponding order below. The paper
uses strictly positive parameters. The algebraic evaluators also accept zero
and negative values for substitutions. Use int or Fraction for exact signs.
"""

from fractions import Fraction
from itertools import combinations, permutations
from math import prod


SPECIES = ("A", "B", "C", "E", "F", "U", "V", "X", "Y")
REDUCED_SPECIES = ("Q1", "Q2", "U", "V", "Y", "X")
PARAMETERS = (
    "a", "b4", "b10", "c", "e1", "e4", "f7", "f10",
    "u2", "u3", "v5", "v6", "x8", "x9", "y11", "y12",
)
MASS_ACTION_PARAMETERS = (
    "xi1", "xi2", "eta1", "eta2", "delta3", "alpha", "gamma", "epsilon",
    "tau1", "tau2", "theta1", "theta2", "e4", "b4",
)


def full_jacobian(parameters):
    """Return the 9 × 9 Jacobian G of §1 in SPECIES order."""
    a, b4, b10, c, e1, e4, f7, f10, u2, u3, v5, v6, x8, x9, y11, y12 = parameters
    return (
        (-a, 0, 0, -e1, 0, u2, 0, 0, y12),
        (0, -b4 - b10, 0, -e4, -f10, u3, v5, x9, y11),
        (0, 0, -c, 0, -f7, 0, v6, x8, 0),
        (-a, -b4, 0, -e1 - e4, 0, u2 + u3, v5 + v6, 0, 0),
        (0, -b10, -c, 0, -f7 - f10, 0, 0, x8 + x9, y11 + y12),
        (a, 0, 0, e1, 0, -u2 - u3, 0, 0, 0),
        (0, b4, 0, e4, 0, 0, -v5 - v6, 0, 0),
        (0, 0, c, 0, f7, 0, 0, -x8 - x9, 0),
        (0, b10, 0, 0, f10, 0, 0, 0, -y11 - y12),
    )


def reduced_jacobian(parameters):
    """Return the 6 × 6 Jacobian G_red of §2 in REDUCED_SPECIES order."""
    a, b4, b10, c, e1, e4, f7, f10, u2, u3, v5, v6, x8, x9, y11, y12 = parameters
    return (
        (0, 0, -u3, 0, y12, 0),
        (0, 0, 0, v6, 0, -x9),
        (a, 0, -a - e1 - u2 - u3, -e1, 0, 0),
        (-b4, -b4, -e4, -b4 - e4 - v5 - v6, -b4, 0),
        (-b10, -b10, 0, -b10, -b10 - f10 - y11 - y12, -f10),
        (0, c, 0, 0, -f7, -c - f7 - x8 - x9),
    )


def _principal_minor(matrix, indices):
    determinant = 0
    ordered_pairs = tuple(combinations(range(len(indices)), 2))
    for columns in permutations(indices):
        inversions = sum(columns[i] > columns[j] for i, j in ordered_pairs)
        term = prod(matrix[row][column] for row, column in zip(indices, columns))
        determinant += (-1) ** inversions * term
    return determinant


def characteristic_coefficients(parameters):
    """Return (c0, ..., c6) of det(lambda I - G_red), in descending degree."""
    matrix = reduced_jacobian(parameters)
    coefficients = [1]
    for degree in range(1, 7):
        minors = (
            _principal_minor(matrix, indices)
            for indices in combinations(range(6), degree)
        )
        coefficients.append((-1) ** degree * sum(minors))
    return tuple(coefficients)


def hurwitz_matrix(coefficients):
    """Return the 6 × 6 Hurwitz matrix H6 of §4 for (c0, ..., c6)."""
    c0, c1, c2, c3, c4, c5, c6 = coefficients
    return (
        (c1, c3, c5, 0, 0, 0),
        (c0, c2, c4, c6, 0, 0),
        (0, c1, c3, c5, 0, 0),
        (0, c0, c2, c4, c6, 0),
        (0, 0, c1, c3, c5, 0),
        (0, 0, c0, c2, c4, c6),
    )


def hurwitz_determinants(coefficients):
    """Return (Delta1, ..., Delta6) by the explicit formulas of §4."""
    c0, c1, c2, c3, c4, c5, c6 = coefficients
    delta1 = c1
    delta2 = c1 * c2 - c0 * c3
    delta3 = c3 * delta2 - c1**2 * c4 + c0 * c1 * c5
    delta4 = (
        c4 * (delta3 - c0 * c1 * c5)
        - c5 * (c2 * delta2 - 2 * c0 * c1 * c4)
        - c0**2 * c5**2
        + c1 * c6 * delta2
    )
    delta5 = c5 * delta4 - c6 * (c3 * delta3 - c1 * c5 * delta2 + c1**3 * c6)
    delta6 = c6 * delta5
    return delta1, delta2, delta3, delta4, delta5, delta6


def is_hurwitz_stable(parameters):
    """Evaluate the pointwise Routh–Hurwitz criterion for G_red."""
    coefficients = characteristic_coefficients(parameters)
    return all(delta > 0 for delta in hurwitz_determinants(coefficients))


def negative_coefficient_parts(parameters):
    """Return (N5, N6) of Eq. (4.3), where c_i = P_i - N_i."""
    a, b4, b10, c, e1, e4, f7, f10, u2, u3, v5, v6, x8, x9, y11, y12 = parameters
    core1 = b4 * c * f10
    core2 = a * b10 * e4
    n5 = v6 * y12 * (core1 + core2)
    n6 = v6 * y12 * (
        (a + e1 + u2 + u3) * core1
        + (c + f7 + x8 + x9) * core2
        + a * c * e4 * f10
    )
    return n5, n6


def certificate_value(parameters):
    """Return T of Lemma 4.4, Eq. (4.10), at the given point."""
    parameters = tuple(parameters)
    coefficients = characteristic_coefficients(parameters)
    c0, c1, c2, c3, c4, c5, c6 = coefficients
    _, delta2, delta3, delta4, _, _ = hurwitz_determinants(coefficients)
    n5, n6 = negative_coefficient_parts(parameters)
    p5, p6 = c5 + n5, c6 + n6
    b1 = c3 * delta3 - c1 * c5 * delta2 + c1**3 * c6
    b2 = p5 * (c2 * delta2 - 2 * c0 * c1 * c4 + c0**2 * (p5 + c5))
    b2 -= c1 * p6 * (c1 * c2 - 2 * c0 * c3)
    return p5 * delta4 - p6 * b1 - n5 * b2


def mass_action_derivatives(rate_constants, concentrations):
    """Return the 16 derivatives for kappa_1..kappa_12 and SPECIES order."""
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12 = rate_constants
    a, b, c, e, f, _, _, _, _ = concentrations
    return (
        k1 * e, k4 * e, k10 * f, k7 * f, k1 * a, k4 * b, k7 * c, k10 * b,
        k2, k3, k5, k6, k8, k9, k11, k12,
    )


def mass_action_steady_state_derivatives(variables):
    """Map the 14 positive variables of Eq. (5.7) to the 16 derivatives."""
    values = (Fraction(value) if isinstance(value, int) else value for value in variables)
    (
        xi1, xi2, eta1, eta2, delta3, alpha, gamma, epsilon,
        tau1, tau2, theta1, theta2, e4, b4,
    ) = values
    delta1 = delta3 * xi1 * (1 + xi2) / (xi2 * (1 + xi1))
    delta4 = eta1 * (1 + eta2) / (eta2 * (1 + eta1))
    u2 = tau1 / (delta1 * (1 + xi1))
    v5 = theta1 / (1 + eta2)
    x8 = theta2 / (delta4 * (1 + eta1))
    y11 = tau2 / (delta3 * (1 + xi2))
    return (
        alpha / delta1, b4, b4 / delta3, gamma / delta4,
        e4 / delta1, e4, epsilon / delta4, epsilon / delta3,
        u2, xi1 * u2, v5, eta2 * v5, x8, eta1 * x8, y11, xi2 * y11,
    )
