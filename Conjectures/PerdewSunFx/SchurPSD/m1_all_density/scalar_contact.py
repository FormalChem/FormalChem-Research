"""Compute the scalar LLS majorant and a contact-measure variation."""

from fractions import Fraction
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar


SWITCH = 3 / 8


def contact_a(t):
    return 3 * (1+t+t*t) / (3+7*t+7*t*t+7*t**3)


def contact_derivative(t):
    a = contact_a(t)
    logarithmic = ((1+2*t)/(1+t+t*t)
                   - (7+14*t+21*t*t)/(3+7*t+7*t*t+7*t**3))
    return a * logarithmic


def contact_b(a):
    if a <= SWITCH:
        return a
    t = brentq(lambda t: contact_a(t)-a, 0, 1, xtol=1e-14)
    return a*t


def theta(a, b):
    return (a*b)**3 * (1-a-b)


def majorant(a):
    b = contact_b(a)
    return theta(a, b) - theta(b, b)/2


def bump(b):
    lo, hi = 0.365, 0.37
    x = (b-lo)/(hi-lo)
    return 16*(x*(1-x))**2 if 0 < x < 1 else 0


def perturbation_rate():
    # t maps the high contact a to the low contact b. Both integrals use
    # the exact weight u^-5 in the LLS objective.
    tlo = brentq(lambda t: t*contact_a(t)-.365, 0, 1)
    thi = brentq(lambda t: t*contact_a(t)-.37, 0, 1)
    plus = quad(lambda x: bump(x)/x**5, .365, .37)[0]
    minus = quad(lambda t: -bump(t*contact_a(t)) * contact_derivative(t) / contact_a(t)**5, tlo, thi)[0]
    return 4*np.pi*(plus-minus)


def perturbed_majorant(a, epsilon):
    if a <= SWITCH:
        return majorant(a)+epsilon*bump(a)
    intervals = (0, .365, .37, SWITCH)
    objective = lambda b: theta(a,b) - theta(b,b)/2 - epsilon*bump(b)
    interior = [-minimize_scalar(lambda b: -objective(b), bounds=(l,r), method="bounded",
                                 options={"xatol": 1e-14}).fun
                for l,r in zip(intervals,intervals[1:])]
    return max(0., *interior, *(objective(b) for b in intervals))


def main():
    t = Fraction(1)
    derivative = contact_derivative(t)
    a = contact_a(t)
    ratio = t**5*(-derivative)/(a+t*derivative)
    print(f"contact marginal ratio as a approaches 3/8 from above: {ratio}")
    j = 4*np.pi*quad(lambda a: majorant(a)/a**5, 0, 1, points=[SWITCH], epsabs=1e-12)[0]
    print(f"LLS explicit scalar majorant J={j:.12f}; C={1.5*(2*j)**(1/3):.12f}")
    print(f"first-order change of J: {perturbation_rate():.12f}")
    epsilon = 1e-9
    high = sorted(contact_a(brentq(lambda t: t*contact_a(t)-b, 0, 1)) for b in (.365, .37))
    difference = lambda a: (perturbed_majorant(a, epsilon)-majorant(a))/a**5
    delta_j = 4*np.pi*(quad(difference, .365, .37, epsabs=1e-16)[0]
                        + quad(difference, *high, epsabs=1e-16)[0])
    refined = j + delta_j
    print(f"perturbed scalar majorant J={refined:.12f}; C={1.5*(2*refined)**(1/3):.12f}")


if __name__ == "__main__":
    main()
