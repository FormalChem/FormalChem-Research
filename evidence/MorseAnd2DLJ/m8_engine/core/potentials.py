"""Certified pair potentials in squared distance q = r**2."""

from abc import ABC, abstractmethod
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from typing import Literal

from .interval160 import BITS, Interval, Linear, TaylorBounds, _quadratic_bounds, taylor_quadratic_bounds


@dataclass(frozen=True, slots=True)
class ScalarEnvelope:
    """Bound output by a polynomial in argument, using ascending coefficients."""

    output: Literal["u", "w", "energy", "tau", "gamma"]
    argument: Literal["q", "u"]
    sense: Literal["lower", "upper"]
    coefficients: tuple[F, ...]


def _taylor_rows(name, bounds: TaylorBounds):
    for sense, quadratic, linear in (
        ("lower", bounds.lower, bounds.lower_linear),
        ("upper", bounds.upper, bounds.upper_linear),
    ):
        yield ScalarEnvelope(name, "q", sense, quadratic)
        if linear is not None:
            yield ScalarEnvelope(name, "q", sense, linear)


def _secant(lo, hi, f_lo, f_hi) -> Linear:
    if lo == hi:
        return max(f_lo, f_hi), F(0)
    slope = (f_hi - f_lo) / (hi - lo)
    return f_lo - slope * lo, slope


def _convex_rows(q_lo, q_hi, u_iv, du_iv):
    u_max = u_iv(q_lo).bounds()[1]
    u_min_lower, u_min_upper = u_iv(q_hi).bounds()
    for t in sorted({q_lo, q_hi, (q_lo + q_hi) / 2}):
        value = u_iv(t).bounds()[0]
        dlo, dhi = du_iv(t).bounds()
        slope = (dlo + dhi) / 2
        padding = (dhi - dlo) / 2 * max(t - q_lo, q_hi - t)
        yield ScalarEnvelope("u", "q", "lower", (value - slope * t - padding, slope))
    yield ScalarEnvelope("u", "q", "upper", _secant(q_lo, q_hi, u_max, u_min_upper))

    for t in sorted({u_min_lower, u_max, (u_min_lower + u_max) / 2}):
        yield ScalarEnvelope("w", "u", "lower", (-t * t, 2 * t))
    yield ScalarEnvelope("w", "u", "upper",
                         (-u_min_lower * u_max, u_min_lower + u_max))


class PotentialSpec(ABC):
    """Pair potential with minimum -1 at r=1 and gamma(q)*q = tau(q)."""

    @abstractmethod
    def energy_interval(self, q: Interval) -> Interval:
        """Outward enclosure of V(q)."""

    def energy_range(self, q_lo: F, q_hi: F) -> tuple[F, F]:
        q_lo, q_hi = _box(q_lo, q_hi)
        left = self.energy_interval(Interval.rational(q_lo)).bounds()
        right = self.energy_interval(Interval.rational(q_hi)).bounds()
        return (F(-1) if q_lo <= 1 <= q_hi else min(left[0], right[0]),
                max(left[1], right[1]))

    @abstractmethod
    def virial_interval(self, q: Interval) -> Interval:
        """Outward enclosure of the stationary virial contribution tau(q)."""

    @abstractmethod
    def gamma_interval(self, q: Interval) -> Interval:
        """Outward enclosure of the stationary force coefficient gamma(q)."""

    @abstractmethod
    def radial_hessian_intervals(self, q: Interval) -> tuple[Interval, Interval, Interval]:
        """Return a, radial eigenvalue, b with Hessian a*I + b*delta*delta.T."""

    @abstractmethod
    def envelopes(self, q_lo: F, q_hi: F) -> tuple[ScalarEnvelope, ...]:
        """Return exact rational bounds on the physical scalar and lifted variables."""

    def linear_and_quadratic_envelopes(self, q_lo: F, q_hi: F) -> tuple[ScalarEnvelope, ...]:
        return self.envelopes(q_lo, q_hi)

    def _radial_energy(self, point: Interval) -> Interval:
        return self.energy_interval(point.square())

    def _root_bracket(self, level: F, short: bool) -> Interval:
        if level == -1:
            return Interval.rational(1)
        # Increase precision for levels close to -1 or 0 so the comparison
        # can still distinguish the level from the potential's limiting values.
        bits = BITS + 32
        for scale in (level + 1, abs(level)):
            if scale:
                bits = max(bits, scale.denominator.bit_length() - scale.numerator.bit_length() + 32)
        one = 1 << bits
        threshold = Interval.rational(level, bits=bits)

        def side(r):
            value = self._radial_energy(Interval(r, r, bits))
            if value.hi <= threshold.lo:
                return -1
            if value.lo >= threshold.hi:
                return 1
            return 0

        lo, hi = (0, one) if short else (one, 2 * one)
        while not short and side(hi) != 1:
            hi *= 2
        # On the decreasing branch, clip an absent positive root to zero.
        increasing = -1 if short else 1
        while hi - lo > 1 << (bits - BITS - 2):
            width = hi - lo
            for point in (lo + width // 2, lo + width // 4, hi - width // 4):
                sign = side(point)
                if sign == increasing:
                    hi = point
                    break
                if sign == -increasing:
                    lo = point
                    break
            else:
                # Indeterminate comparisons preserve the last certified bracket.
                break
        return Interval.rational(F(lo, one), F(hi, one))

    def short_root_bracket(self, energy: F) -> Interval:
        """Bracket the r<=1 root of V(r**2)=energy, clipped at zero."""
        energy = F(energy)
        if energy < -1:
            raise ValueError("energy below the pair minimum")
        return self._root_bracket(energy, short=True)

    def weak_edge_root_brackets(self, tau: F) -> tuple[Interval, Interval]:
        tau = F(tau)
        if not 0 < tau < 1:
            raise ValueError("weak-edge threshold must lie in (0, 1)")
        return self.short_root_bracket(-tau), self._root_bracket(-tau, short=False)

    def weak_edge_roots(self, tau: F) -> tuple[F, F]:
        """Return r_short_hi and r_weak_lo for directed distance comparisons.

        Use the weak root's upper endpoint from weak_edge_root_brackets
        for a conservative upper box bound on strong edges.
        """
        short, weak = self.weak_edge_root_brackets(tau)
        return short.bounds()[1], weak.bounds()[0]


def _box(lo, hi):
    lo, hi = F(lo), F(hi)
    if not 0 < lo <= hi:
        raise ValueError("squared distance box must be positive and ordered")
    return lo, hi


def _require_positive(q):
    if q.lo <= 0:
        raise ValueError("squared distance interval must be strictly positive")


@dataclass(frozen=True, slots=True)
class LJSpec(PotentialSpec):
    def energy_interval(self, q: Interval) -> Interval:
        return (q.inverse_power(3) - 1).square() - 1

    def virial_interval(self, q: Interval) -> Interval:
        u = q.inverse_power(3)
        return 2 * u * (u - 1)

    def gamma_interval(self, q: Interval) -> Interval:
        return 2 * q.inverse_power(4) * (q.inverse_power(3) - 1)

    def radial_hessian_intervals(self, q: Interval) -> tuple[Interval, Interval, Interval]:
        u = q.inverse_power(3)
        a = 12 * q.inverse_power(4) * (1 - u)
        parallel = 12 * q.inverse_power(4) * (13 * u - 7)
        b = 24 * q.inverse_power(5) * (7 * u - 4)
        return a, parallel, b

    def envelopes(self, q_lo: F, q_hi: F) -> tuple[ScalarEnvelope, ...]:
        q_lo, q_hi = _box(q_lo, q_hi)

        def u(q):
            return Interval.rational(q ** -3)

        def du(q):
            return Interval.rational(-3 * q ** -4)

        rows = list(_convex_rows(q_lo, q_hi, u, du))
        for name, terms in (
            ("energy", ((6, 1), (3, -2))),
            ("tau", ((6, 2), (3, -2))),
            ("gamma", ((7, 2), (4, -2))),
        ):
            for t in sorted({q_lo, (q_lo + q_hi) / 2, q_hi}):
                rows.extend(_taylor_rows(name, _inverse_power_bounds(terms, q_lo, q_hi, t)))
        return tuple(rows)


def _inverse_power_bounds(terms, lo, hi, t) -> TaylorBounds:
    # T6-A's exact second divided difference for q**-n is a polynomial in 1/q.
    value = sum(c * t ** -n for n, c in terms)
    slope = sum(-n * c * t ** (-n - 1) for n, c in terms)
    coefficients = [sum(c * (n + 1 - j) * t ** (j - n - 2)
                        for n, c in terms if n >= j)
                    for j in range(max(n for n, _ in terms) + 1)]
    coefficients[0] = F(0)
    coefficients = tuple(Interval.rational(c) for c in reversed(coefficients))
    step = (hi - lo) / 32
    curvatures = []
    for i in range(32):
        x = Interval.rational(lo + i * step, lo + (i + 1) * step).reciprocal()
        remainder = coefficients[0]
        for c in coefficients[1:]:
            remainder = remainder * x + c
        curvatures.append(remainder.bounds())
    return _quadratic_bounds(value, value, slope, slope, min(a for a, _ in curvatures),
                             max(b for _, b in curvatures), lo, hi, t)


@dataclass(frozen=True, slots=True)
class MorseSpec(PotentialSpec):
    rho: F

    def __post_init__(self):
        rho = F(self.rho)
        if rho <= 0:
            raise ValueError("Morse rho must be positive")
        object.__setattr__(self, "rho", rho)

    def _u(self, r: Interval) -> Interval:
        return ((1 - r) * self.rho).exp()

    def u_interval(self, q: Interval) -> Interval:
        _require_positive(q)
        return self._u(q.sqrt())

    def u_second_interval(self, q: Interval) -> Interval:
        _require_positive(q)
        r = q.sqrt()
        inv = r.inverse_power(3)
        return (self._u(r) * (self.rho * r + 1) * self.rho * inv).half().half()

    def _radial_energy(self, point: Interval) -> Interval:
        return (self._u(point) - 1).square() - 1

    def energy_interval(self, q: Interval) -> Interval:
        _require_positive(q)
        return self._radial_energy(q.sqrt())

    def virial_interval(self, q: Interval) -> Interval:
        _require_positive(q)
        r = q.sqrt()
        u = self._u(r)
        return r * u * (u - 1)

    def gamma_interval(self, q: Interval) -> Interval:
        _require_positive(q)
        r = q.sqrt()
        u = self._u(r)
        return r.reciprocal() * u * (u - 1)

    def radial_hessian_intervals(self, q: Interval) -> tuple[Interval, Interval, Interval]:
        _require_positive(q)
        r = q.sqrt()
        u = self._u(r)
        w = u.square()
        a = 2 * self.rho * r.reciprocal() * u * (1 - u)
        parallel = 2 * self.rho ** 2 * u * (2 * u - 1)
        b = 2 * self.rho * r.inverse_power(3) * (
            (2 * self.rho * r + 1) * w - (self.rho * r + 1) * u
        )
        return a, parallel, b

    def envelopes(self, q_lo: F, q_hi: F) -> tuple[ScalarEnvelope, ...]:
        q_lo, q_hi = _box(q_lo, q_hi)
        t = (q_lo + q_hi) / 2

        @lru_cache(maxsize=40)
        def radial(q):
            _require_positive(q)
            r = q.sqrt()
            u = self._u(r)
            w = u.square()
            s = u * (u - 1)
            ds = self.rho * (u - 2 * w)
            d2s = self.rho ** 2 * (4 * w - u)
            return r, u, s, ds, d2s

        def u(q):
            return radial(Interval.rational(q))[1]

        def du(q):
            r, u, *_ = radial(Interval.rational(q))
            return (-self.rho * u * r.reciprocal()).half()

        def energy(q):
            return (radial(q)[1] - 1).square() - 1

        def tau(q):
            r, _, s, _, _ = radial(q)
            return r * s

        def dtau(q):
            r, _, s, ds, _ = radial(q)
            return (r.reciprocal() * s + ds).half()

        def d2tau(q):
            r, _, s, ds, d2s = radial(q)
            return (-r.inverse_power(3) * s + r.inverse_power(2) * ds
                    + r.reciprocal() * d2s).half().half()

        def gamma(q):
            r, _, s, _, _ = radial(q)
            return r.reciprocal() * s

        def dgamma(q):
            r, _, s, ds, _ = radial(q)
            return (r.inverse_power(2) * ds - r.inverse_power(3) * s).half()

        def d2gamma(q):
            r, _, s, ds, d2s = radial(q)
            return (3 * r.inverse_power(5) * s - 3 * r.inverse_power(4) * ds
                    + r.inverse_power(3) * d2s).half().half()

        rows = list(_convex_rows(q_lo, q_hi, u, du))
        for name, f, df, d2f in (
            ("energy", energy, lambda q: -self.rho * gamma(q), lambda q: -self.rho * dgamma(q)),
            ("tau", tau, dtau, d2tau),
            ("gamma", gamma, dgamma, d2gamma),
        ):
            rows.extend(_taylor_rows(name, taylor_quadratic_bounds(f, df, d2f, q_lo, q_hi, t)))
        return tuple(rows)
