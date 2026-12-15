"""Dyadic interval arithmetic and scalar Taylor supports for exact replay."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt
from types import MappingProxyType
from typing import Callable, Mapping

BITS = 160


def _ceildiv(a: int, b: int) -> int:
    return -((-a) // b)


@dataclass(frozen=True, slots=True)
class Interval:
    """Closed interval with integer endpoints in units of 2**-bits."""

    lo: int
    hi: int
    bits: int = BITS

    def __post_init__(self):
        if not all(isinstance(x, int) for x in (self.lo, self.hi, self.bits)):
            raise TypeError("dyadic endpoints and precision must be integers")
        if self.bits < 0 or self.lo > self.hi:
            raise ValueError("invalid dyadic interval")

    @property
    def unit(self) -> int:
        return 1 << self.bits

    @classmethod
    def rational(cls, lo: F, hi: F | None = None, bits: int = BITS) -> "Interval":
        lo, hi = F(lo), F(lo if hi is None else hi)
        if lo > hi:
            raise ValueError("reversed rational interval")
        return cls((lo.numerator << bits) // lo.denominator,
                   _ceildiv(hi.numerator << bits, hi.denominator), bits)

    from_fraction = rational

    def bounds(self) -> tuple[F, F]:
        return F(self.lo, self.unit), F(self.hi, self.unit)

    to_fractions = bounds

    def _coerce(self, other):
        if isinstance(other, Interval):
            if self.bits != other.bits:
                raise ValueError("interval precisions differ")
            return other
        if isinstance(other, (int, F)):
            return Interval.rational(other, bits=self.bits)
        return NotImplemented

    def __neg__(self):
        return Interval(-self.hi, -self.lo, self.bits)

    def __add__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return NotImplemented
        return Interval(self.lo + other.lo, self.hi + other.hi, self.bits)

    __radd__ = __add__

    def __sub__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return NotImplemented
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            return self.scale(other)
        other = self._coerce(other)
        if other is NotImplemented:
            return NotImplemented
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        return Interval(min(products) >> self.bits,
                        _ceildiv(max(products), self.unit), self.bits)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self._coerce(other)
        if other is NotImplemented:
            return NotImplemented
        return self * other.reciprocal()

    def scale(self, n: int) -> "Interval":
        a, b = self.lo * n, self.hi * n
        return Interval(min(a, b), max(a, b), self.bits)

    def half(self) -> "Interval":
        return Interval(self.lo // 2, _ceildiv(self.hi, 2), self.bits)

    def square(self) -> "Interval":
        a, b = self.lo ** 2, self.hi ** 2
        low = 0 if self.lo <= 0 <= self.hi else min(a, b)
        return Interval(low >> self.bits, _ceildiv(max(a, b), self.unit), self.bits)

    def reciprocal(self) -> "Interval":
        if self.lo <= 0 <= self.hi:
            raise ValueError("denominator contains zero")
        scale = 1 << (2 * self.bits)
        return Interval(scale // self.hi, _ceildiv(scale, self.lo), self.bits)

    def inverse_power(self, n: int) -> "Interval":
        if self.lo <= 0 or n < 1:
            raise ValueError("inverse power requires a positive interval and exponent")
        scale = 1 << ((n + 1) * self.bits)
        return Interval(scale // self.hi ** n, _ceildiv(scale, self.lo ** n), self.bits)

    def sqrt(self) -> "Interval":
        if self.lo < 0:
            raise ValueError("negative radicand")
        high = self.hi << self.bits
        hi = isqrt(high)
        return Interval(isqrt(self.lo << self.bits), hi + (hi * hi < high), self.bits)

    def magnitude(self) -> int:
        return max(-self.lo, self.hi)

    def midpoint(self) -> "Interval":
        middle = (self.lo + self.hi) // 2
        return Interval(middle, middle, self.bits)

    def exp(self) -> "Interval":
        """Enclose exp by monotonicity, Taylor at a reduced point, and squaring."""
        guard = max(192, self.bits + 32)
        shift = guard - self.bits
        lower = _exp_point(self.lo, self.bits, guard)
        upper = lower if self.lo == self.hi else _exp_point(self.hi, self.bits, guard)
        return Interval(lower.lo >> shift, _ceildiv(upper.hi, 1 << shift), self.bits)


def _exp_point(x: int, bits: int, guard: int) -> Interval:
    if x < 0:
        return _exp_point(-x, bits, guard).reciprocal()

    unit = 1 << guard
    if x == 0:
        return Interval(unit, unit, guard)

    # Choose k with 16*x <= 2**(bits+k). Only the reduced argument
    # is rounded here. Its upper dyadic endpoint remains <= 1/16.
    k = max(0, (16 * x - 1).bit_length() - bits)
    shift = guard - bits - k
    if shift >= 0:
        y_lo = y_hi = x << shift
    else:
        divisor = 1 << -shift
        y_lo, y_hi = x // divisor, _ceildiv(x, divisor)

    lo = hi = term_lo = term_hi = unit
    for j in range(1, 29):
        denominator = j * unit
        term_lo = term_lo * y_lo // denominator
        term_hi = _ceildiv(term_hi * y_hi, denominator)
        lo += term_lo
        hi += term_hi
    # exp(z) < 2 for 0 <= z <= 1/16, so the Lagrange tail is
    # at most 2*y**29/29!. All positive terms were rounded outwards.
    hi += _ceildiv(2 * term_hi * y_hi, 29 * unit)
    result = Interval(lo, hi, guard)
    for _ in range(k):
        result = result.square()
    return result


@dataclass(frozen=True, slots=True)
class Jet:
    """An interval value with sparse first derivatives indexed by variable."""

    value: Interval
    derivatives: Mapping[int, Interval]

    def __post_init__(self):
        object.__setattr__(self, "derivatives", MappingProxyType({
            i: entry for i, entry in self.derivatives.items() if entry.lo or entry.hi
        }))

    def _merge(self, other, left_scale, right_scale):
        zero = Interval(0, 0, self.value.bits)
        return {
            i: self.derivatives.get(i, zero) * left_scale
            + other.derivatives.get(i, zero) * right_scale
            for i in self.derivatives.keys() | other.derivatives.keys()
        }

    def __add__(self, other):
        return Jet(self.value + other.value, self._merge(other, 1, 1))

    def __sub__(self, other):
        return Jet(self.value - other.value, self._merge(other, 1, -1))

    def __mul__(self, other):
        return Jet(self.value * other.value, self._merge(other, other.value, self.value))

    def map(self, value: Interval, derivative: Interval | int) -> "Jet":
        return Jet(value, {i: derivative * g for i, g in self.derivatives.items()})

    def scale(self, n: int) -> "Jet":
        return self.map(self.value.scale(n), n)

    def half(self) -> "Jet":
        return self.map(self.value.half(), Interval.rational(F(1, 2), bits=self.value.bits))

    def square(self) -> "Jet":
        return self.map(self.value.square(), 2 * self.value)

    def reciprocal(self) -> "Jet":
        inv = self.value.reciprocal()
        return self.map(inv, -inv.square())

    def sqrt(self) -> "Jet":
        r = self.value.sqrt()
        return self.map(r, r.reciprocal().half())

    def exp(self) -> "Jet":
        value = self.value.exp()
        return self.map(value, value)


Linear = tuple[F, F]
Quadratic = tuple[F, F, F]
IntervalFunction = Callable[[Interval], Interval]


@dataclass(frozen=True, slots=True)
class TaylorBounds:
    """Coefficient tuples in ascending monomial order."""

    lower: Quadratic
    upper: Quadratic
    lower_linear: Linear | None
    upper_linear: Linear | None


def _quadratic_bounds(f_lo, f_hi, df_lo, df_hi, c_lo, c_hi, q_lo, q_hi, t):
    slope = (df_lo + df_hi) / 2
    loss = (df_hi - df_lo) / 2 * max(t - q_lo, q_hi - t)

    def expand(value, curvature):
        return (value - slope * t + curvature * t * t,
                slope - 2 * curvature * t, curvature)

    def secant(row):
        a0, a1, a2 = row
        return a0 - a2 * q_lo * q_hi, a1 + a2 * (q_lo + q_hi)

    lower, upper = expand(f_lo - loss, c_lo), expand(f_hi + loss, c_hi)
    return TaylorBounds(lower, upper, secant(lower) if c_lo < 0 else None,
                        secant(upper) if c_hi > 0 else None)


def taylor_quadratic_bounds(
    f_iv: IntervalFunction, df_iv: IntervalFunction, d2f_iv: IntervalFunction,
    q_lo: F, q_hi: F, t: F, slices: int = 32,
) -> TaylorBounds:
    """Bound f on the box using interval derivatives and the Taylor integral."""
    q_lo, q_hi, t = F(q_lo), F(q_hi), F(t)
    if not q_lo <= t <= q_hi or slices < 1:
        raise ValueError("invalid Taylor box, center or slice count")
    center = Interval.rational(t)
    f_lo, f_hi = f_iv(center).bounds()
    df_lo, df_hi = df_iv(center).bounds()
    step = (q_hi - q_lo) / slices
    grid = [q_lo + i * step for i in range(slices + 1)]
    curvatures = [d2f_iv(Interval.rational(a, b)).bounds() for a, b in zip(grid, grid[1:])]
    return _quadratic_bounds(f_lo, f_hi, df_lo, df_hi,
                             min(a for a, _ in curvatures) / 2,
                             max(b for _, b in curvatures) / 2, q_lo, q_hi, t)
