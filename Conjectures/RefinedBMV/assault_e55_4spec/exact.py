from math import lcm


def pivot_signs(matrix):
    """Fraction-free Schur complements of a symmetric rational matrix."""
    scale = lcm(*(value.denominator for row in matrix for value in row))
    work = [[int(value * scale) for value in row] for row in matrix]
    signs = []
    previous = 1
    for i, row in enumerate(work):
        pivot = row[i]
        if pivot < 0 or (pivot == 0 and any(row[i+1:])):
            return None
        signs.append(int(bool(pivot)))
        if not pivot:
            continue
        for j in range(i + 1, len(work)):
            for k in range(j, len(work)):
                numerator = pivot * work[j][k] - row[j] * row[k]
                value, remainder = divmod(numerator, previous)
                assert remainder == 0
                work[j][k] = value
        previous = pivot
    return signs


class RationalPolynomial:
    """Small univariate polynomials used when python-flint is unavailable."""

    def __init__(self, coefficients=()):
        from fractions import Fraction
        values = list(map(Fraction, coefficients))
        while values and not values[-1]:
            values.pop()
        self.coefficients = tuple(values)

    @staticmethod
    def coerce(value):
        return value if isinstance(value, RationalPolynomial) else RationalPolynomial([value])

    def degree(self):
        return len(self.coefficients) - 1

    def __getitem__(self, index):
        return self.coefficients[index] if index < len(self.coefficients) else 0

    def __bool__(self):
        return bool(self.coefficients)

    def __eq__(self, other):
        return self.coefficients == self.coerce(other).coefficients

    def __add__(self, other):
        other = self.coerce(other)
        return RationalPolynomial(self[i] + other[i] for i in range(max(self.degree(), other.degree())+1))

    __radd__ = __add__

    def __mul__(self, other):
        other = self.coerce(other)
        if not self or not other:
            return RationalPolynomial()
        values = [0] * (self.degree() + other.degree() + 1)
        for i, a in enumerate(self.coefficients):
            if a:
                for j, b in enumerate(other.coefficients):
                    if b:
                        values[i+j] += a*b
        return RationalPolynomial(values)

    __rmul__ = __mul__

    def __neg__(self):
        return RationalPolynomial(-c for c in self.coefficients)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) + (-self)

    def __pow__(self, power):
        result = RationalPolynomial([1])
        for _ in range(power):
            result *= self
        return result

    def __call__(self, value):
        result = 0
        for coefficient in reversed(self.coefficients):
            result = result * value + coefficient
        return self.coerce(result) if isinstance(value, RationalPolynomial) else result
