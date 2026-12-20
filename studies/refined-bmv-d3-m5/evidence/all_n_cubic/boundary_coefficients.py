"""Exact gap coefficients of the squared certificate at C=0, S=1."""
import argparse
import json
from fractions import Fraction
from math import comb, factorial
from pathlib import Path


def add(*polynomials):
    result = [0] * max(map(len, polynomials))
    for polynomial in polynomials:
        for i, coefficient in enumerate(polynomial):
            result[i] += coefficient
    return result


def scale(k, polynomial):
    return [k * coefficient for coefficient in polynomial]


def packed_product(a, b):
    max_bits = sum(max(abs(coefficient).bit_length() for coefficient in poly)
                   for poly in (a, b))
    width = max(1, (max_bits + min(len(a), len(b)).bit_length() + 7) // 8)

    def encode(coefficients):
        return int.from_bytes(b"".join(x.to_bytes(width, "little") for x in coefficients),
                              "little")

    ap, an = encode(max(x, 0) for x in a), encode(max(-x, 0) for x in a)
    bp, bn = encode(max(x, 0) for x in b), encode(max(-x, 0) for x in b)
    length = (len(a) + len(b) - 1) * width
    plus = (ap * bp + an * bn).to_bytes(length, "little")
    minus = (an * bp + ap * bn).to_bytes(length, "little")
    return [int.from_bytes(plus[i:i+width], "little") - int.from_bytes(minus[i:i+width], "little")
            for i in range(0, length, width)]


def binomial_poly(degree, cap):
    return [comb(degree, i) for i in range(min(degree, cap) + 1)]


def boundary_coefficients(n, root, cap=None, product=packed_product, gamma=Fraction(1, 2)):
    m = root * n
    assert m % 3 == 0
    count = comb(n + 2, 2)
    series_cap = 8 * m if cap is None else cap + 6
    t_powers = [binomial_poly(m - root * i, series_cap) for i in range(n + 1)]
    central = binomial_poly(m // 3, series_cap)
    b = add(*(scale(i + 1, poly) for i, poly in enumerate(t_powers)), scale(-count, central))
    bs = add(*(scale(root * i * (i + 1), poly) for i, poly in enumerate(t_powers)),
             scale(-(2*m//3) * count, central))
    bss = add(*(scale((root * i)**2 * (i + 1), poly) for i, poly in enumerate(t_powers)),
              scale(-(2*m//3)**2 * count, central))
    offset = (m * (1 - 2 * gamma))**2
    unit = offset.denominator
    z = add(*(scale(unit * (m - 2 * root * i)**2 - offset.numerator, poly)
              for i, poly in enumerate(t_powers)))

    def mul(*polynomials):
        result = [1]
        for poly in polynomials:
            result = product(result, poly)[:series_cap + 1]
        return result

    p = add(scale(2 * unit, mul(b, bss)), scale(-unit, mul(bs, bs)),
            scale(-2 * m * unit, mul(b, bs)),
            scale(m * m * unit - offset.numerator, mul(b, b)))
    difference = add(mul(z, z, b, b, b), scale(-1, mul(binomial_poly(m, series_cap), p, p)))
    assert difference[:6] == [0] * 6
    result = mul(difference[6:], binomial_poly(3*m-6, series_cap))
    return result if cap is None else result[:cap + 1]


def limit_coefficients(cap, gamma=Fraction(1, 2), multiplier=0):
    size = cap + 7
    integral = [[Fraction(factorial(j)*factorial(i), factorial(i+j+1)) for i in range(size)]
                for j in range(4)]  # The i-th derivative of integral u^j exp((1-u)w) du at zero.
    central = [Fraction(1, 3)**i for i in range(size)]
    offset = (1 - 2 * gamma)**2
    z = add(scale(1 - offset, integral[0]), scale(-4, integral[1]), scale(4, integral[2]))
    b = add(scale(2, integral[1]), scale(-1, central))
    bs = add(scale(2, integral[2]), scale(Fraction(-2, 3), central))
    bss = add(scale(2, integral[3]), scale(Fraction(-4, 9), central))

    def mul(*series):
        result = [1] + [0] * (size - 1)
        for other in series:
            result = [sum(comb(i, j) * result[j] * other[i-j] for j in range(i + 1))
                      for i in range(size)]
        return result

    p = add(scale(2, mul(b, bss)), scale(-1, mul(bs, bs)), scale(-2, mul(b, bs)),
            scale(1 - offset, mul(b, b)))
    d = add(mul(z, z, b, b, b), scale(Fraction(-1, 2), mul([1]*size, p, p)))
    result = mul(d, [(3 + multiplier)**k for k in range(size)])
    assert result[:6] == [0]*6
    return [derivative / factorial(i) for i, derivative in enumerate(result) if i >= 6]


def direct_product(a, b):
    output = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            output[i+j] += x * y
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-degree", type=int, default=160)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    first_negative = None
    for n in range(1, args.max_degree + 1):
        root = 1 if n % 3 == 0 else 3
        coefficients = boundary_coefficients(n, root)
        assert len(coefficients) == 8 * root * n - 11
        negative = [i for i, c in enumerate(coefficients) if c < 0]
        if negative:
            i = negative[0]
            assert coefficients[i] == boundary_coefficients(n, root, i, direct_product)[i]
            first_negative = {
                "degree": n, "root": root, "gap_power": i, "coefficient": str(coefficients[i]),
                "negative_gap_powers": negative,
                "independently_recomputed_with_direct_convolution": True,
            }
            break

    coefficients = limit_coefficients(64)
    limiting_negative = [i for i, value in enumerate(coefficients) if value < 0]
    k = limiting_negative[0]
    variants = {}
    for gamma in (Fraction(2, 5), Fraction(9, 20), Fraction(1, 2)):
        coefficients_variant = limit_coefficients(64, gamma)
        finite_variant = boundary_coefficients(150, 1, gamma=gamma)
        variants[str(gamma)] = {
            "negative_limit_powers_through_64": [i for i, c in enumerate(coefficients_variant) if c < 0],
            "negative_gap_powers_at_n_150": [i for i, c in enumerate(finite_variant) if c < 0],
        }
    positive_multipliers = {}
    for multiplier in (1, 2):
        positive_multipliers[str(multiplier)] = [
            i for i, c in enumerate(limit_coefficients(64, multiplier=multiplier)) if c < 0
        ]
    result = {
        "boundary": "C=0, S=1, T=1+v",
        "tested_degrees": n,
        "first_negative_boundary_coefficient": first_negative,
        "limit_in_w_equal_m_times_v": {
            "negative_powers_through_64": limiting_negative,
            "first_negative_power": k, "exact_coefficient": str(coefficients[k]),
        },
        "alternative_normalizations": variants,
        "limit_negative_powers_through_64_after_multiplication_by_exp_k_w": positive_multipliers,
    }
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
