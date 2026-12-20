import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, lcm, prod
from pathlib import Path


FACTOR_DEGREES = (1, 1, 1, 1, 3, 3, 3, 2, 3)


def verify_ldl(matrix, encoded):
    size = len(matrix)
    diagonal = list(map(Fraction, encoded["D"]))
    assert len(diagonal) == size and min(diagonal) >= 0
    assert [len(row) for row in encoded["L"]] == list(range(size))
    lower = [list(map(Fraction, row))+[1]+[0]*(size-i-1)
             for i, row in enumerate(encoded["L"])]
    assert all(len(row) == size for row in matrix)
    for i, j in product(range(size), repeat=2):
        assert matrix[i][j] == sum(lower[i][k]*diagonal[k]*lower[j][k] for k in range(size))
    return sum(pivot > 0 for pivot in diagonal)


def verify(certificate):
    n, r = certificate["degree"], certificate["root"]
    assert n > 0 and r in (1, 3) and n*r % 3 == 0
    common = certificate["common_denominator_powers"]
    assert len(common) == len(FACTOR_DEGREES) and min(common) >= 0
    assert len(set(common[:3])) == 1 and len(set(common[4:7])) == 1
    bound = n*r+sum(power*degree for power, degree in zip(common, FACTOR_DEGREES))
    blocks = []
    ranks = []
    denominator = 1
    for entry in certificate["blocks"]:
        degree = entry["feature_degree"]
        center_power = entry["center_power"]
        powers = entry["denominator_powers"]
        assert all(0 <= i <= j for i, j in zip(powers, common)) and len(powers) == len(common)
        assert powers[0] == powers[1] and powers[4] == powers[5]
        assert center_power >= 0 and degree >= 0
        assert 2+center_power+2*degree == n*r+sum(i*j for i, j in zip(powers, FACTOR_DEGREES))
        features = entry.get("feature_combinations")
        if features is None:
            features = [[[i, "1"]] for i in range(entry["first_feature"], degree+1)]
        assert len(features) == entry["size"]
        features = [[(i, Fraction(value)) for i, value in terms] for terms in features]
        assert all(0 <= i <= degree for terms in features for i, _ in terms)
        matrix = [list(map(Fraction, row)) for row in entry["gram"]]
        assert len(matrix) == len(features)
        ranks.append(verify_ldl(matrix, entry["ldl"]))
        coefficients = defaultdict(Fraction)
        for i, j in product(range(len(features)), repeat=2):
            for (s, a), (t, b) in product(features[i], features[j]):
                coefficients[s, t] += a*b*matrix[i][j]
        coefficients = {key: value for key, value in coefficients.items() if value}
        denominator = lcm(denominator, *(value.denominator for value in coefficients.values()))
        blocks.append((degree, center_power, [a-b for a, b in zip(common, powers)], coefficients))

    blocks = [(degree, center_power, remaining,
               [(2*degree-i-j+center_power, i, j, int(coef*denominator))
                for (i, j), coef in coefficients.items()])
              for degree, center_power, remaining, coefficients in blocks]
    grid = range(1, bound+2)
    evaluations = {x: [x**i for i in range(bound+1)] for x in grid}
    compositions = [(r*i, r*j, r*(n-i-j)) for i in range(n+1) for j in range(n-i+1)]
    count = comb(n+2, 2)

    def factors(c, s, t):
        return (c+s, c+t, s+t, c+s+t, c**3+s**3, c**3+t**3, s**3+t**3,
                c*s+c*t+s*t, c**3+s**3+t**3)

    def numerator(c, s, t):
        table_c, table_s, table_t = (evaluations[value] for value in (c, s, t))
        values = factors(c, s, t)
        total = 0
        for _, _, remaining, coefficients in blocks:
            gram = sum(coefficient*table_c[i]*table_s[j]*table_t[k] for i, j, k, coefficient in coefficients)
            total += gram*prod(value**exponent for value, exponent in zip(values, remaining))
        return (s-c)*(t-c)*total

    for c, s, t in product(grid, repeat=3):
        a, b, d = (evaluations[x] for x in (c, s, t))
        defect = sum(a[i]*b[j]*d[k] for i, j, k in compositions) - count*(c*s*t)**(n*r//3)
        expected = defect*denominator*prod(v**k for v, k in zip(factors(c, s, t), common))
        assert numerator(c, s, t)+numerator(s, t, c)+numerator(t, c, s) == expected

    # For positive c,s,t, the pair-sum and cube-pair factors give Laplace
    # kernels or products of one-variable factors. The elementary symmetric
    # factor equals s*t*(1+c/s+c/t), which gives the same PSD kernel structure.
    # Multiply by the two (node-center) factors by diagonal congruence.
    # The full grid proves the cleared identity by individual degree bounds.
    # Continuity of the original trace inequality takes A+epsilon*I to A.
    return {"degree": n, "root": r, "block_sizes": [len(entry["gram"]) for entry in certificate["blocks"]],
            "exact_ldl_ranks": ranks, "cleared_degree_bound": bound,
            "tensor_grid_nodes_per_coordinate": len(grid), "tensor_grid_points": len(grid)**3,
            "exact_max_polynomial_residual": "0", "status": "verified"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(json.loads(args.certificate.read_text())), indent=2))
