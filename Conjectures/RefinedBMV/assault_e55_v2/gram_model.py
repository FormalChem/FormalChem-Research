from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import factorial
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / d) for d in ("assault_e55", "kernel_general")]

from rational_search import (
    FACTORS, PRODUCTS, REVERSE, add, aggregate, basis, evaluate_coordinate,
    defect_polynomial, denominator_product, equations, laplace_setup,
    monomial, multiply, permute, scale, setup, variables,
)


SEPARABLE = ("S", "SS", "R", "RE", "RES", "RESS")
EDGES = PRODUCTS["R"] + (FACTORS["E"],)
DIAGONALS = ((0, 2), (0, 3), (1, 3), (2, 4), (1, 4))
LOCAL_PAIRS = PRODUCTS["R"] + ((0, 2), (0, 3))
CROSS_PAIRS = ((1, 4), (2, 3), (1, 3), (2, 4))
DEGREE = 5
UNIT = monomial(0, 0, 0, 0, 0)


def baseline(config):
    if config["model"] == "laplace":
        return laplace_setup(DEGREE, config["orders"], config["basis"])
    sizes, columns, rhs, blocks, numerator = setup(DEGREE, SEPARABLE, config["basis"])
    raw = []
    for left, right, weight in blocks:
        for i, j in combinations_with_replacement(range(len(left)), 2):
            term = multiply(left[i], right[j])
            if i != j:
                term = add(term, multiply(left[j], right[i]))
            raw.append(multiply(term, weight))
    return sizes, columns, rhs, raw, numerator


def edge_laplace(config):
    k = config["k"]
    edge_power = config.get("edge_power", 1)
    alpha = config.get("weighted", 0)
    quadratic = config.get("quadratic", False)
    diagonal = config.get("diagonal", False)
    x, y, z, v, u = variables(5)
    all_indices = FACTORS["S"]
    far_edge = FACTORS["E"]
    nodes = (x, y, z, v, u)
    edge_indices = (*EDGES, *DIAGONALS) if diagonal else EDGES
    factors = {indices: add(*(nodes[i] for i in indices)) for indices in (*edge_indices, all_indices)}
    common = Counter({indices: edge_power for indices in EDGES})
    if diagonal:
        common.update(DIAGONALS)
        direct = multiply(*(factors[edge] for edge in CROSS_PAIRS[:2]))
        crossed = multiply(*(factors[edge] for edge in CROSS_PAIRS[2:]))
        difference = multiply(add(y, scale(z, -1)), add(u, scale(v, -1)))
        identity = add(crossed, scale(direct, -1), scale(difference, -1))
        assert not any(identity.values())
    common[all_indices] = k
    extra = []
    if alpha:
        for edge in EDGES:
            tag = ("weighted", edge)
            factors[tag] = add(factors[all_indices], scale(factors[edge], alpha))
            common[tag] = 1
        extra.append((("weighted", far_edge), 1))
    if quadratic:
        tag = ("quadratic",)
        factors[tag] = add(*(multiply(f, f) for f in (x, y, z, v, u)))
        common[tag] = 1
        extra.append((tag, 2))

    @cache
    def weight(poles, center_power):
        remaining = common - Counter(dict(poles))
        return multiply(denominator_product(factors, remaining), monomial(center_power, 0, 0, 0, 0))

    def homogeneous(order):
        return basis(order, config["basis"])

    def pack(features, local, q, laplace=None, shift_s=0, shift_e=0):
        raw = []
        mirrored = [permute(f, REVERSE) for _, _, f in features]
        for i, j in combinations_with_replacement(range(len(features)), 2):
            s1, e1, f = features[i]
            s2, e2, g = features[j]
            powers = local.copy()
            multiplier = 1
            if laplace is not None:
                p = s1 + s2 + shift_s
                assert 0 < p <= common[laplace]
                powers[laplace] = p
                multiplier *= factorial(p - 1)
            if shift_e:
                p = e1 + e2 + shift_e
                assert 0 < p <= common[far_edge]
                powers[far_edge] = p
                multiplier *= factorial(p - 1)
            term = multiply(f, mirrored[j])
            if i != j:
                term = add(term, multiply(g, mirrored[i]))
            raw.append(scale(multiply(term, weight(tuple(powers.items()), q)), multiplier))
        return raw

    local_types = [("polynomial", Counter()), ("R", Counter(PRODUCTS["R"]))]
    for e in range(1, edge_power + 1):
        local_types.append(("R" + "E" * e, Counter(PRODUCTS["R"]) + Counter({far_edge: e})))
    if diagonal:
        # The four crossing Cauchy factors together are PSD. The determinant
        # of the two-by-two Cauchy kernel is the Gram kernel of exterior
        # products of the two exponential features. Divide the two feature
        # vectors by y-z and u-v, respectively, and extend by continuity.
        local_types.extend((name, Counter(local)) for name, local in (
            ("six local factors", LOCAL_PAIRS),
            ("local and matched crossing factors", LOCAL_PAIRS + CROSS_PAIRS[:2]),
            ("all ten pair factors", LOCAL_PAIRS + CROSS_PAIRS),
        ))

    labels, sizes, raw = [], [], []

    def append(label, features, local, q, **kwargs):
        if features:
            labels.append(label)
            sizes.append(len(features))
            raw.extend(pack(features, local, q, **kwargs))

    for name, local in local_types:
        total = DEGREE + sum(local.values())
        # With no S pole, parity of the numerator fixes the center weight.
        q = total % 2
        append(name, [(0, 0, f) for f in homogeneous(total // 2)], local, q)
        for laplace, pole_degree in ((all_indices, 1), *extra):
            for q in range(2):
                # A feature t^a is paired with a homogeneous polynomial of
                # degree low + pole_degree*a. Integrating with t^(p0-1)
                # then yields an exactly homogeneous kernel of degree five.
                p0 = next((p for p in (1, 2) if (total + pole_degree * p - q) % 2 == 0), None)
                if p0 is None or p0 > common[laplace]:
                    continue
                low = (total + pole_degree * p0 - q) // 2
                high_t = (common[laplace] - p0) // 2
                label = f"{name}/{laplace}, center={q}"
                features = [(a, 0, f) for a in range(high_t + 1)
                            for f in homogeneous(low + pole_degree * a)]
                append(label, features, local, q, laplace=laplace, shift_s=p0)
                if not config.get("joint", False) or local[far_edge] != 1 or edge_power < 3:
                    continue
                rest = local.copy()
                del rest[far_edge]
                # Order w changes homogeneous degree by one. This includes
                # cross terms in w when the clearing power is at least three.
                features = [(a, b, f) for a, b in product(range(high_t + 1), range((edge_power + 1) // 2))
                            for f in homogeneous(low + pole_degree * a + b)]
                append(label + ", joint", features, rest, q, laplace=laplace, shift_s=p0, shift_e=1)

    numerator = multiply(defect_polynomial(DEGREE), denominator_product(factors, common))
    return sizes, [aggregate(col) for col in raw], aggregate(numerator), raw, numerator, labels


def build(config):
    if config["model"] == "edge":
        return edge_laplace(config)
    sizes, columns, rhs, raw, numerator = baseline(config)
    labels = list(SEPARABLE) if config["model"] == "separable" else [
        f"S, center={q}, highest feature degree={order}" for q, order in enumerate(config["orders"]) if order
    ]
    return sizes, columns, rhs, raw, numerator, labels
