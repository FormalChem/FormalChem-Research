"""Check rational corner certificates and their union with the existing triangle."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
import gzip
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
LEGACY = HERE.parent / "assault_e55_4spec"
sys.path.insert(0, str(LEGACY))
import verify as existing
from exact import pivot_signs

PATH = (0, 0, 0, 0, 0)
RADIUS = Q(1, 32)
WORDS = tuple(product(range(4), repeat=5))
MULTISETS = tuple(combinations_with_replacement(range(4), 5))
EXPONENTS = tuple(existing.compositions(5, 5))
ZERO = (0, 0)
ONE = {ZERO: Q(1)}


def multiply(left, right):
    terms = defaultdict(Q)
    for (a, b), value in left.items():
        for (c, d), factor in right.items():
            terms[a+c, b+d] += value*factor
    return {power: coefficient for power, coefficient in terms.items() if coefficient}


def scale(poly, value):
    return {power: value*coefficient for power, coefficient in poly.items() if value*coefficient}


def powers(poly, order):
    result = [ONE]
    for _ in range(order):
        result.append(multiply(result[-1], poly))
    return result


def target(radius, lower, upper):
    """Defect after x = radius*R*(lower + (upper-lower)*v), y = radius*R."""
    x = {(1, 0): radius*lower, (1, 1): radius*(upper-lower)}
    nodes = ({}, x, {(1, 0): radius}, ONE)
    node_powers = [powers(node, 5) for node in nodes]
    coefficients = {}
    for word in MULTISETS:
        result = defaultdict(Q)
        for exponents in EXPONENTS:
            term = ONE
            for label, exponent in zip(word, exponents):
                term = multiply(term, node_powers[label][exponent])
            factor = -125 if exponents == (1, 1, 1, 1, 1) else 1
            for power, value in term.items():
                result[power] += factor*value
        coefficients[word] = {power: value for power, value in result.items() if value}
    return coefficients


def unpack(packed, sizes):
    entries = iter(packed)
    for size in sizes:
        assert type(size) is int and size > 0
        matrix = [[None]*size for _ in range(size)]
        for i, j in combinations_with_replacement(range(size), 2):
            matrix[i][j] = matrix[j][i] = next(entries)
        yield matrix
    assert next(entries, None) is None


def count_positive(matrix, counts):
    signs = pivot_signs(matrix)
    assert signs is not None and all(signs), "Gram matrix is not positive definite"
    counts.update(ldl_blocks=1, positive_pivots=len(signs))


def angular_polynomial(coefficients):
    return {(0, j): Q(value) for j, value in enumerate(coefficients) if Q(value)}


def bernstein(polynomial, lower, upper, order):
    assert all(radial == 0 and 0 <= j <= order for radial, j in polynomial)
    shifted = [sum(value*comb(j, k)*lower**(j-k)*(upper-lower)**k
                   for (_, j), value in polynomial.items() if j >= k)
               for k in range(order+1)]
    return [sum(Q(comb(j, k), comb(order, k))*shifted[k] for k in range(j+1))
            for j in range(order+1)]


def polynomial_blocks(record, counts):
    """Return path features, scalar weights and exact polynomial Gram entries."""
    if "families" in record:
        start, end = map(Q, record["angular_interval"])
        cursor = start
        for family in record["families"]:
            lower, upper = map(Q, family["interval"])
            assert cursor == lower < upper <= end
            cursor = upper
            blocks = family["blocks"]
            sizes = [len(basis) for _, _, basis in blocks]
            denominator = angular_polynomial(family["denominator"])
            packed = list(map(angular_polynomial, family["packed_numerators"]))
            order = max(j for poly in [denominator, *packed] for _, j in poly)
            covered = Q(0)
            for left, right in family["tangent_intervals"]:
                left, right = Q(left), Q(right)
                assert covered == left < right <= 1
                covered = right
                assert all(value > 0 for value in bernstein(denominator, left, right, order))
                table = [bernstein(poly, left, right, order) for poly in packed]
                for entries in zip(*table):
                    for matrix in unpack(entries, sizes):
                        count_positive(matrix, counts)
            assert covered == 1
            polynomial = []
            for (center, weight, basis), matrix in zip(blocks, unpack(packed, sizes), strict=True):
                assert weight in (0, 1)
                features = [[(paths, {(r, j): value for (_, j), value in angular_polynomial(f).items()})
                             for r, paths, f in terms] for terms in basis]
                polynomial.append((center, {(weight, 0): Q(1)}, features, matrix))
            yield (lower, upper), denominator, polynomial
        assert cursor == end
        return

    blocks = []
    if "ray" in record:
        lower = upper = Q(record["ray"])
        raw = record["blocks"]
        sizes = [len(basis) for _, _, basis in raw]
        for (center, weight, basis), matrix in zip(raw, unpack(map(Q, record["packed"]), sizes), strict=True):
            assert weight in (0, 1)
            count_positive(matrix, counts)
            features = [[(paths, {(r, 0): Q(f)}) for r, paths, f in terms] for terms in basis]
            blocks.append((center, {(weight, 0): Q(1)}, features,
                           [[scale(ONE, value) for value in row] for row in matrix]))
    else:
        lower, upper = map(Q, record["angular_interval"])
        elevation = record["angular_elevation"]
        assert type(elevation) is int and elevation >= 0 and elevation % 2 == 0
        order = (5+elevation)//2
        raw = record["corner_blocks"]
        sizes = [len(basis) for _, _, _, basis in raw]
        for (center, weight, angular, basis), matrix in zip(raw, unpack(map(Q, record["packed"]), sizes), strict=True):
            assert weight in (0, 1) and angular in (0, 1)
            count_positive(matrix, counts)
            features = []
            for terms in basis:
                feature = []
                for r, j, paths, value in terms:
                    assert type(j) is int and 0 <= j <= order
                    feature.append((paths, {(r, j+k): Q(value)*comb(order-j, k)*(-1)**k
                                            for k in range(order-j+1)}))
                features.append(feature)
            scalar = {(weight, 1): Q(1)} if angular else {(weight, 0): Q(1), (weight, 1): Q(-1)}
            blocks.append((center, scalar, features,
                           [[scale(ONE, value) for value in row] for row in matrix]))
    yield (lower, upper), ONE, blocks


def kernel_polynomial(blocks, *, compact_radial=False):
    kernel = defaultdict(lambda: defaultdict(Q))
    for center, weight, features, matrix in blocks:
        assert type(center) is int and 0 <= center < 4
        assert all(terms for terms in features)
        for terms in features:
            for paths, polynomial in terms:
                assert paths and all(len(path) == 2 and all(type(i) is int and 0 <= i < 4
                                                          for i in path) for path in paths)
                assert all(type(r) is int and 0 <= r <= (2 if compact_radial else 5)
                           and type(j) is int and j >= 0
                           for r, j in polynomial)
        for i, j in product(range(len(features)), repeat=2):
            entry = multiply(weight, matrix[i][j])
            if not entry:
                continue
            for (left, p), (right, q) in product(features[i], features[j]):
                value = multiply(entry, multiply(p, q))
                for (s, t), (u, v) in product(left, right):
                    for power, coefficient in value.items():
                        kernel[center, s, t, v, u][power] += coefficient
    if compact_radial:
        # Clear (1+r)^5 through R = r/(1+r). For a Gram block with
        # weight r^w this gives R^w*(1-R)^(1-w) times a square of
        # features R^j*(1-R)^(2-j), including both endpoints.
        for word, polynomial in kernel.items():
            converted = defaultdict(Q)
            for (r, u), value in polynomial.items():
                assert 0 <= r <= 5
                for k in range(6-r):
                    converted[r+k, u] += value*comb(5-r, k)*(-1)**k
            kernel[word] = dict(converted)
    return kernel


def verify_polynomial(lower, upper, radius, denominator, blocks, counts):
    defect = target(radius, lower, upper)
    for word, polynomial in defect.items():
        high = word.count(3)
        at_origin = comb(high+4, 5) - (126 if high == 5 else 0)
        assert polynomial.get(ZERO, 0) == at_origin
        assert not any(r == 0 and v > 0 for r, v in polynomial)
        if 3 not in word:
            assert all(r == 5 for r, _ in polynomial)
    expected = {word: scale(multiply(poly, denominator), 5) for word, poly in defect.items()}
    kernel = kernel_polynomial(blocks, compact_radial=True)
    degrees = [power for table in (expected, kernel) for polynomial in table.values()
               for power, coefficient in polynomial.items() if coefficient]
    radial, angular = map(max, zip(*degrees))
    for word in WORDS:
        actual = defaultdict(Q)
        for i in range(5):
            for power, coefficient in kernel[word[i:]+word[:i]].items():
                actual[power] += coefficient
        assert {p: c for p, c in actual.items() if c} == expected[tuple(sorted(word))], word
    counts["coefficient_equalities"] += len(WORDS)*(radial+1)*(angular+1)
    return kernel


def load(paths):
    for path in paths:
        opener = gzip.open if path.suffix == ".gz" else open
        with opener(path, "rt") as handle:
            for line in handle:
                yield json.loads(line)


def evaluate(poly, radial, angle):
    return sum(value*radial**r*angle**u for (r, u), value in poly.items())


@dataclass(frozen=True)
class Gaussian:
    real: int | Q = 0
    imag: int | Q = 0

    def __add__(self, other):
        if isinstance(other, Gaussian):
            return Gaussian(self.real+other.real, self.imag+other.imag)
        return Gaussian(self.real+other, self.imag)

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, Gaussian):
            return Gaussian(self.real*other.real-self.imag*other.imag,
                            self.real*other.imag+self.imag*other.real)
        return Gaussian(self.real*other, self.imag*other)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other*(-1)

    def conjugate(self):
        return Gaussian(self.real, -self.imag)


def matrix_product(left, right):
    return [[sum((a*b for a, b in zip(row, col)), Gaussian()) for col in zip(*right)] for row in left]


def trace(matrix):
    return sum((matrix[i][i] for i in range(len(matrix))), Gaussian())


def trace_defect(nodes, matrix):
    identity = [[Gaussian(int(i == j)) for j in range(4)] for i in range(4)]
    ab = [[matrix[i][j]*nodes[i] for j in range(4)] for i in range(4)]
    ab_power = ab
    for _ in range(4):
        ab_power = matrix_product(ab_power, ab)
    # Enumerate the actual 252 binary words independently of the cyclic gap sum.
    total = Gaussian()
    for indices in combinations(range(10), 5):
        a_positions = set(indices)
        result = identity
        for j in range(10):
            result = ([[value*node for value, node in zip(row, nodes)] for row in result]
                      if j in a_positions else matrix_product(result, matrix))
        total += trace(result)
    return total - 252*trace(ab_power)


def gram_trace(kernel, matrix):
    result = Gaussian()
    for word, weight in kernel.items():
        if weight:
            walk = prod(matrix[word[i]][word[(i+1) % 5]] for i in range(5))
            result += walk * weight
    return 2*result


def source_boundary_kernel(source, y, u):
    """Lift the verified three-spectrum endpoint polynomial to repeated labels."""
    from endpoint_kernel_search import basis_functions
    box, = [item for item in source if item["degree"] == 5 and item.get("endpoint") == 0]
    width = Q(box["width"])
    assert 0 <= y <= width and u in (0, 1)
    angle = y/width
    labels = (0, 0, 1, 2) if u == 0 else (0, 1, 1, 2)
    sizes = box["block_sizes"]
    counts = Counter()
    model = []
    for (center, weight), matrix in zip(product(range(3), (1, 0)), unpack(map(Q, box["exact"]), sizes)):
        count_positive(matrix, counts)
        features = basis_functions(center, 0, 5, box["order"], weight, width, box["tensor"],
                                   box.get("independent", False), box.get("reduced", False),
                                   box.get("refined", False))
        placements = tuple(i for i in range(4) if labels[i] == center)
        lifted = [[(tuple((s, t) for s, t in product(range(4), repeat=2)
                          if (labels[s], labels[t]) in paths),
                    scale(ONE, coefficient*angle**(a+b)*(1-angle)**d))
                   for paths, a, b, d, coefficient in feature] for feature in features]
        for c in placements:
            model.append((c, scale(ONE, angle if weight else 1-angle), lifted,
                          [[scale(ONE, value) for value in line] for line in matrix]))
    return {word: coefficients.get(ZERO, 0)
            for word, coefficients in kernel_polynomial(model).items()}


def sanity(pieces, source):
    inputs = [
        [[Gaussian(1, 1), Gaussian(0, 1)], [Gaussian(1), Gaussian(2, -1)],
         [Gaussian(0, -2), Gaussian(1)], [Gaussian(2), Gaussian(-1, 1)]],
        [[Gaussian(1), Gaussian(0, 1), Gaussian(1, -1), Gaussian(-1)],
         [Gaussian(1, 1), Gaussian(2), Gaussian(0, -1), Gaussian(1)],
         [Gaussian(-1, 1), Gaussian(1), Gaussian(3), Gaussian(0, 1)],
         [Gaussian(0, 1), Gaussian(1, -1), Gaussian(1), Gaussian(2)]],
    ]
    matrices = [matrix_product(g, [[value.conjugate() for value in row] for row in zip(*g)])
                for g in inputs]
    tests = []
    for y, u in product((Q(0), Q(1, 10**4), Q(1, 10**8), RADIUS), (Q(0), Q(1, 2), Q(1))):
        candidates = [piece for piece in pieces if piece[0][0] <= u <= piece[0][1]]
        if candidates:
            (lower, upper), radius, denominator, kernel = candidates[0]
            v = (u-lower)/(upper-lower) if lower < upper else Q(0)
            divisor = evaluate(denominator, y/radius, v)
            assert divisor > 0
            value = {word: evaluate(poly, y/radius, v)/divisor for word, poly in kernel.items()}
            method = "corner"
        else:
            assert u in (0, 1)
            value = source_boundary_kernel(source, y, u)
            method = "three_spectrum_boundary"
        for number, matrix in enumerate(matrices):
            decomposition = gram_trace(value, matrix)
            direct = trace_defect((Q(0), y*u, y, Q(1)), matrix)
            assert decomposition == direct and direct.imag == 0 and direct.real >= 0
            tests.append({"y": str(y), "u": str(u), "matrix": number+1,
                          "source": method, "exact_residual": "0"})
    return tests


def partial_partition(intervals):
    cursor = Q(0)
    missing = []
    for lower, upper in sorted(intervals):
        assert 0 <= lower < upper <= 1
        if cursor < lower:
            missing.append((cursor, lower))
        cursor = max(cursor, upper)
    if cursor < 1:
        missing.append((cursor, Q(1)))
    return missing


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", nargs="*", type=Path,
                        default=[HERE / "corner_certificates.jsonl.gz"])
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=1)
    parser.add_argument("--summary", type=Path)
    parser.add_argument("--allow-partial", action="store_true")
    args = parser.parse_args()
    assert __debug__, "run Python without -O"

    counts = Counter(ldl_blocks=0, positive_pivots=0, zero_pivots=0, coefficient_equalities=0)
    certified = []
    evaluated = []
    rays = []
    for record in load(args.certificates):
        assert tuple(record["path"]) == PATH and record["degree"] == 5
        radius = Q(record.get("radius", RADIUS))
        assert RADIUS <= radius <= 1
        for (lower, upper), denominator, blocks in polynomial_blocks(record, counts):
            assert 0 <= lower <= upper <= 1
            kernel = verify_polynomial(lower, upper, radius, denominator, blocks, counts)
            evaluated.append(((lower, upper), radius, denominator, kernel))
            if lower < upper:
                certified.append((lower, upper))
            else:
                rays.append(lower)
    missing = partial_partition(certified)
    corner_area = 1 - sum((upper-lower for lower, upper in missing), Q(0))
    print(json.dumps({"stage": "corner", "fraction": str(corner_area), "angular_cells": len(certified),
                      "rays": list(map(str, sorted(rays))), **counts, "exact_residual": "0"}),
          flush=True)

    source = json.loads((HERE.parent / "frontier_beyond" / "e55_certificate.json").read_text())
    sanity_results = sanity(evaluated, source)
    print(json.dumps({"stage": "direct_trace", "exact_cases": len(sanity_results), "exact_residual": "0"}),
          flush=True)

    fresh = existing.load_proofs([LEGACY / "certificates.jsonl.gz"], [])
    previous = existing.summarize(fresh, args.workers)
    print(json.dumps({"stage": "existing_triangle", **previous}), flush=True)
    corner, = previous["uncovered_cells"]
    assert tuple(corner["path"]) == PATH and Q(corner["normalized_area"]) == RADIUS**2
    assert existing.triangle(PATH) == ((0, 0), (0, RADIUS), (RADIUS, RADIUS))
    assert corner["certified_degrees"] == [3] and previous["global_shift_degrees"] == [2, 4]
    assert previous["covered_area_by_degree"] == {"3": "1", "5": "1023/1024"}
    assert previous["zero_pivots"] == 0 and previous["exact_residual"] == "0"
    quartic = json.loads((HERE.parent / "assault_e55" / "rational_degree_4.json").read_text())
    quartic_counts = Counter(ldl_blocks=0, positive_pivots=0, zero_pivots=0)
    for raw in quartic["gram_matrices"]:
        matrix = [[Q(value) for value in row] for row in raw]
        signs = pivot_signs(matrix)
        assert signs is not None
        active = [index for index, sign in enumerate(signs) if sign]
        # Exact Schur elimination has already verified that each skipped
        # pivot has a zero Schur row, so the principal block has full rank.
        quartic_counts["exact_null_directions_removed"] += len(matrix)-len(active)
        count_positive([[matrix[i][j] for j in active] for i in active], quartic_counts)
    area = Q(previous["covered_area_by_degree"]["5"]) + corner_area*RADIUS**2
    complete = not missing
    projected = {path: existing.DEGREES for path, proofs in fresh.items() if 5 in proofs}
    if complete:
        projected[PATH] = existing.DEGREES
    leaves = existing.cover(existing.catalog(), projected)
    assert all(done for _, done in leaves) == complete
    assert sum((existing.area(existing.triangle(path)) for path, _ in leaves), Q(0)) == 1
    full_degrees = {"2": "1", "3": "1", "4": "1", "5": str(area)}
    result = {
        "status": "complete" if complete else "partial",
        "full_normalized_triangle_verified": complete,
        "coverage_in_1024_units": "1024/1024" if complete else str(area*1024),
        "normalized_area_fraction": str(area),
        "covered_area_by_degree": full_degrees,
        "corner_path": list(PATH),
        "corner_radial_cap": str(RADIUS),
        "corner_area_fraction": str(corner_area),
        "corner_cells_verified": len(certified),
        "corner_rays_verified": list(map(str, sorted(rays))),
        "certified_corner_angular_intervals": [list(map(str, interval)) for interval in sorted(certified)],
        "uncovered_corner_angular_intervals": [list(map(str, interval)) for interval in missing],
        "exact_residual": "0",
        "cells_verified": previous["cells_verified"]+len(certified),
        **{key: previous[key]+counts[key] for key in counts},
        "global_shift_certificates": {
            "2": {"exact_residual": "0", "positive_rank_one_terms": 2},
            "4": {"exact_residual": "0", **quartic_counts},
        },
        "corner_counts": dict(counts),
        "sanity_checks": sanity_results,
        "lean_verification": "not_run",
    }
    content = json.dumps(result, indent=2) + "\n"
    if args.summary:
        args.summary.write_text(content)
    print(content, end="")
    if not complete and not args.allow_partial:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
