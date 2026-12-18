import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
import gzip
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / name) for name in
                ("assault_e55_v2", "assault_e55", "frontier_beyond", "kernel_general")]
from exact import pivot_signs
from e55_three_spectrum import verify as verify_three_spectrum
from polynomial_gram import compositions, exact_blocks
from rational_search import verify as verify_rational
from verify_exact import verify_shift_identity

DEGREES = (3, 5)
ROOT = tuple(tuple(map(Fraction, v)) for v in ((0, 0), (0, 1), (1, 1)))
WORDS = tuple(product(range(4), repeat=5))
MULTISETS = tuple(combinations_with_replacement(range(4), 5))
ZERO = (0, 0, 0)


def midpoint(a, b):
    return tuple((x + y) / 2 for x, y in zip(a, b))


def children(vertices):
    a, b, c = vertices
    u, v, w = midpoint(a, b), midpoint(a, c), midpoint(b, c)
    return ((a, u, v), (u, b, w), (v, w, c), (u, v, w))


def triangle(path):
    vertices = ROOT
    for index in path:
        assert type(index) is int and 0 <= index < 4
        vertices = children(vertices)[index]
    return vertices


def area(vertices):
    (a, b), (c, d), (e, f) = vertices
    return abs((c - a) * (f - b) - (e - a) * (d - b))


def add_power(a, b):
    return tuple(x + y for x, y in zip(a, b))


def multiply(p, q):
    result = defaultdict(Fraction)
    for a, v in p.items():
        for b, w in q.items():
            if v and w:
                result[add_power(a, b)] += v * w
    return {p: v for p, v in result.items() if v}


def sum_polynomials(polynomials):
    result = defaultdict(Fraction)
    for polynomial in polynomials:
        for power, value in polynomial.items():
            result[power] += value
    return dict(result)


def targets(vertices, degree, elevation):
    axes = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    nodes = [dict(zip(axes, values)) for values in zip(*[(0, x, y, 1) for x, y in vertices])]
    one = {ZERO: Fraction(1)}
    unit = nodes[3]
    denominator = one
    for _ in range(elevation):
        denominator = multiply(denominator, unit)
    node_powers = [[one] for _ in nodes]
    for i, node in enumerate(nodes):
        for _ in range(degree):
            node_powers[i].append(multiply(node_powers[i][-1], node))
    @cache
    def term(powers):
        result = one
        for i, power in enumerate(powers):
            result = multiply(result, node_powers[i][power])
        return result

    for word in MULTISETS:
        multiplicities = [word.count(i) for i in range(4)]
        coefficients = defaultdict(Fraction)
        for powers in compositions(degree, 4):
            if any(power and not count for power, count in zip(powers, multiplicities)):
                continue
            complete = prod(comb(count+power-1, power) if count else 1
                            for count, power in zip(multiplicities, powers))
            elementary = prod(comb(count, power) if power <= count else 0
                              for count, power in zip(multiplicities, powers))
            multiplier = comb(9, 5-degree) * complete - 126 * elementary
            for power, value in term(powers).items():
                coefficients[power] += multiplier * value
        yield word, multiply(coefficients, denominator)


def bernstein_features(data):
    for power, coefficient in zip(compositions(data["degree"] + data["elevation"], 3),
                                  data["coefficients"], strict=True):
        yield from ((center, power, [([0, 0, 0], [path]) for path in paths])
                    for center, paths in coefficient["blocks"])


def verify_new(data, expected=None):
    if "coefficients" in data:
        data = {**data, "blocks": list(bernstein_features(data)),
                "packed": [entry for coefficient in data["coefficients"]
                           for entry in coefficient["packed"]]}
    if "sector_certificates" in data:
        covered = Fraction(0)
        counts = Counter()
        for cell in data["sector_certificates"]:
            assert cell["path"] == data["path"] and cell["degree"] == data["degree"]
            assert cell["permutation"] == data["permutation"]
            left, right = map(Fraction, cell["angular_interval"])
            assert left == covered < right <= 1
            counts.update(verify_corner(cell))
            covered = right
        assert covered == 1
        return dict(counts)
    if "corner_blocks" in data:
        return verify_corner(data)
    if "families" in data:
        return verify_families(data)
    if "tangent_certificates" in data:
        return verify_endpoint(data)

    vertices = triangle(data["path"])
    degree, elevation = data["degree"], data["elevation"]
    assert degree in DEGREES
    assert type(elevation) is int and elevation >= 0
    total = degree + elevation
    blocks = data["blocks"]
    entries = list(map(Fraction, data["packed"]))
    sizes = [len(basis) for _, _, basis in blocks]
    assert all(sizes) and len(entries) == sum(n * (n + 1) // 2 for n in sizes)

    kernels = defaultdict(lambda: defaultdict(Fraction))
    pivots = []
    for (center, weight, basis), matrix in zip(blocks, exact_blocks(entries, sizes), strict=True):
        assert type(center) is int and 0 <= center < 4
        assert len(weight) == 3 and all(type(w) is int and w >= 0 for w in weight)
        for power, paths in basis:
            assert len(power) == 3 and all(type(p) is int and p >= 0 for p in power)
            assert 2 * sum(power) + sum(weight) == total
            assert paths and all(len(path) == 2 and all(type(i) is int and 0 <= i < 4 for i in path)
                                 for path in paths)
        diagonal = pivot_signs(matrix)
        assert diagonal is not None and all(p >= 0 for p in diagonal)
        pivots.extend(diagonal)
        for i, (a, left) in enumerate(basis):
            for j, (b, right) in enumerate(basis):
                power = add_power(add_power(a, b), weight)
                value = matrix[i][j]
                if value:
                    for (s, t), (u, v) in product(left, right):
                        kernels[center, s, t, v, u][power] += value
    expected = expected if expected is not None else dict(targets(vertices, degree, elevation))
    for word in WORDS:
        actual = sum_polynomials(kernels[word[i:] + word[:i]] for i in range(5))
        target = expected[tuple(sorted(word))]
        assert all(actual.get(p, 0) == 5 * target.get(p, 0) for p in actual.keys() | target.keys()), word
    return {"ldl_blocks": len(sizes), "positive_pivots": sum(p > 0 for p in pivots),
            "zero_pivots": sum(p == 0 for p in pivots),
            "coefficient_equalities": len(WORDS) * comb(total + 2, 2)}


def verify_endpoint(data):
    degree = data["degree"]
    assert degree in DEGREES
    permutation = data["permutation"]
    assert sorted(permutation) == [0, 1, 2]
    vertices = tuple(triangle(data["path"])[index] for index in permutation)
    expected = dict(targets(vertices, degree, 0))
    reverse = data.get("reverse", False)
    assert isinstance(reverse, bool)
    records = data["tangent_certificates"]
    assert {record["tangent"] for record in records} == set(range(degree + 1))
    assert len(records) == degree + 1
    counts = Counter()
    for record in records:
        tangent, elevation = record["tangent"], record["elevation"]
        assert type(elevation) is int and elevation >= 0 and elevation % 2 == 0
        total = degree + elevation
        coefficients = defaultdict(lambda: defaultdict(Fraction))
        for word, polynomial in expected.items():
            for (_, b, c), value in polynomial.items():
                extra = tangent - b
                if 0 <= extra <= c:
                    coefficient = value * Fraction(comb(c, extra), comb(degree, tangent))
                    radial_power = degree - c if reverse else c
                    for promote in range(elevation + 1):
                        coefficients[word][radial_power + promote] += coefficient * comb(elevation, promote)

        kernels = defaultdict(lambda: defaultdict(Fraction))
        entries = list(map(Fraction, record["packed"]))
        sizes = [len(basis) for _, _, basis in record["blocks"]]
        assert all(sizes) and len(entries) == sum(n * (n + 1) // 2 for n in sizes)
        for (center, weight, basis), matrix in zip(record["blocks"], exact_blocks(entries, sizes), strict=True):
            assert type(center) is int and 0 <= center < 4 and weight in (0, 1)
            basis = [[(power, paths, Fraction(coefficient)) for power, paths, coefficient in terms]
                     for terms in basis]
            for terms in basis:
                assert terms
                for power, paths, coefficient in terms:
                    assert type(power) is int and 0 <= power <= total // 2
                    assert paths and all(len(path) == 2 and all(type(i) is int and 0 <= i < 4 for i in path)
                                         for path in paths)
            diagonal = pivot_signs(matrix)
            assert diagonal is not None and all(p >= 0 for p in diagonal)
            counts["ldl_blocks"] += 1
            counts["positive_pivots"] += sum(p > 0 for p in diagonal)
            counts["zero_pivots"] += sum(p == 0 for p in diagonal)
            for i, left_terms in enumerate(basis):
                for j, right_terms in enumerate(basis):
                    if matrix[i][j]:
                        for (a, left, f), (b, right, g) in product(left_terms, right_terms):
                            value = matrix[i][j] * f * g
                            for (s, t), (u, v) in product(left, right):
                                kernels[center, s, t, v, u][a + b + weight] += value
        for word in WORDS:
            actual = sum_polynomials(kernels[word[i:] + word[:i]] for i in range(5))
            target = coefficients[tuple(sorted(word))]
            assert all(actual.get(p, 0) == 5 * target.get(p, 0) for p in actual.keys() | target.keys()), word
        counts["coefficient_equalities"] += len(WORDS) * (total + 1)
    return dict(counts)


def rectangular_targets(radius, degree, lower):
    one = {(0, 0): Fraction(1)}
    unit = dict.fromkeys(product(range(2), repeat=2), Fraction(1))
    x = {(1, 0): radius, (1, 1): radius}
    y = sum_polynomials((unit, {(0, 1): -radius, (1, 1): -radius}))
    if lower:
        y = sum_polynomials((x, {(0, 1): radius, (1, 1): radius}))
    entries = ({}, x, y, unit)
    powers = [[one] for _ in entries]
    for node, series in zip(entries, powers):
        for _ in range(degree):
            series.append(multiply(series[-1], node))

    @cache
    def monomial(exponents):
        value = one
        for exponent, series in zip(exponents, powers):
            value = multiply(value, series[exponent])
        return value

    output = {}
    for word in MULTISETS:
        multiplicities = Counter(word)
        coefficients = defaultdict(Fraction)
        for exponents in compositions(degree, 4):
            if any(n and i not in multiplicities for i, n in enumerate(exponents)):
                continue
            h = prod(comb(multiplicities[i]+n-1, n) if n else 1 for i, n in enumerate(exponents))
            e = prod(comb(multiplicities[i], n) for i, n in enumerate(exponents))
            for power, coefficient in monomial(exponents).items():
                coefficients[power] += (comb(9, 5-degree)*h - 126*e) * coefficient
        output[word] = coefficients
    return output


def verify_corner(data):
    degree = data["degree"]
    assert degree in DEGREES
    elevation = data.get("angular_elevation", 0)
    assert type(elevation) is int and elevation >= 0 and elevation % 2 == 0
    total = degree + elevation
    if "rectangle_radius" in data:
        radius = Fraction(data["rectangle_radius"])
        assert 0 < radius <= Fraction(1, 2) and elevation == 0
        lower = data.get("lower_rectangle", False)
        assert isinstance(lower, bool)
        assert all(x <= radius and (y-x if lower else 1-y) <= radius
                   for x, y in triangle(data["path"]))
        expected = rectangular_targets(radius, degree, lower)
    else:
        assert sorted(data["permutation"]) == [0, 1, 2]
        vertices = tuple(triangle(data["path"])[i] for i in data["permutation"])
        left, right = map(Fraction, data.get("angular_interval", ("0", "1")))
        assert 0 <= left < right <= 1
        endpoints = [tuple((1-t)*x + t*y for x, y in zip(*vertices[:2])) for t in (left, right)]
        nodes = (*endpoints, vertices[2])
        expected = defaultdict(lambda: defaultdict(Fraction))
        for word, coefficients in targets(nodes, degree, 0):
            for (_, b, c), value in coefficients.items():
                for extra in range(c + elevation + 1):
                    expected[word][degree-c, b+extra] += value * comb(c+elevation, extra)
    matrices = data["corner_blocks"]
    sizes = [len(basis) for _, _, _, basis in matrices]
    entries = list(map(Fraction, data["packed"]))
    assert all(sizes) and len(entries) == sum(n * (n + 1) // 2 for n in sizes)
    counts = Counter()
    kernels = defaultdict(lambda: defaultdict(Fraction))
    for (center, rw, tw, raw), matrix in zip(matrices, exact_blocks(entries, sizes), strict=True):
        assert type(center) is int and 0 <= center < 4 and rw in (0, 1) and tw in (0, 1)
        basis = [[(r, t, paths, Fraction(coefficient)) for r, t, paths, coefficient in terms]
                 for terms in raw]
        for terms in basis:
            assert terms
            for r, t, paths, coefficient in terms:
                assert type(r) is int and 0 <= r <= degree//2
                assert type(t) is int and 0 <= t <= total//2
                assert paths and all(len(path) == 2 and all(type(i) is int and 0 <= i < 4 for i in path)
                                     for path in paths)
        signs = pivot_signs(matrix)
        assert signs is not None
        counts["ldl_blocks"] += 1
        counts["positive_pivots"] += sum(signs)
        counts["zero_pivots"] += len(signs) - sum(signs)
        for i, left_terms in enumerate(basis):
            for j, right_terms in enumerate(basis):
                if matrix[i][j]:
                    for (r, t, left, f), (u, v, right, g) in product(left_terms, right_terms):
                        value = matrix[i][j] * f * g
                        for (s, p), (a, b) in product(left, right):
                            kernels[center, s, p, b, a][r+u+rw, t+v+tw] += value
    for word in WORDS:
        actual = sum_polynomials(kernels[word[i:] + word[:i]] for i in range(5))
        target = expected[tuple(sorted(word))]
        assert all(actual.get(p, 0) == 5 * target.get(p, 0) for p in actual.keys() | target.keys()), word
    counts["coefficient_equalities"] += len(WORDS) * (degree+1) * (total+1)
    return dict(counts)


def verify_families(data):
    try:
        from flint import fmpq as rational, fmpq_poly as polynomial
    except ImportError:
        from exact import RationalPolynomial as polynomial
        rational = Fraction
    degree = data["degree"]
    assert degree in DEGREES
    reverse = data.get("reverse", False)
    leftmost, rightmost = map(Fraction, data.get("angular_interval", ("0", "1")))
    assert 0 <= leftmost < rightmost <= 1
    assert sorted(data["permutation"]) == [0, 1, 2]
    vertices = tuple(triangle(data["path"])[i] for i in data["permutation"])
    t = polynomial([0, 1])
    counts = Counter()

    def exact_poly(values):
        return polynomial([rational(value) for value in values])

    def bernstein(poly, left, right, order):
        shifted = poly(polynomial([left, right-left]))
        return [sum((shifted[k] * rational(comb(j, k), comb(order, k)) for k in range(j+1)), rational(0))
                for j in range(order+1)]

    previous = leftmost
    for family in data["families"]:
        left, right = map(Fraction, family["interval"])
        assert left == previous and left < right <= rightmost
        previous = right
        a = tuple((1-left)*x + left*y for x, y in zip(*vertices[:2]))
        b = tuple((1-right)*x + right*y for x, y in zip(*vertices[:2]))
        expected = defaultdict(lambda: defaultdict(polynomial))
        for word, coefficients in targets((a, b, vertices[2]), degree, 0):
            for (x, y, radial), value in coefficients.items():
                expected[word][degree-radial if reverse else radial] += rational(str(value)) * (1-t)**x * t**y
        denominator = exact_poly(family["denominator"])
        packed = [exact_poly(coefficients) for coefficients in family["packed_numerators"]]
        blocks = family["blocks"]
        sizes = [len(basis) for _, _, basis in blocks]
        assert all(sizes) and len(packed) == sum(s*(s+1)//2 for s in sizes)
        order = max(denominator.degree(), *(p.degree() for p in packed))
        prior = rational(0)
        for low, high in family["tangent_intervals"]:
            low, high = rational(low), rational(high)
            assert prior == low < high <= 1
            prior = high
            assert all(value > 0 for value in bernstein(denominator, low, high, order))
            for entries in zip(*(bernstein(p, low, high, order) for p in packed)):
                for matrix in exact_blocks(entries, sizes):
                    signs = pivot_signs(matrix)
                    assert signs is not None
                    counts["ldl_blocks"] += 1
                    counts["positive_pivots"] += sum(signs)
                    counts["zero_pivots"] += len(signs) - sum(signs)
        assert prior == 1
        kernel = defaultdict(lambda: defaultdict(polynomial))
        max_degree = 0
        for (center, weight, basis), matrix in zip(blocks, exact_blocks(packed, sizes), strict=True):
            assert type(center) is int and 0 <= center < 4 and weight in (0, 1)
            expanded = [[(power, paths, exact_poly(coefficient)) for power, paths, coefficient in terms]
                        for terms in basis]
            for terms in expanded:
                assert terms
                for power, paths, coefficient in terms:
                    assert type(power) is int and 0 <= power <= degree//2
                    assert paths and all(len(path) == 2 and all(type(i) is int and 0 <= i < 4 for i in path)
                                         for path in paths)
                    max_degree = max(max_degree, coefficient.degree())
            for i, left_terms in enumerate(expanded):
                for j, right_terms in enumerate(expanded):
                    if matrix[i][j]:
                        for (p, left_paths, f), (q, right_paths, g) in product(left_terms, right_terms):
                            value = matrix[i][j] * f * g
                            for (s, v), (u, w) in product(left_paths, right_paths):
                                kernel[center, s, v, w, u][p+q+weight] += value
        for word in WORDS:
            target = expected[tuple(sorted(word))]
            for radial in range(degree+1):
                actual = sum((kernel[word[i:] + word[:i]].get(radial, polynomial()) for i in range(5)),
                             polynomial())
                assert actual == 5 * target.get(radial, polynomial()) * denominator, (word, radial)
        counts["coefficient_equalities"] += len(WORDS) * (degree+1) * (
            1 + max(denominator.degree()+degree, max(p.degree() for p in packed)+2*max_degree))
    assert previous == rightmost
    return dict(counts)


def records():
    old = HERE.parent / "assault_e55" / "triangle_adaptive.jsonl"
    v2 = HERE.parent / "assault_e55_v2" / "triangle_certificates.json"
    with old.open() as data:
        for line in data:
            row = json.loads(line)
            if row["status"] == "exact_feasible":
                yield row, "packed"
    for row in json.loads(v2.read_text()):
        yield row, "certificates"


def catalog():
    prior = {}
    for row, field in records():
        path = tuple(row["subdivision_path"])
        assert path not in prior and not row["clusters"]
        assert set(map(int, row[field])) == set(DEGREES)
        assert triangle(path) == tuple(tuple(map(Fraction, v)) for v in row["triangle"])
        prior[path] = (row, field)
    return prior


def verify_inherited(path, row, field):
    nodes = triangle(path)
    elevation = row.get("elevation", 0)
    counts = Counter()
    for degree in DEGREES:
        expected = dict(targets(nodes, degree, elevation))
        coefficients = []
        for power, data in zip(compositions(degree + elevation, 3), row[field][str(degree)], strict=True):
            if field == "packed":
                blocks = []
                for c in range(4):
                    paths = [(s, t) for s, t in product(range(4), repeat=2) if
                             expected[tuple(sorted((c, s, t, t, s)))].get(power, 0) > 0]
                    if paths:
                        blocks.append([c, paths])
                coefficients.append({"blocks": blocks, "packed": data})
            else:
                coefficients.append(data or {"blocks": [], "packed": []})
        counts.update(verify_new({"path": path, "degree": degree, "elevation": elevation,
                                  "coefficients": coefficients}, expected))
    return counts


def proof_sources(path, fresh):
    sources = {}
    for index in range(len(path) + 1):
        ancestor = path[:index]
        for degree in fresh.get(ancestor, {}):
            sources.setdefault(degree, ancestor)
    return sources


def cover(prior, fresh):
    paths = set(prior) | set(fresh)
    ancestors = {path[:i] for path in paths for i in range(len(path))}

    def visit(path=(), degrees=frozenset()):
        active = degrees.union(fresh.get(path, ()))
        if path in prior or active == set(DEGREES):
            yield path, True
        elif path in ancestors:
            for index in range(4):
                yield from visit((*path, index), active)
        else:
            yield path, False

    return list(visit())


def verify_job(job):
    kind, payload = job
    return verify_inherited(*payload) if kind == "inherited" else verify_new(payload)


def verify_jobs(jobs, workers):
    counts = Counter()
    if workers == 1:
        for job in jobs:
            counts.update(verify_job(job))
    else:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for result in pool.map(verify_job, jobs):
                counts.update(result)
    return counts


def summarize(fresh, workers=1):
    prior = catalog()
    jobs = []
    unresolved = []
    selected = defaultdict(list)
    checked = set()
    covered = Fraction(0)
    uncovered = Fraction(0)
    for path, done in cover(prior, fresh):
        vertices = triangle(path)
        normalized_area = area(vertices)
        assert normalized_area == Fraction(1, 4**len(path))
        if done:
            covered += normalized_area
            sources = proof_sources(path, fresh)
            if set(sources) == set(DEGREES):
                for degree, source in sources.items():
                    if (source, degree) not in checked:
                        jobs.append(("fresh", fresh[source][degree]))
                        checked.add((source, degree))
                selected["new"].append(path)
            else:
                row, field = prior[path]
                jobs.append(("inherited", (path, row, field)))
                selected["inherited"].append(path)
        else:
            uncovered += normalized_area
            unresolved.append({"path": path, "triangle": [[str(x) for x in p] for p in vertices],
                               "normalized_area": str(normalized_area),
                               "certified_degrees": sorted({degree for index in range(len(path)+1)
                                                            for degree in fresh.get(path[:index], {})})})
    assert covered + uncovered == 1
    assert (covered == 1) == (len(unresolved) == 0)
    shift = verify_shift_identity()
    quartic = verify_rational(json.loads((HERE.parent / "assault_e55" / "rational_degree_4.json").read_text()))
    source = verify_three_spectrum(json.loads((HERE.parent / "frontier_beyond" / "e55_certificate.json").read_text()))
    assert shift["shift_identity"] == shift["quadratic_kernel"] == "exact"
    assert quartic["verified"] and source["distinct_eigenvalues_max"] == 3
    degree_areas = {}
    additional_jobs = []
    for degree in DEGREES:
        projected = {path: DEGREES for path, proofs in fresh.items() if degree in proofs}
        leaves = [path for path, done in cover(prior, projected) if done]
        degree_areas[str(degree)] = str(sum((area(triangle(path)) for path in leaves), Fraction(0)))
        for path in leaves:
            if degree in fresh.get(path, {}) and (path, degree) not in checked:
                additional_jobs.append(("fresh", fresh[path][degree]))
                checked.add((path, degree))
    counts = verify_jobs(jobs, workers)
    additional = verify_jobs(additional_jobs, workers)
    baseline = Fraction(169, 256)
    return {"baseline_area_fraction": str(baseline), "added_area_fraction": str(covered-baseline),
            "certified_area_fraction": str(covered), "certified_area_in_256_units": str(covered * 256),
            "euclidean_area": str(covered / 2), "uncovered_area_fraction": str(uncovered),
            "full_normalized_triangle_verified": not unresolved, "exact_residual": "0",
            "global_shift_degrees": [2, 4], "triangle_shift_degrees": list(DEGREES),
            "three_spectrum_source_verified": True, "covered_area_by_degree": degree_areas,
            "separately_verified_degree_blocks": additional["ldl_blocks"],
            "cells_verified": sum(map(len, selected.values())), "new_cells_verified": len(selected["new"]),
            "inherited_cells_verified": len(selected["inherited"]),
            **counts, "uncovered_cells": unresolved, "lean_verification": "not_run"}


def read_jsonl(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as source:
        for line in source:
            yield json.loads(line)


def load_proofs(files, endpoint_files, allow_duplicate=False):
    fresh = defaultdict(dict)
    for file in files:
        for data in read_jsonl(file):
            path, degree = tuple(data["path"]), data["degree"]
            assert allow_duplicate or degree not in fresh[path]
            interval = data.get("angular_interval", ["0", "1"])
            assert tuple(map(Fraction, interval)) == (0, 1)
            fresh[path].setdefault(degree, data)
    grouped = defaultdict(dict)
    for file in endpoint_files:
        for item in read_jsonl(file):
            metadata = (tuple(item["path"]), item["degree"], tuple(item["permutation"]),
                        item.get("reverse", False))
            grouped[metadata][item["tangent"]] = item
    for (path, degree, permutation, reverse), records in grouped.items():
        if set(records) == set(range(degree + 1)):
            assert allow_duplicate or degree not in fresh[path]
            fresh[path].setdefault(degree, {"path": path, "degree": degree, "permutation": permutation,
                                            "reverse": reverse, "tangent_certificates": list(records.values())})
    return fresh


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path, nargs="*")
    parser.add_argument("--endpoint", nargs="*", type=Path, default=())
    parser.add_argument("--summary", type=Path)
    parser.add_argument("--only-new", action="store_true")
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=1)
    parser.add_argument("--compact-output", action="store_true")
    options = parser.parse_args()
    fresh = load_proofs(options.certificate, options.endpoint)
    result = ([dict(path=path, degree=degree, **verify_new(data))
               for path, cells in fresh.items() for degree, data in cells.items()]
              if options.only_new else summarize(fresh, options.workers))
    content = json.dumps(result, indent=2) + "\n"
    if options.summary:
        options.summary.write_text(content)
    if options.compact_output and isinstance(result, dict):
        print(json.dumps({key: (len(value) if key == "uncovered_cells" else value)
                          for key, value in result.items()}))
    else:
        print(content, end="")


if __name__ == "__main__":
    main()
