import argparse
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
import json
from math import comb

from gram_model import HERE
from e55_three_spectrum import bernstein_targets, paths_for, verify as verify_three_spectrum
from endpoint_kernel_search import basis_functions
from grid_margin import margin
from grid_search import exact_blocks, ldl_pivots, packed_rows, problem_from_values, recover
from polynomial_gram import compositions
from rational_search import verify as verify_rational
from triangle_gram import targets_for
from triangle_search import CORNERS, ORBITS, collapsed_clusters, outside, subdivide, triangle_strings, verify
from verify_exact import verify_shift_identity


ZERO = Fraction(0)
DEGREES = (3, 5)
OLD = HERE.parent / "assault_e55" / "triangle_adaptive.jsonl"
THREE_SPECTRUM = HERE.parent / "frontier_beyond" / "e55_certificate.json"


@cache
def source_certificates():
    return json.loads(THREE_SPECTRUM.read_text())


def normalize_nodes(nodes):
    unique = sorted(set(nodes))
    if len(unique) < 2:
        return (0, 0, 0, 0), ZERO
    width = unique[-1] - unique[0]
    if len(unique) == 2:
        return tuple(0 if x == unique[0] else 2 for x in nodes), ZERO
    return tuple(unique.index(x) for x in nodes), (unique[1] - unique[0]) / width


@cache
def three_spectrum_grams(degree, t):
    for box in source_certificates():
        left, right = map(Fraction, box["interval"])
        if box["degree"] == degree and left <= t <= right:
            break
    else:
        raise ArithmeticError((degree, t))
    r = (t - left) / (right - left)
    result = [defaultdict(Fraction) for _ in range(3)]
    if "endpoint" in box:
        endpoint, order, width = box["endpoint"], box["order"], Fraction(box["width"])
        if endpoint == 1:
            r = 1 - r
        matrices = exact_blocks(list(map(Fraction, box["exact"])), box["block_sizes"])
        for (c, weight), matrix in zip(product(range(3), (1, 0)), matrices):
            basis = basis_functions(c, endpoint, degree, order, weight, width, box["tensor"],
                                    box.get("independent", False), box.get("reduced", False),
                                    box.get("refined", False))
            feature_values = []
            for terms in basis:
                values = defaultdict(Fraction)
                for paths, a, b, d, coefficient in terms:
                    for path in paths:
                        values[path] += coefficient * r ** (a + b) * (1 - r) ** d
                feature_values.append(values)
            prefactor = r if weight else 1 - r
            for i, left_values in enumerate(feature_values):
                for j, right_values in enumerate(feature_values):
                    value = prefactor * matrix[i][j]
                    for (p, a), (q, b) in product(left_values.items(), right_values.items()):
                        result[c][p, q] += value * a * b
        return result
    separator = box["endpoint_separator"]
    for sector, packed in box["sectors"].items():
        targets = bernstein_targets(degree, left, right, separator, sector)
        order = len(targets) - 1
        factor = t ** degree if separator == 2 and sector == "short" else 1
        if separator == 0 and sector == "short":
            factor = (1 - t) ** 2
        for i, (target, entries) in enumerate(zip(targets, packed)):
            weight = comb(order, i) * r ** i * (1 - r) ** (order - i) * factor
            blocks = [(c, paths) for c, paths in enumerate(paths_for(target, separator, sector)) if paths]
            matrices = exact_blocks(list(map(Fraction, entries)), [len(paths) for _, paths in blocks])
            for (c, paths), matrix in zip(blocks, matrices):
                for j, p in enumerate(paths):
                    for k, q in enumerate(paths):
                        result[c][p, q] += weight * matrix[j][k]
    return result


def point_gram(degree, nodes):
    mapping, t = normalize_nodes(nodes)
    grams = three_spectrum_grams(degree, t)
    blocks = [(c, list(product(range(4), repeat=2))) for c in range(4)]
    vector = []
    for c, paths in blocks:
        for p, q in combinations_with_replacement(paths, 2):
            left = tuple(mapping[i] for i in p)
            right = tuple(mapping[i] for i in q)
            vector.append(grams[mapping[c]][left, right])
    return blocks, vector


def quotient(triangle, powers):
    # A coefficient supported on a face depends only on its active vertices.
    # Coordinates equal at every such vertex may be identified exactly.
    active = [(ZERO, x, y, Fraction(1)) for (x, y), p in zip(triangle, powers) if p]
    columns = list(zip(*active))
    unique = list(dict.fromkeys(columns))
    return tuple(unique.index(column) for column in columns)


def compress_target(target, mapping):
    values = {}
    for word, coefficient in target.items():
        key = tuple(sorted(mapping[i] for i in word))
        if key in values:
            assert coefficient == values[key]
        values[key] = coefficient
    return values


def lift_gram(mapping, blocks, vector):
    matrices = exact_blocks(vector, [len(paths) for _, paths in blocks])
    compact = {
        c: {(p, q): matrix[i][j] for i, p in enumerate(paths) for j, q in enumerate(paths)}
        for (c, paths), matrix in zip(blocks, matrices)
    }
    expanded = [(c, list(product(range(4), repeat=2))) for c in range(4)]
    result = [compact.get(mapping[c], {}).get((tuple(mapping[i] for i in p), tuple(mapping[i] for i in q)), ZERO)
              for c, paths in expanded for p, q in combinations_with_replacement(paths, 2)]
    return expanded, result


def solve_coefficient(values, size, iterations, mask):
    problem, scales, blocks = problem_from_values(values, size, "all", mask)
    if scales is None:
        return None, {"status": "missing_path_or_negative_diagonal"}
    _, point, evidence = problem.solve(iterations, 1e-11)
    floor = evidence["affine_iterate_min_scaled_eigenvalue"]
    if floor <= 0:
        point, _, evidence = margin(problem, 80)
        floor = evidence["affine_min_scaled_eigenvalue"]
    record = recover(point, problem, scales, values, blocks) if floor > 0 else None
    return (None if record is None else (blocks, list(map(Fraction, record["packed"])))), {
        "status": "exact_feasible" if record else "unresolved", "minimum_scaled_eigenvalue": floor,
    }


def verify_coefficient(target, blocks, vector):
    rows, width = packed_rows(blocks)
    assert len(vector) == width
    matrices = list(exact_blocks(vector, [len(paths) for _, paths in blocks]))
    assert all(ldl_pivots(g) is not None for g in matrices)
    for word in ORBITS:
        assert sum(w * vector[i] for i, w in rows.get(word, ())) == target[tuple(sorted(word))]
    return len(matrices)


def solve_triangle(triangle, elevation, clusters, iterations):
    result, checks = {}, {"ldl_blocks": 0, "coefficient_equalities": 0, "lifted_coefficients": 0}
    attempted = defaultdict(int)
    for degree in DEGREES:
        polynomials = targets_for(degree, elevation, triangle)
        degrees = []
        for powers in compositions(degree + elevation, 3):
            values = {word: poly.get(powers, ZERO) if outside(word, clusters) else ZERO
                      for word, poly in polynomials.items()}
            if not any(values.values()):
                degrees.append(None)
                continue
            mapping = tuple(range(4)) if clusters else quotient(triangle, powers)
            width = len(set(mapping))
            point = next((triangle[i] for i, p in enumerate(powers) if p == degree + elevation), None)
            if not clusters and width < 4 and point is not None:
                blocks, vector = point_gram(degree, (ZERO, *point, Fraction(1)))
                checked = True
            else:
                solution, evidence = solve_coefficient(compress_target(values, mapping), width, iterations,
                                                       lambda *word: outside(word, clusters))
                if solution is None:
                    return None, {"degree": degree, "barycentric_power": powers,
                                  "solved_coefficients": dict(attempted), **evidence}
                blocks, vector = solution
                checked = width < 4
                if checked:
                    blocks, vector = lift_gram(mapping, blocks, vector)
            checks["ldl_blocks"] += verify_coefficient(values, blocks, vector)
            checks["coefficient_equalities"] += len(ORBITS)
            checks["lifted_coefficients"] += checked
            attempted[degree] += 1
            degrees.append({"blocks": blocks, "packed": list(map(str, vector))})
        result[str(degree)] = degrees
    return result, checks


def verify_record(record):
    triangle = tuple(tuple(map(Fraction, vertex)) for vertex in record["triangle"])
    assert all(0 <= x <= y <= 1 for x, y in triangle)
    clusters = [set(c) for c in record["clusters"]]
    assert all(1 < len(c) < 4 and c <= set(range(4)) for c in clusters)
    assert len(set().union(*clusters)) == sum(map(len, clusters))
    assert set(map(int, record["certificates"])) == set(DEGREES)
    counts = defaultdict(int)
    for d, certificate in record["certificates"].items():
        degree, elevation = int(d), record["elevation"]
        assert isinstance(elevation, int) and elevation >= 0
        polynomials = targets_for(degree, elevation, triangle)
        for powers, block in zip(compositions(degree + elevation, 3), certificate, strict=True):
            values = {word: poly.get(powers, ZERO) if outside(word, clusters) else ZERO
                      for word, poly in polynomials.items()}
            if block is None:
                assert not any(values.values())
                continue
            assert all(0 <= c < 4 and all(0 <= s < 4 and 0 <= t < 4 for s, t in paths)
                       for c, paths in block["blocks"])
            counts["ldl_blocks"] += verify_coefficient(values, block["blocks"], list(map(Fraction, block["packed"])))
            counts["coefficient_equalities"] += len(ORBITS)
    return dict(counts)


def prior_records():
    return [json.loads(line) for line in OLD.read_text().splitlines()]


def coverage(records):
    old = [row for row in prior_records() if row["status"] == "exact_feasible"]
    assert all(set(map(int, row["packed"])) == set(DEGREES) for row in old)
    inherited = {tuple(row["subdivision_path"]): verify(row) for row in old}
    fresh = {tuple(row["subdivision_path"]): verify_record(row) for row in records}
    assert len(fresh) == len(records)
    all_paths = list(inherited) + list(fresh)
    assert len(all_paths) == len(set(all_paths))
    for path in all_paths:
        assert not any(path[:i] in all_paths for i in range(len(path)))
    for record in [*old, *records]:
        triangle = tuple(tuple(map(Fraction, vertex)) for vertex in CORNERS)
        for child in record["subdivision_path"]:
            assert 0 <= child < 4
            triangle = subdivide(triangle)[child]
        assert triangle_strings(triangle) == record["triangle"]
    source = verify_three_spectrum(source_certificates())
    quadratic = verify_shift_identity()
    quartic = verify_rational(json.loads((OLD.parent / "rational_degree_4.json").read_text()))
    assert quadratic["quadratic_kernel"] == "exact" and quartic["verified"]
    area = sum((Fraction(1, 4 ** len(p)) for p in all_paths), ZERO)
    return {"degrees": DEGREES, "certified_area_fraction": str(area), "exact_residual": "0",
            "full_normalized_triangle_verified": area == 1,
            "cells_verified": len(all_paths), "new_cells_verified": len(fresh),
            "ldl_blocks": sum(x["ldl_blocks"] for x in [*inherited.values(), *fresh.values()]),
            "coefficient_equalities": sum(x["coefficient_equalities"] for x in [*inherited.values(), *fresh.values()]),
            "three_spectrum_source_verified": source["distinct_eigenvalues_max"] == 3,
            "global_shift_coefficients_verified": [2, 4]}


def run(depth, elevations, iterations, records, limit):
    prior = prior_records()
    parents = {tuple(row["subdivision_path"]) for row in prior if row["status"] != "exact_feasible"}
    children = {tuple(row["subdivision_path"])[:-1] for row in prior if row["subdivision_path"]}
    done = {tuple(row["subdivision_path"]) for row in records}
    todo = []
    for path in sorted(parents - children):
        triangle = tuple(tuple(map(Fraction, vertex)) for vertex in CORNERS)
        for child in path:
            triangle = subdivide(triangle)[child]
        todo.append((path, triangle))
    todo.reverse()
    while todo:
        path, triangle = todo.pop()
        if path in done:
            continue
        collapsed = collapsed_clusters(triangle)
        for elevation, clusters in product(elevations, ((), collapsed) if collapsed else ((),)):
            certificates, checks = solve_triangle(triangle, elevation, clusters, iterations)
            if certificates is not None:
                row = {"triangle": triangle_strings(triangle), "subdivision_path": path,
                       "clusters": clusters, "elevation": elevation, "certificates": certificates}
                yield row, {"path": path, "status": "exact_feasible", **checks}
                break
        else:
            yield None, {"path": path, "status": "unresolved", "last_attempt": checks}
            if len(path) < depth:
                todo.extend(reversed([(path + (i,), child) for i, child in enumerate(subdivide(triangle))]))
        if limit:
            limit -= 1
            if not limit:
                break


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--elevation", type=int, nargs="+", default=[0])
    parser.add_argument("--iterations", type=int, default=300)
    parser.add_argument("--limit", type=int, default=0)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    path = HERE / "triangle_certificates.json"
    records = json.loads(path.read_text()) if path.exists() else []
    if not args.verify:
        for row, evidence in run(args.depth, args.elevation, args.iterations, records, args.limit):
            print(json.dumps(evidence), flush=True)
            if row is not None:
                records.append(row)
                temporary = HERE / ".triangle_certificates.pending.json"
                temporary.write_text(json.dumps(records, separators=(",", ":")) + "\n")
                temporary.replace(path)
    result = coverage(records)
    (HERE / "triangle_verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)
