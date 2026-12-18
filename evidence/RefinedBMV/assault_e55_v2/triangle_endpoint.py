import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
from math import comb

from gram_model import HERE
from search import json_factors, lift_entries, normalized_system, primal, recover_primal, save
from triangle_coverage import ORBITS, quotient
from triangle_search import bernstein_values, orbit, triangle_strings


def endpoint_target(triangle, degree, tangent_index):
    # lambda = ((1-r)(1-t), (1-r)t, r). Extract the indicated degree-d
    # Bernstein coefficient in t and keep raw monomials in r and 1-r.
    terms = bernstein_values(triangle, degree)
    targets = defaultdict(Fraction)
    for word, poly in terms.items():
        for (_, b, c), value in poly.items():
            j = tangent_index - b
            if 0 <= j <= c:
                targets[word, c] += value * Fraction(comb(c, j), comb(degree, tangent_index))
    return targets


def endpoint_features(triangle, degree, tangent_index):
    targets = endpoint_target(triangle, degree, tangent_index)
    order = degree // 2
    left = quotient(triangle, (degree - tangent_index, tangent_index, 0))
    right = quotient(triangle, (0, 0, degree))
    for center, weight in product(range(4), (0, 1)):
        features = []
        for i in range(order + 1):
            groups = defaultdict(list)
            for p in product(range(4), repeat=2):
                if p == (center, center):
                    continue
                left_flat = all(left[node] == left[center] for node in p)
                right_flat = all(right[node] == right[center] for node in p)
                left_zero = left[center] == left[0]
                right_zero = right[center] == right[0]
                j = 2 * i + weight
                if left_flat and j < (degree if left_zero else 2):
                    continue
                if right_flat and degree - j < (degree if right_zero else 2):
                    continue
                key = tuple(left[a] for a in p) if j == 0 else tuple(right[a] for a in p) if j == degree else p
                groups[key].append(p)
            for paths in groups.values():
                if any(targets[tuple(sorted((center, s, t, t, s))), 2 * i + weight] > 0 for s, t in paths):
                    features.append((i, paths))
        if features:
            yield center, weight, features


def endpoint_problem(triangle, degree, tangent_index):
    target = endpoint_target(triangle, degree, tangent_index)
    blocks = list(endpoint_features(triangle, degree, tangent_index))
    by_orbit = {(word, j): target[tuple(sorted(word)), j] for word in ORBITS for j in range(degree + 1)}
    rows = defaultdict(dict)
    width = 0
    for center, weight, features in blocks:
        for p, q in combinations_with_replacement(range(len(features)), 2):
            i, left = features[p]
            j, right = features[q]
            for (s, t), (u, v) in product(left, right):
                word, cardinality = orbit((center, s, t, v, u))
                row = rows[word, weight + i + j]
                row[width] = row.get(width, Fraction(0)) + Fraction(1 if p == q else 2, cardinality)
            width += 1
    missing = [key for key, value in by_orbit.items() if value and key not in rows]
    coefficients = [tuple(entries.get(i, 0) for i in range(width)) + (by_orbit[key],)
                    for key, entries in sorted(rows.items())]
    return blocks, coefficients, missing


def check_factors(triangle, degree, tangent_index, factors):
    blocks, rows, missing = endpoint_problem(triangle, degree, tangent_index)
    assert not missing
    sizes = [len(features) for _, _, features in blocks]
    assert [len(block["D"]) for block in factors] == sizes
    lift = [[{i: 1} for i in range(size)] for size in sizes]
    vector = list(lift_entries(lift, factors))
    assert all(sum(x * y for x, y in zip(row, vector)) == row[-1] for row in rows)
    return {"coefficient_residual": "0", "ldl_blocks": len(sizes),
            "coefficient_equalities": len(ORBITS) * (degree + 1)}


def search_triangle(triangle, degree, indices, iterations, name):
    saved = {}
    evidence = {}
    for j in indices:
        blocks, rows, missing = endpoint_problem(triangle, degree, j)
        sizes = [len(features) for _, _, features in blocks]
        item = {"block_sizes": sizes, "equations": len(rows), "status": "unresolved"}
        evidence[str(j)] = item
        if missing:
            item.update({"status": "unrepresented_nonzero_coefficients", "missing_count": len(missing)})
        else:
            system, error = normalized_system(rows, sizes, "congruence")
            item["affine_consistency_error"] = error
            if system is not None:
                point, _, outcome = primal(system, sizes, iterations, "congruence")
                item["primal"] = outcome
                if outcome["scaled_minimum_eigenvalue"] > 0:
                    factors = recover_primal(rows, sizes, point, system)
                    if factors is not None:
                        exact = json_factors(factors)
                        item.update({"status": "exact_feasible", **check_factors(triangle, degree, j, exact)})
                        saved[str(j)] = exact
        print(json.dumps({"tangent_index": j, **item}), flush=True)
    if saved:
        save(name + "_certificate", {"triangle": triangle_strings(triangle), "degree": degree, "LDL": saved})
    complete = len(saved) == degree + 1
    return {"triangle": triangle_strings(triangle), "degree": degree, "exact_triangle_for_degree": complete,
            "tangent_coefficients_verified": len(saved), "tangent_coefficients": evidence}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--triangle", nargs=6, type=Fraction, required=True)
    parser.add_argument("--degree", type=int, choices=(3, 5), required=True)
    parser.add_argument("--indices", type=int, nargs="+")
    parser.add_argument("--iterations", type=int, default=80)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    triangle = tuple(zip(args.triangle[::2], args.triangle[1::2]))
    assert all(0 <= x <= y <= 1 for x, y in triangle)
    suffix = "_".join(f"{x.numerator}d{x.denominator}" for x in args.triangle)
    name = f"triangle_endpoint_degree{args.degree}_{suffix}"
    if args.verify:
        certificate = json.loads((HERE / (name + "_certificate.json")).read_text())
        assert certificate["degree"] == args.degree and certificate["triangle"] == triangle_strings(triangle)
        result = {j: check_factors(triangle, args.degree, int(j), block) for j, block in certificate["LDL"].items()}
        print(json.dumps(result), flush=True)
    else:
        indices = list(range(args.degree + 1)) if args.indices is None else args.indices
        result = search_triangle(triangle, args.degree, indices, args.iterations, name)
        save(name + "_verification", result)
