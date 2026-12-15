import argparse
import json
import sys
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, lcm, prod
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "frontier_beyond"))
from grid_kernels import Feasibility, compositions, exact_blocks, ldl_pivots, orbit

GRIDS = {
    "four": ("0", "1/4", "1/2", "1"),
    "five": ("0", "1/8", "1/4", "1/2", "1"),
    "six": ("0", "1/16", "1/8", "1/4", "1/2", "1"),
    "eight": ("0", "1/32", "1/16", "1/8", "1/4", "1/2", "3/4", "1"),
    "wide_close": ("0", "1/1000", "2/5", "401/1000", "1"),
    "near_scalar": ("0", "9/10", "99/100", "999/1000", "1"),
    "uniform_five": ("0", "1/4", "1/2", "3/4", "1"),
}


def defect_polynomial(degree):
    return {
        power: comb(9, 5 - degree) - 126 * (max(power) <= 1)
        for power in compositions(degree, 5)
    }


def values_for(nodes, degree):
    # Integer evaluation on a shared denominator preserves small defects.
    denominator = lcm(*(node.denominator for node in nodes))
    powers = [[int(node * denominator) ** j for j in range(degree + 1)] for node in nodes]
    coefficients = defect_polynomial(degree)
    return {
        word: Fraction(sum(c * prod(powers[i][j] for i, j in zip(word, power))
                           for power, c in coefficients.items()), denominator ** degree)
        for word in combinations_with_replacement(range(len(nodes)), 5)
    }


def path_blocks(size, sectors):
    for c in range(size):
        paths = [pair for pair in product(range(size), repeat=2) if pair != (c, c)]
        if sectors == "all":
            yield c, paths
        elif sectors == "extreme":
            for block in ([p for p in paths if max(p) <= c],
                          [p for p in paths if min(p) >= c]):
                if block:
                    yield c, block
        elif sectors == "sign":
            for signs in product((False, True), repeat=2):
                block = [p for p in paths if tuple(i < c for i in p) == signs]
                if block:
                    yield c, block


def problem_for(nodes, degree, sectors):
    values = values_for(nodes, degree)
    problem, scales, blocks = problem_from_values(values, len(nodes), sectors)
    return problem, scales, values, blocks


def problem_from_values(values, size, sectors, path_mask=lambda c, s, t: True):
    blocks = []
    exact_rows = {}
    scaled_blocks = []
    for center, paths in path_blocks(size, sectors):
        paths = [(s, t) for s, t in paths if path_mask(center, s, t)]
        if not paths:
            continue
        entries = []
        diagonals = {(s, t): values[tuple(sorted((center, s, t, t, s)))] for s, t in paths}
        if min(diagonals.values()) < 0:
            return "negative_scaling_diagonal", None, blocks
        paths = [p for p in paths if diagonals[p] > 0]
        if not paths:
            continue
        blocks.append((center, paths))
        scales = {p: float(diagonals[p]) ** 0.5 for p in paths}
        for left, right in combinations_with_replacement(paths, 2):
            s, t = left
            u, v = right
            key, cardinality = orbit((center, s, t, v, u))
            weight = Fraction(1 if left == right else 2, cardinality)
            scale = scales[left] * scales[right]
            assert scale > 0
            entries.append((key, float(weight) * scale))
            exact_rows.setdefault(key, []).append((weight, scale))
        scaled_blocks.append((len(paths), entries))
    scales = {key: sum(float(weight) * scale for weight, scale in row)
              for key, row in exact_rows.items()}
    all_orbits = {orbit(word)[0] for word in product(range(size), repeat=5)}
    missing = sorted(key for key in all_orbits - set(scales) if values[tuple(sorted(key))])
    if missing:
        return missing, None, blocks
    targets = {key: float(values[tuple(sorted(key))]) / scale for key, scale in scales.items()}
    scaled = [(n, [(key, weight / scales[key]) for key, weight in entries])
              for n, entries in scaled_blocks]
    return Feasibility(scaled, targets), scales, blocks


def packed_rows(blocks):
    offset = 0
    rows = {}
    for center, paths in blocks:
        for left, right in combinations_with_replacement(paths, 2):
            s, t = left
            u, v = right
            key, cardinality = orbit((center, s, t, v, u))
            weight = Fraction(1 if left == right else 2, cardinality)
            rows.setdefault(key, []).append((offset, weight))
            offset += 1
    return rows, offset


def recover(point, problem, scales, values, blocks):
    rows, width = packed_rows(blocks)
    entry_scales = np.empty(width)
    for key, locations in rows.items():
        for index, weight in locations:
            entry_scales[index] = problem.weights[index] * scales[key] / float(weight)
    unscaled = entry_scales * point
    sizes = [len(paths) for _, paths in blocks]
    base = lcm(*(value.denominator for value in values.values()))
    for digits in (10, 14, 18, 22):
        denominator = base * 10 ** digits
        entries = [Fraction(round(float(x) * denominator), denominator) for x in unscaled]
        for key, locations in rows.items():
            index, weight = max(locations, key=lambda item: entry_scales[item[0]])
            residual = values[tuple(sorted(key))] - sum(w * entries[i] for i, w in locations)
            entries[index] += residual / weight
        pivots = [ldl_pivots(matrix) for matrix in exact_blocks(entries, sizes)]
        if all(p is not None for p in pivots):
            return {"packed": list(map(str, entries)), "positive_pivots": [sum(x > 0 for x in p) for p in pivots]}
    return None


def verify(entry):
    nodes = tuple(map(Fraction, entry["nodes"]))
    values = values_for(nodes, entry["degree"])
    blocks = list(path_blocks(len(nodes), entry["sectors"]))
    entries = list(map(Fraction, entry["exact"]["packed"]))
    rows, width = packed_rows(blocks)
    assert len(entries) == width
    count = 0
    for key in {orbit(word)[0] for word in product(range(len(nodes)), repeat=5)}:
        assert sum(w * entries[i] for i, w in rows.get(key, ())) == values[tuple(sorted(key))]
        count += 1
    sizes = [len(paths) for _, paths in blocks]
    pivots = [ldl_pivots(matrix) for matrix in exact_blocks(entries, sizes)]
    assert all(p is not None for p in pivots)
    assert [sum(x > 0 for x in p) for p in pivots] == entry["exact"]["positive_pivots"]
    return {"exact_orbit_equalities": count, "ordered_path_equalities": len(nodes) ** 5,
            "exact_residual": "0", "ldl_blocks": len(sizes)}


def run(nodes, degree, sectors, iterations):
    problem, scales, values, blocks = problem_for(nodes, degree, sectors)
    evidence = {"nodes": list(map(str, nodes)), "degree": degree, "sectors": sectors}
    if scales is None:
        if isinstance(problem, str):
            return {**evidence, "status": problem}
        return {**evidence, "missing_nonzero_orbit_count": len(problem),
                "first_missing_orbit": problem[0], "status": "exact_inconsistent"}
    positive, point, statistics = problem.solve(iterations, 1e-12)
    evidence.update(statistics)
    evidence.update({
        "equations": len(problem.targets),
        "blocks": [len(paths) for _, paths in blocks],
        "absolute_psd_residual": float(max(abs(problem.linear(positive) - problem.targets) *
                                           np.array(list(scales.values())))),
    })
    if statistics["affine_iterate_min_scaled_eigenvalue"] > 0:
        evidence["exact"] = recover(point, problem, scales, values, blocks)
    if evidence.get("exact"):
        evidence.update(verify(evidence))
        evidence["status"] = "exact_feasible"
    else:
        evidence["status"] = "not_resolved"
    return evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--grid", choices=GRIDS, default="five")
    parser.add_argument("--nodes", nargs="+", type=Fraction)
    parser.add_argument("--degree", choices=(2, 3, 4, 5), type=int, default=5)
    parser.add_argument("--sectors", choices=("all", "extreme", "sign"), default="all")
    parser.add_argument("--iterations", type=int, default=2500)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify(json.loads(args.verify.read_text())), indent=2))
    else:
        nodes = tuple(args.nodes or map(Fraction, GRIDS[args.grid]))
        result = run(nodes, args.degree, args.sectors, args.iterations)
        if args.output:
            args.output.write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps({k: v for k, v in result.items() if k != "exact"}, indent=2))
