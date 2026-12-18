import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
from math import comb, sqrt
from pathlib import Path

import numpy as np

from search import CYCLE, ORBITS, PATHS, Q, label_map, optimize, projected, recover, triangle
from triangle_search import bernstein_values


def endpoint_targets(vertices, degree, tangent, elevation, reverse):
    values = bernstein_values(vertices, degree)
    output = {}
    for word, polynomial in values.items():
        radial = [Fraction(0) for _ in range(degree + 1)]
        for (_, b, c), coefficient in polynomial.items():
            index = tangent - b
            if 0 <= index <= c:
                power = degree - c if reverse else c
                radial[power] += coefficient * Fraction(comb(c, index), comb(degree, tangent))
        output[word] = [sum(radial[a] * comb(elevation, j-a) for a in range(degree+1)
                            if 0 <= j-a <= elevation) for j in range(degree+elevation+1)]
    return output


def normal_basis(vertices, center, degree, elevation, weight, targets, mode, reverse, refine=True):
    left = label_map(vertices, (0, 0, 1) if reverse else (1, 1, 0))
    right = label_map(vertices, (1, 1, 0) if reverse else (0, 0, 1))
    at_right = [(0, *vertex, 1) for vertex in (vertices[:2] if reverse else vertices[2:])]
    width = max(x[i] - x[left[i]] for x in at_right for i in range(4)) or 1
    separated = mode == "separated"
    if separated:
        mode = "faces"
    reduced = mode != "independent"
    classes = defaultdict(list)
    for path in PATHS:
        if path != (center, center):
            classes[tuple(left[i] for i in path)].append(path)
    basis = []
    for coarse_path, paths in classes.items():
        flat = coarse_path == (left[center],) * 2
        if flat and separated:
            continue
        if flat:
            order = degree if left[center] == 0 else 2
            models = [(tuple([path]), (max(order - weight, 0) + 1) // 2, 0)
                      for path in paths]
        elif mode in ("loose", "faces") and weight:
            if (mode == "faces" and coarse_path[0] != coarse_path[1]
                    and all(left.count(label) > 1 for label in coarse_path)):
                models = [(tuple(paths), 0, 0)]
                for dimension in (0, 1):
                    for label in sorted({p[dimension] for p in paths})[1:]:
                        models.append((tuple(p for p in paths if p[dimension] == label), 0, 0))
                models.extend((tuple([path]), 1, 0) for path in paths[1:] if all(
                    path[i] != min(p[i] for p in paths) for i in (0, 1)))
            elif mode == "faces" and left.count(coarse_path[0]) > 1:
                models = [(tuple(paths), 0, 0), *((tuple([path]), 1, 0) for path in paths[1:])]
            else:
                models = [(tuple([path]), 0, 0) for path in paths]
        elif not reduced:
            models = [(tuple(paths), 0, 0), *((tuple([path]), 1, 1) for path in paths[1:])]
        else:
            models = [(tuple(paths), 0, 0)]
            for split in ((0,), (1,), (0, 1)):
                coordinates = [sorted({p[i] for p in paths})[1:] for i in split]
                for values in product(*coordinates):
                    group = tuple(p for p in paths if all(p[i] == x for i, x in zip(split, values)))
                    if group:
                        models.append((group, len(split), len(split)))
        for group, minimum, scale_power in models:
            for a in range(minimum, (degree+elevation) // 2 + 1):
                j = 2 * a + weight
                diagonal = [targets[tuple(sorted((center, s, t, t, s)))][j] for s, t in group]
                if max(diagonal) <= 0:
                    continue
                if len(set((right[s], right[t]) for s, t in group)) == 1 and j == degree + elevation:
                    # The opposite boundary may be degenerate too.
                    if all(right[s] == right[center] == right[t] for s, t in group):
                        continue
                scale = 1.
                if scale_power:
                    scale = float(width) ** scale_power
                basis.append(([(a, group, Q(1))], sqrt(float(max(diagonal))) * scale))
        if refine and mode == "faces" and degree == 5 and weight == 0 and coarse_path == (0, 0) and not flat:
            offset = next((i for i, (terms, _) in enumerate(basis) if terms == [(0, tuple(paths), Q(1))]), None)
            if offset is not None:
                base = targets[tuple(sorted((center, 0, 0, 0, 0)))]
                merged = []
                kept = []
                for terms, norm in basis:
                    (power, group, coefficient), = terms
                    if power == 1 and len(group) < len(paths) and set(group) <= set(paths):
                        field = next(index for index in range(2) if len({p[index] for p in group}) == 1)
                        value = group[0][field]
                        shifted = targets[tuple(sorted((center, value, 0, 0, 0)))]
                        merged.append((power, group, (shifted[1] - base[1]) / base[0]))
                    else:
                        kept.append((terms, norm))
                basis[offset][0].extend(merged)
                basis = kept
    return basis


def difference_rows(rows, rhs, labels, degree):
    for word in ORBITS:
        supports = [[(label, 1)] if labels[label] == label else [(label, 1), (labels[label], -1)]
                    for label in word]
        orbit_factors = defaultdict(Fraction)
        for terms in product(*supports):
            key, count = CYCLE[tuple(label for label, _ in terms)]
            sign = (-1) ** sum(weight == -1 for _, weight in terms)
            orbit_factors[key] += Fraction(sign, count)
        for power in range(degree + 1):
            output = defaultdict(Fraction)
            value = Fraction(0)
            for key, coefficient in orbit_factors.items():
                if not coefficient:
                    continue
                value += coefficient * rhs[power, key]
                for column, factor in rows.get((power, key), {}).items():
                    output[column] += coefficient * factor
            row = {column: factor for column, factor in output.items() if factor}
            if row or value:
                yield row, value


def cell_system(vertices, degree, elevation, tangent, mode, difference, reverse):
    targets = endpoint_targets(vertices, degree, tangent, elevation, reverse)
    if mode == "separated":
        labels = label_map(vertices, (0, 0, 1) if reverse else (1, 1, 0))
        targets = {word: ([Q(0)]*(degree+elevation+1) if len({labels[u] for u in word}) == 1 else poly)
                   for word, poly in targets.items()}
    blocks = []
    rows = defaultdict(dict)
    scales = []
    for center, weight in product(range(4), (0, 1)):
        basis = normal_basis(vertices, center, degree, elevation, weight, targets, mode, reverse)
        if not basis:
            continue
        blocks.append((center, weight, basis))
        for i, j in combinations_with_replacement(range(len(basis)), 2):
            left_terms, x = basis[i]
            right_terms, y = basis[j]
            index = len(scales)
            scales.append(x * y)
            for (a, left, f), (b, right, g) in product(left_terms, right_terms):
                for (s, t), (u, v) in product(left, right):
                    word = CYCLE[center, s, t, v, u][0]
                    row = rows[a+b+weight, word]
                    row[index] = row.get(index, 0) + f*g*(1 if i == j else 2)
    rhs = {(i, word): targets[tuple(sorted(word))][i] * CYCLE[word][1]
           for i in range(degree + elevation + 1) for word in ORBITS}
    if any(val and key not in rows for key, val in rhs.items()):
        return None
    if difference:
        system = list(difference_rows(rows, rhs, label_map(vertices, (0, 0, 1) if reverse else (1, 1, 0)), degree + elevation))
        if any(not row and value for row, value in system):
            return None
        system = [(row, value) for row, value in system if row]
    else:
        system = [(row, rhs[key]) for key, row in sorted(rows.items())]
    return blocks, system, np.array(scales)


def solve(vertices, degree, elevation, tangent, mode, iterations, projector, difference, reverse, warm=None):
    result = cell_system(vertices, degree, elevation, tangent, mode, difference, reverse)
    if result is None:
        return None, {"status": "missing_nonzero_coefficients"}
    blocks, system, scales = result
    sizes = [len(basis) for _, _, basis in blocks]
    if warm is not None and len(warm) == len(scales):
        candidate, evidence = projected(sizes, system, scales, 250, warm=warm)
        if evidence["min_eigenvalue"] > 0:
            exact = recover(sizes, system, scales, candidate)
            if exact is not None:
                return encode(tangent, elevation, blocks, exact), {**evidence, "status": "exact_feasible"}
    candidate, evidence = (projected if projector else optimize)(sizes, system, scales, iterations)
    evidence.update({"sizes": sizes, "rows": len(system), "status": "unresolved"})
    if evidence["min_eigenvalue"] <= 0:
        return None, evidence
    exact = recover(sizes, system, scales, candidate)
    if exact is None:
        return None, {**evidence, "status": "rational_recovery_failed"}
    return encode(tangent, elevation, blocks, exact), {**evidence, "status": "exact_feasible"}


def encode(tangent, elevation, blocks, exact):
    return {"tangent": tangent, "elevation": elevation, "blocks": [
        [center, weight, [[[power, paths, str(coefficient)] for power, paths, coefficient in terms] for terms, _ in basis]]
        for center, weight, basis in blocks], "packed": list(map(str, exact))}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--path", required=True)
    parser.add_argument("--permutation", default="012")
    parser.add_argument("--degree", nargs="+", type=int, default=(3, 5))
    parser.add_argument("--tangent", nargs="+", type=int)
    parser.add_argument("--mode", choices=("tensor", "independent", "loose", "faces", "separated"), default="tensor")
    parser.add_argument("--reverse", action="store_true")
    parser.add_argument("--difference", action="store_true")
    parser.add_argument("--projector", action="store_true")
    parser.add_argument("--elevation", type=int, default=0)
    parser.add_argument("--iterations", type=int, default=60)
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    path = tuple(map(int, options.path))
    permutation = tuple(map(int, options.permutation))
    assert sorted(permutation) == [0, 1, 2]
    vertices = tuple(triangle(path)[i] for i in permutation)
    for degree in options.degree:
        available = {}
        if options.output and options.output.exists():
            for line in options.output.read_text().splitlines():
                item = json.loads(line)
                if (tuple(item["path"]) == path and item["degree"] == degree
                        and tuple(item["permutation"]) == permutation
                        and item.get("reverse", False) == options.reverse
                        and item["elevation"] == options.elevation):
                    available[item["tangent"]] = np.array([float(Q(entry)) for entry in item["packed"]])
        requested = options.tangent if options.tangent is not None else [0, degree, *range(1, degree)]
        for tangent in requested:
            if tangent in available:
                continue
            left = max((i for i in available if i < tangent), default=None)
            right = min((i for i in available if i > tangent), default=None)
            warm = None
            if left is not None and right is not None and len(available[left]) == len(available[right]):
                warm = ((right-tangent) * available[left] + (tangent-left) * available[right]) / (right-left)
            elif available:
                warm = available[min(available, key=lambda j: abs(tangent-j))]
            proof, result = solve(vertices, degree, options.elevation, tangent, options.mode, options.iterations,
                                  options.projector, options.difference, options.reverse, warm)
            if proof is not None:
                available[tangent] = np.array([float(Q(entry)) for entry in proof["packed"]])
            print(json.dumps({"path": path, "degree": degree, "tangent": tangent, **result}), flush=True)
            if proof is not None and options.output:
                with options.output.open("a") as handle:
                    handle.write(json.dumps({"path": path, "degree": degree, "permutation": permutation, "reverse": options.reverse,
                                            "separated": options.mode == "separated", **proof}, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
