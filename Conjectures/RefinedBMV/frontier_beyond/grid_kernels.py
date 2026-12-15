import argparse
import json
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, prod
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "kernel_general"))
from kernel_sdp import Feasibility, compositions
from polynomial_gram import exact_blocks, ldl_pivots


@lru_cache(maxsize=None)
def defect(nodes, degree, roots=None):
    length = len(nodes)
    count = comb(degree + length - 1, length - 1)
    return (sum(prod(x**p for x, p in zip(nodes, powers))
                for powers in compositions(degree, length))
            - count * (prod(x**(degree // length) for x in nodes)
                       if roots is None else prod(roots)**degree)) / count


@lru_cache(maxsize=None)
def orbit(cycle):
    rotations = {word[i:] + word[:i] for word in (cycle, cycle[::-1])
                 for i in range(len(cycle))}
    return min(rotations), len(rotations)


def pentagonal(values, size, path_mask=lambda c, s, t: True):
    blocks = []
    exact_entries = []
    rescalers = {}
    for c in range(size):
        diag = {(s, t): float(values[tuple(sorted((c, s, t, t, s)))])
                for s, t in product(range(size), repeat=2)}
        assert min(diag.values()) >= 0
        paths = [pair for pair, diagonal in diag.items()
                 if diagonal and path_mask(c, *pair)]
        entries = []
        for (s, t), (u, v) in combinations_with_replacement(paths, 2):
            cycle, count = orbit((c, s, t, v, u))
            weight = Fraction(1 if (s, t) == (u, v) else 2, count)
            scale = (diag[s, t] * diag[u, v]) ** 0.5
            entries.append((cycle, float(weight) * scale))
            exact_entries.append((cycle, weight, scale))
            rescalers[cycle] = rescalers.get(cycle, 0) + float(weight) * scale
        if entries:
            blocks.append((len(paths), entries))
    targets = {key: float(values[tuple(sorted(key))]) / scale
               for key, scale in rescalers.items()}
    scaled = [(size, [(key, weight / rescalers[key]) for key, weight in entries])
              for size, entries in blocks]
    all_cycles = {orbit(word)[0] for word in product(range(size), repeat=5)}
    assert all(values[tuple(sorted(key))] == 0 for key in all_cycles - set(targets))
    return Feasibility(scaled, targets), rescalers, exact_entries


def opposite_vertices(values, size, aware):
    blocks = []
    exact_entries = []
    rescalers = {}

    def append(entries, cycle, weight, scale):
        entries.append((cycle, float(weight)*scale))
        exact_entries.append((cycle, weight, scale))
        rescalers[cycle] = rescalers.get(cycle, 0) + float(weight)*scale

    for i, k in combinations_with_replacement(range(size), 2):
        vertices = [j for j in range(size) if i != k or j != i]
        diagonal = {j: float(values[tuple(sorted((i, j, k, j)))]) for j in vertices}
        entries = []
        for j, l in combinations_with_replacement(vertices, 2):
            weight = Fraction(1) if (i, k) == (j, l) else Fraction(1, 2)
            append(entries, orbit((i, j, k, l))[0], weight, (diagonal[j]*diagonal[l])**0.5)
        blocks.append((len(vertices), entries))
    if aware:
        paths = [(i, j) for i, j in product(range(size), repeat=2) if i != j]
        entries = []
        for (i, j), (k, l) in combinations_with_replacement(paths, 2):
            cycle = (j, i, k, l)
            pair = tuple(sorted(((i, j), (k, l))))
            count = 0
            for word in (cycle, cycle[::-1]):
                for shift in range(4):
                    a, b, c, d = word[shift:]+word[:shift]
                    count += tuple(sorted(((b, a), (c, d)))) == pair
            scale = float(values[tuple(sorted((i, i, j, j)))] *
                          values[tuple(sorted((k, k, l, l)))])**0.5
            append(entries, orbit(cycle)[0], Fraction(count, 8), scale)
        blocks.append((len(paths), entries))
    targets = {key: float(values[tuple(sorted(key))])/scale for key, scale in rescalers.items()}
    scaled = [(n, [(key, weight/rescalers[key]) for key, weight in entries])
              for n, entries in blocks]
    return Feasibility(scaled, targets), rescalers, exact_entries


def recover_grid(point, entries, values, sizes):
    # Rounding in affine coordinates: pivot on the largest scaled weight
    # per orbit, then convert to unscaled rational kernel entries.
    groups = {}
    for i, (key, weight, scale) in enumerate(entries):
        groups.setdefault(key, []).append((i, weight, scale))
    for digits in (8, 10, 12, 14):
        vector = [None] * len(point)
        for key, group in groups.items():
            i, weight, scale = max(group, key=lambda row: row[1] * row[2])
            remainder = values[tuple(sorted(key))]
            for j, other_weight, other_scale in group:
                if j != i:
                    vector[j] = Fraction(float(point[j] * other_scale)).limit_denominator(10**digits)
                    remainder -= other_weight * vector[j]
            vector[i] = remainder / weight
        matrices = list(exact_blocks(vector, sizes))
        pivots = [ldl_pivots(matrix) for matrix in matrices]
        if all(block is not None for block in pivots):
            for key, group in groups.items():
                assert sum(weight * vector[i] for i, weight, _ in group) == values[tuple(sorted(key))]
            return {
                "coefficient_residual": "0",
                "matrix_upper_triangles": list(map(str, vector)),
                "positive_ldl_pivots": [sum(pivot > 0 for pivot in block) for block in pivots],
            }
    return None


def run(degree, length, nodes, iterations):
    size = len(nodes)
    roots = nodes if degree % length else None
    nodes = tuple(x**length for x in roots) if roots else nodes
    values = {ids: defect(tuple(nodes[i] for i in ids), degree,
                          tuple(roots[i] for i in ids) if roots else None)
              for ids in combinations_with_replacement(range(size), length)}
    for aware in (False,) if length == 5 else (False, True):
        if length == 5:
            problem, scales, entries = pentagonal(values, size)
        else:
            problem, scales, entries = opposite_vertices(values, size, aware)
        positive, projected, evidence = problem.solve(iterations, 1e-12)
        evidence.update({
            "case": [degree, length],
            "nodes": list(map(str, nodes)),
            "kernel": ("centered_two_edge_paths" if length == 5 else
                       "opposite_vertices_and_schur" if aware else "opposite_vertices"),
            "coefficient_equations": len(problem.targets),
            "kernel_block_sizes": [int(upper[0][-1] + 1) for upper, _ in problem.blocks],
            "absolute_defect_residual": max(abs(problem.linear(positive) - problem.targets)
                                            * np.array(list(scales.values()))),
        })
        if roots:
            evidence["spectral_roots"] = list(map(str, roots))
        if evidence["affine_iterate_min_scaled_eigenvalue"] > 0:
            evidence["exact_grid_certificate"] = recover_grid(
                projected, entries, values, evidence["kernel_block_sizes"])
        yield evidence


def verify_grid(entry):
    degree, length = entry["case"]
    nodes = tuple(map(Fraction, entry["nodes"]))
    roots = tuple(map(Fraction, entry["spectral_roots"])) if "spectral_roots" in entry else None
    if roots is not None:
        assert tuple(x**length for x in roots) == nodes
    size = len(nodes)
    values = {ids: defect(tuple(nodes[i] for i in ids), degree,
                          tuple(roots[i] for i in ids) if roots is not None else None)
              for ids in combinations_with_replacement(range(size), length)}
    packed = entry["exact_grid_certificate"]["matrix_upper_triangles"]
    block_sizes = entry["kernel_block_sizes"]
    assert len(packed) == sum(n*(n+1)//2 for n in block_sizes)
    matrices = list(exact_blocks(list(map(Fraction, packed)), block_sizes))
    assert all(ldl_pivots(block) is not None for block in matrices)

    def dictionary(paths, matrix):
        return {(p, q): matrix[i][j] for i, p in enumerate(paths) for j, q in enumerate(paths)}

    if length == 5:
        kernels = [dictionary([p for p in product(range(size), repeat=2) if p != (c, c)], matrix)
                   for c, matrix in enumerate(matrices)]
    else:
        opposite_pairs = tuple(combinations_with_replacement(range(size), 2))
        kernels = {(i, k): dictionary([j for j in range(size) if i != k or j != i], matrix)
                   for (i, k), matrix in zip(opposite_pairs, matrices)}
        aware = entry["kernel"] == "opposite_vertices_and_schur"
        if aware:
            schur = dictionary([p for p in product(range(size), repeat=2) if p[0] != p[1]], matrices[-1])
    for cycle in product(range(size), repeat=length):
        if length == 5:
            weight = Fraction(sum(kernels[c].get(((s, t), (u, v)), 0)
                                  for c, s, t, v, u in
                                  (cycle[i:]+cycle[:i] for i in range(5))), 5)
        else:
            x, y, z, w = cycle
            weight = Fraction(kernels[tuple(sorted((x, z)))].get((y, w), 0)
                              + kernels[tuple(sorted((y, w)))].get((z, x), 0), 2)
            if aware:
                weight += Fraction(sum(schur.get(((b, a), (c, d)), 0)
                                       for word in (cycle, cycle[::-1])
                                       for a, b, c, d in (word[i:]+word[:i] for i in range(4))), 8)
        assert weight == values[tuple(sorted(cycle))]
    return {"case": entry["case"], "nodes": entry["nodes"], "kernel": entry["kernel"],
            "psd_blocks_verified": len(matrices), "ordered_path_equalities": size**length,
            "exact_maximum_residual": "0"}


if __name__ == "__main__":
    if sys.argv[1:2] == ["--verify"]:
        files = [json.loads(Path(path).read_text()) for path in sys.argv[2:]]
        print(json.dumps([verify_grid(row) for data in files for row in data
                          if row.get("exact_grid_certificate")], indent=2))
        raise SystemExit
    parser = argparse.ArgumentParser()
    parser.add_argument("degree", type=int)
    parser.add_argument("length", choices=(4, 5), type=int)
    parser.add_argument("nodes", nargs="+", type=Fraction)
    parser.add_argument("--iterations", type=int, default=6000)
    args = parser.parse_args()
    print(json.dumps(list(run(args.degree, args.length, args.nodes, args.iterations)),
                     indent=2, allow_nan=False))
