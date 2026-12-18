import argparse
from collections import defaultdict
from itertools import combinations_with_replacement, product
import json
from math import comb
from pathlib import Path

import numpy as np

from endpoint import endpoint_targets, normal_basis
from search import CYCLE, ORBITS, PATHS, Q, independent_equations, optimize, projected, recover, triangle, exact_blocks


def model(vertices, degree, elevation, grouped, refine=True, coupled=False, mixed=False):
    total = degree + elevation
    original = [endpoint_targets(vertices, degree, t, 0, True) for t in range(degree+1)]
    targets = [{word: [sum(comb(degree, t) * comb(elevation, j-t) * original[t][word][i]
                           for t in range(degree+1) if 0 <= j-t <= elevation)
                        for i in range(degree+1)] for word in original[0]}
               for j in range(total+1)]
    blocks = []
    rows = defaultdict(dict)
    scales = []
    for c, w, z in product(range(4), (0, 1), (0, 1)):
        basis = []
        origin_nodes = (0, *vertices[2], 1)
        coupled_center = (coupled and degree == 5 and w == 0 and (
            (origin_nodes == (0, 0, 0, 1) and c == 3)
            or (origin_nodes == (0, 0, 1, 1) and c in (2, 3))))
        # A pure angular endpoint lives on the quotient for the coincident
        # labels along that entire ray, even when the radial gap is positive.
        for b in range(total//2+1):
            angular = 2*b+z
            if angular in (0, total):
                end = vertices[int(angular == total)]
                nodes = (0, *end, 1)
                labels = tuple(nodes.index(x) for x in nodes)
            else:
                end = tuple((x+y)/2 for x, y in zip(*vertices[:2]))
                labels = tuple(range(4))
            first_labels = labels
            if grouped and angular in (1, total-1):
                end_ray = vertices[int(angular == total-1)]
                x = (0, *end_ray, 1)
                first_labels = tuple(x.index(node) for node in x)
            origin = vertices[2]
            origin_nodes = (0, *origin, 1)

            def angular_path(path):
                s, t = path
                second = labels[t]
                if (grouped and angular == 1 and first_labels[:2] == (0, 0)
                        and c not in (0, 1) and origin_nodes[s] == 0):
                    second = first_labels[t]
                return first_labels[s], second

            features = normal_basis((origin, origin, end), labels[c], degree, 0, w,
                                    targets[angular], "faces", False, refine and not coupled_center)
            for radial, norm in features:
                terms = []
                for a, group, coefficient in radial:
                    lifted = tuple(p for p in PATHS if angular_path(p) in group)
                    if (grouped and origin_nodes == (0, 0, 1, 1) and c < 2 and w == 1
                            and a == 0 and b > 0 and lifted == ((1, 2), (1, 3))):
                        continue
                    if lifted:
                        terms.append((a, b, lifted, coefficient))
                if terms and terms not in [term for term, _ in basis]:
                    basis.append((terms, norm))
        if (coupled and degree == 5 and origin_nodes == (0, 0, 0, 1)
                and c == 2 and w == 1 and z == 0):
            pair = tuple(product(range(2), repeat=2))
            selected = [(terms, norm) for terms, norm in basis if any(
                a == 2 and b == 0 and paths == pair for a, b, paths, coefficient in terms)]
            if selected:
                (terms, norm), = selected
                member = set(pair)
                related = [(other, scale) for other, scale in basis if any(
                    a == 2 and b == 1 and set(paths) <= member for a, b, paths, coefficient in other)]
                basis = [(other, scale) for other, scale in basis if (other, scale) not in related]
                if related:
                    basis.append(([(2, 1, pair, Q(1))], max(scale for _, scale in related)))
                for coordinate in (0, 1):
                    terms.append((2, 1, tuple(path for path in pair if path[coordinate] == 1),
                                  vertices[1][0] / vertices[1][1]))
        if mixed and degree == 5 and origin_nodes == (0, 0, 1, 1) and c in (2, 3):
            near = tuple(product(range(2), repeat=2))
            near_set = set(near)
            base_norm = max(norm for terms, norm in basis if any(paths == near
                                                                 for a, b, paths, coefficient in terms))
            basis = [
                (terms, norm) for terms, norm in basis
                if not any(set(paths) <= near_set and (
                    (w == 0 and (a == 0 or (a == 1 and paths != near)))
                    or (z == 0 and (b == 0 or (b == 1 and paths != near))))
                           for a, b, paths, coefficient in terms)]
            outer = [(0, *v, 1)[c] for v in vertices[:2]]
            step = vertices[1][0]
            for a, b in product(range(degree//2), range(total//2)):
                if (w != 0 or a != 0) and (z != 0 or b != 0):
                    continue
                terms = [(a, b, near, Q(1)), (a, b+1, near, Q(1)),
                         (a+1, b, near, outer[0]), (a+1, b+1, near, outer[1])]
                for coordinate in (0, 1):
                    moving = tuple(path for path in near if path[coordinate] == 1)
                    terms.append((a+1, b+1, moving, step))
                basis.append((terms, base_norm))
        elif coupled_center:
            near = tuple(product(range(origin_nodes.count(0)), repeat=2))
            near_set = set(near)
            base_norm = max(norm for terms, norm in basis if any(a == 0 and paths == near
                                                                 for a, b, paths, coefficient in terms))
            basis = [(terms, norm) for terms, norm in basis
                     if not any(set(paths) <= near_set and (a == 0 or (a == 1 and paths != near))
                                for a, b, paths, coefficient in terms)]
            lower_offset, radius = vertices[0][0], vertices[1][0]
            for b in range(total//2):
                terms = [(0, b, near, Q(1)), (0, b+1, near, Q(1))]
                for coordinate in (0, 1):
                    moving = tuple(path for path in near if path[coordinate] == 1)
                    if lower_offset:
                        terms.append((1, b, moving, lower_offset))
                    terms.append((1, b+1, moving, radius))
                    if origin_nodes[2] == 0:
                        upper = tuple(path for path in near if path[coordinate] == 2)
                        terms.extend(((1, b, upper, vertices[0][1]), (1, b+1, upper, vertices[1][1])))
                basis.append((terms, base_norm))
        if not basis:
            continue
        blocks.append((c, w, z, basis))
        for i, j in combinations_with_replacement(range(len(basis)), 2):
            left, x = basis[i]
            right, y = basis[j]
            offset = len(scales)
            scales.append(x*y)
            for (a, b, p, u), (d, e, q, v) in product(left, right):
                for (s, t), (l, k) in product(p, q):
                    orbit, size = CYCLE[c, s, t, k, l]
                    row = rows[a+d+w, b+e+z, orbit]
                    row[offset] = row.get(offset, 0) + u*v*(1 if i == j else 2)
    rhs = {(i, j, word): target[tuple(sorted(word))][i] * CYCLE[word][1]
           for i in range(degree+1) for j, target in enumerate(targets) for word in ORBITS}
    if any(value and key not in rows for key, value in rhs.items()):
        return None
    return blocks, [(row, rhs[key]) for key, row in sorted(rows.items())], np.array(scales)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--path", required=True)
    parser.add_argument("--angular-interval", type=Q, nargs=2, default=(Q(0), Q(1)))
    parser.add_argument("--permutation", default="120")
    parser.add_argument("--degree", type=int, default=3)
    parser.add_argument("--elevation", type=int, default=0)
    parser.add_argument("--iterations", type=int, default=70)
    parser.add_argument("--mixed", action="store_true")
    parser.add_argument("--coupled", action="store_true")
    parser.add_argument("--unrefined", action="store_true")
    parser.add_argument("--grouped", action="store_true")
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--orthogonal", action="store_true")
    parser.add_argument("--margin", type=float, default=1e-5)
    parser.add_argument("--projector", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    path = tuple(map(int, args.path))
    vertices = tuple(triangle(path)[i] for i in map(int, args.permutation))
    left, right = args.angular_interval
    assert 0 <= left < right <= 1
    endpoints = [tuple((1-t)*x + t*y for x, y in zip(*vertices[:2])) for t in (left, right)]
    vertices = (*endpoints, vertices[2])
    result = model(vertices, args.degree, args.elevation, args.grouped, not args.unrefined, args.coupled, args.mixed)
    if result is None:
        print(json.dumps({"path": path, "status": "missing_nonzero_coefficients"}))
        return
    blocks, system, scales = result
    sizes = [len(b) for _, _, _, b in blocks]
    print(json.dumps({"path": path, "blocks": sizes, "rows": len(system), "columns": len(scales)}), flush=True)
    if args.projector:
        values, outcome = projected(sizes, system, scales, args.iterations, args.margin, orthogonal=args.orthogonal)
    else:
        values, outcome = optimize(sizes, independent_equations(system), scales, args.iterations)
    if args.diagnostic:
        for (c, w, z, basis), matrix in zip(blocks, exact_blocks(values/scales, sizes)):
            eigenvalues, vectors = np.linalg.eigh(matrix)
            if eigenvalues[0] >= 1e-6:
                continue
            print((c, w, z), np.round(eigenvalues[:8], 8), flush=True)
            for index, eig in enumerate(eigenvalues[:4]):
                if eig >= 1e-7:
                    break
                print([(terms, round(float(value), 6)) for (terms, _), value in
                       zip(basis, vectors[:, index]) if abs(value) >= 0.15], flush=True)
    entries = recover(sizes, system, scales, values) if outcome["min_eigenvalue"] > 0 else None
    if entries is not None and args.output:
        record = {"path": path, "degree": args.degree, "permutation": list(map(int, args.permutation)),
                  "angular_elevation": args.elevation, "angular_interval": list(map(str, (left, right))),
                  "corner_blocks": [
                      [c, w, z, [[[a, b, paths, str(coefficient)] for a, b, paths, coefficient in terms]
                                  for terms, _ in basis]]
                      for c, w, z, basis in blocks],
                  "packed": list(map(str, entries))}
        with args.output.open("a") as data:
            data.write(json.dumps(record, separators=(",", ":")) + "\n")
    print(json.dumps({"path": path, "exact": entries is not None, **outcome}), flush=True)


if __name__ == "__main__":
    main()
