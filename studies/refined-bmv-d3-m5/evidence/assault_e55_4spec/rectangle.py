import argparse
from collections import defaultdict
from itertools import combinations_with_replacement, product
import json
from pathlib import Path

import numpy as np

from endpoint import normal_basis
from grid_search import defect_polynomial
from polynomial_gram import multiply
from search import CYCLE, ORBITS, PATHS, Q, exact_blocks, projected, recover, triangle
from triangle_search import WORDS


def target_grid(radius, degree, lower):
    nodes = ({}, {(1, 0): radius, (1, 1): radius},
             {(0, 0): Q(1), (1, 0): Q(1), (0, 1): 1-radius, (1, 1): 1-radius},
             {power: Q(1) for power in product((0, 1), repeat=2)})
    if lower:
        nodes = (nodes[0], nodes[1], {(1, 0): radius, (0, 1): radius, (1, 1): 2*radius}, nodes[3])
    powers = [[{(0, 0): Q(1)}] for _ in nodes]
    for power, node in zip(powers, nodes):
        for _ in range(degree):
            power.append(multiply(power[-1], node) if node else {})
    out = [dict() for _ in range(degree+1)]
    for word in WORDS:
        polynomial = defaultdict(Q)
        for exponents, coefficient in defect_polynomial(degree).items():
            pieces = [powers[label][exponent] for label, exponent in zip(word, exponents)]
            if coefficient and all(pieces):
                term = multiply(*pieces)
                for key, value in term.items():
                    polynomial[key] += coefficient * value
        for j in range(degree+1):
            out[j][word] = [polynomial[i, j] for i in range(degree+1)]
    return out


def model(radius, degree, lower):
    targets = target_grid(radius, degree, lower)
    blocks, scales = [], []
    rows = defaultdict(dict)
    near = tuple(product(range(2), repeat=2))
    members = set(near)
    for c, rw, tw in product(range(4), (0, 1), (0, 1)):
        basis = []
        for b in range(degree//2+1):
            angular = 2*b+tw
            angle = Q(0) if angular == 0 else Q(1) if angular == degree else Q(1, 2)
            y = 1-radius*angle
            labels = (0, 1, 2, 2) if angle == 0 else (0, 1, 2, 3)
            first = (0, 1, 2, 2) if angular == 1 else labels
            vertices = ((0, y), (0, y), (radius, y))
            if lower:
                labels = (0, 1, 1, 3) if angle == 0 else (0, 1, 2, 3)
                first = (0, 1, 1, 3) if angular == 1 else labels
                vertices = ((0, radius*angle), (0, radius*angle), (radius, radius*(1+angle)))
            radial = normal_basis(vertices, labels[c], degree, 0, rw, targets[angular],
                                  "faces", False, False)
            for terms, norm in radial:
                lifted = [(a, b, tuple(p for p in PATHS if (first[p[0]], labels[p[1]]) in paths), v)
                          for a, paths, v in terms]
                lifted = [(a, b, paths, coefficient) for a, b, paths, coefficient in lifted if paths and not (
                    not lower and degree == 5 and c < 2 and rw == 1 and tw == 0
                    and a == 0 and b == 0 and paths == ((1, 2), (1, 3)))]
                if lifted and lifted not in [prior for prior, _ in basis]:
                    basis.append((lifted, norm))
        if degree == 5 and c in (2, 3) and rw == 0:
            amplitudes = [norm for terms, norm in basis if any(
                a == 0 and paths == near for a, b, paths, coefficient in terms)]
            if amplitudes:
                norm = max(amplitudes)
                basis = [(terms, norm) for terms, norm in basis if not any(
                    set(paths) <= members and (a == 0 or (a == 1 and paths != near))
                    for a, b, paths, coefficient in terms)]
                if lower and c == 2:
                    terms = [(0, 2, near, Q(1))]
                    for coordinate in (0, 1):
                        moving = tuple(p for p in near if p[coordinate] == 1)
                        terms.extend(((1, 1, moving, Q(1)), (1, 2, moving, Q(1))))
                    basis.append((terms, norm))
                else:
                    for b in range(degree//2):
                        terms = [(0, b, near, Q(1)), (0, b+1, near, 1-radius if c == 2 else Q(1))]
                        for coordinate in (0, 1):
                            moving = tuple(p for p in near if p[coordinate] == 1)
                            terms.extend(((1, b, moving, radius), (1, b+1, moving, radius)))
                        basis.append((terms, norm))
        if not basis:
            continue
        blocks.append((c, rw, tw, basis))
        for i, j in combinations_with_replacement(range(len(basis)), 2):
            left, x = basis[i]
            right, y = basis[j]
            offset = len(scales)
            scales.append(x*y)
            for (a, b, p, u), (d, e, q, v) in product(left, right):
                for (s, t), (l, k) in product(p, q):
                    orbit = CYCLE[c, s, t, k, l][0]
                    row = rows[a+d+rw, b+e+tw, orbit]
                    row[offset] = row.get(offset, 0) + u*v*(1 if i == j else 2)
    rhs = {(i, j, word): target[tuple(sorted(word))][i] * CYCLE[word][1]
           for i in range(degree+1) for j, target in enumerate(targets) for word in ORBITS}
    if any(value and key not in rows for key, value in rhs.items()):
        return None
    return blocks, [(row, rhs[key]) for key, row in sorted(rows.items())], np.array(scales)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lower", action="store_true")
    parser.add_argument("--path", default="1111")
    parser.add_argument("--degree", type=int, choices=(3, 5), default=5)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--iterations", type=int, default=3000)
    parser.add_argument("--output", type=Path)
    options = parser.parse_args()
    path = tuple(map(int, options.path))
    radius = max(max(x, y-x if options.lower else 1-y) for x, y in triangle(path))
    assert 0 < radius <= Q(1, 2)
    result = model(radius, options.degree, options.lower)
    if result is None:
        print(json.dumps({"status": "missing_nonzero_coefficients"}))
        return
    blocks, system, scales = result
    sizes = [len(basis) for _, _, _, basis in blocks]
    print(json.dumps({"path": path, "radius": str(radius), "blocks": sizes, "rows": len(system)}), flush=True)
    values, result = projected(sizes, system, scales, options.iterations)
    if options.diagnostic:
        for (c, rw, tw, basis), matrix in zip(blocks, exact_blocks(values/scales, sizes)):
            spectrum, eigenspace = np.linalg.eigh(matrix)
            if spectrum[0] >= 1e-7:
                continue
            print((c, rw, tw), np.round(spectrum[:6], 10), flush=True)
            for i, eig in enumerate(spectrum):
                if eig >= 1e-7:
                    break
                print([(terms, round(float(coefficient), 5)) for (terms, _), coefficient
                       in zip(basis, eigenspace[:, i]) if abs(coefficient) >= 0.12], flush=True)
    entries = recover(sizes, system, scales, values) if result["min_eigenvalue"] > 0 else None
    if entries is not None and options.output:
        record = {"path": path, "degree": options.degree, "rectangle_radius": str(radius),
                  "lower_rectangle": options.lower, "corner_blocks": [[c, rw, tw, [[[r, t, paths, str(value)] for r, t, paths, value in terms]
                                                  for terms, _ in basis]] for c, rw, tw, basis in blocks],
                  "packed": list(map(str, entries))}
        with options.output.open("a") as destination:
            destination.write(json.dumps(record, separators=(",", ":")) + "\n")
    print(json.dumps({"path": path, "exact": entries is not None, **result}), flush=True)


if __name__ == "__main__":
    main()
