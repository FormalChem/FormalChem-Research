import argparse
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
from math import comb, prod

import numpy as np


GRIDS = {
    "wide_close": ("0", "1/1000", "1/100", "1/25", "1/10", "1/4",
                   "2/5", "401/1000", "3/5", "4/5", "9/10", "1"),
    "near_scalar": ("0", "1/10", "3/10", "1/2", "9/10", "19/20",
                    "99/100", "991/1000", "997/1000", "1"),
}


def compositions(total, size):
    if size == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for tail in compositions(total - first, size - 1):
                yield (first, *tail)


def grid_values(roots, degree, size):
    power = [{j: value ** j for j in range(degree * size + 1)} for value in roots]
    exponents = list(compositions(degree, size))
    count = comb(degree + size - 1, size - 1)
    values = {}
    for key in combinations_with_replacement(range(len(roots)), size):
        tables = [power[i] for i in key]
        complete = sum(prod(table[size * p] for table, p in zip(tables, term))
                       for term in exponents)
        geometric = prod(table[degree] for table in tables)
        values[key] = (complete - count * geometric) / count
    return values


def quadrilateral(i, j, k, l):
    return min((i, j, k, l), (j, k, l, i), (k, l, i, j), (l, i, j, k),
               (i, l, k, j), (l, k, j, i), (k, j, i, l), (j, i, l, k))


class Feasibility:
    def __init__(self, blocks, targets):
        # Each matrix entry participates in one orbit equation. Store upper
        # triangles and use the symmetric Frobenius metric for projection.
        self.blocks = []
        self.targets = np.array(list(targets.values()), dtype=float)
        row = {key: i for i, key in enumerate(targets)}
        groups, weights, metrics = [], [], []
        for size, entries in blocks:
            upper = np.triu_indices(size)
            block_groups, block_weights = zip(*entries)
            self.blocks.append((upper, slice(len(groups), len(groups) + len(entries))))
            groups.extend(row[key] for key in block_groups)
            weights.extend(block_weights)
            metrics.extend(np.where(upper[0] == upper[1], 1, 2))
        self.groups = np.array(groups)
        self.weights = np.array(weights)
        self.metrics = np.array(metrics)
        self.norms = self.linear(self.weights / self.metrics)
        assert np.all(self.norms > 0)

    def linear(self, vector):
        return np.bincount(self.groups, self.weights * vector, minlength=len(self.targets))

    def affine(self, vector):
        correction = (self.targets - self.linear(vector)) / self.norms
        return vector + self.weights / self.metrics * correction[self.groups]

    def cone(self, vector):
        answer = vector.copy()
        for upper, sl in self.blocks:
            matrix = np.zeros((upper[0][-1] + 1,) * 2)
            matrix[upper] = matrix[upper[1], upper[0]] = vector[sl]
            eig, basis = np.linalg.eigh(matrix)
            if eig[0] < 0:
                matrix = (basis * np.maximum(eig, 0)) @ basis.T
                answer[sl] = matrix[upper]
        return answer

    def spectrum(self, vector):
        spectra = []
        for upper, sl in self.blocks:
            matrix = np.zeros((upper[0][-1] + 1,) * 2)
            matrix[upper] = matrix[upper[1], upper[0]] = vector[sl]
            spectra.append(np.linalg.eigvalsh(matrix))
        return spectra

    def solve(self, limit, tolerance, start=None):
        iterate = self.affine(np.zeros(len(self.groups)) if start is None else start)
        best_residual = float("inf")
        for step in range(limit + 1):
            positive = self.cone(iterate)
            affine = self.affine(2 * positive - iterate)
            residual = max(abs(self.linear(positive) - self.targets))
            fixed_point_error = max(abs(affine - positive))
            if residual < best_residual:
                best_residual = residual
                best = positive
                best_step = step
            if residual < tolerance and fixed_point_error < tolerance:
                break
            iterate += 1.55 * (affine - positive)
        projected = self.affine(best)
        return best, projected, {
            "iterations": step,
            "best_iteration": best_step,
            "numerically_feasible": bool(residual < tolerance and fixed_point_error < tolerance),
            "psd_iterate_coefficient_max_residual": best_residual,
            "psd_iterate_min_scaled_eigenvalue": min(s[0] for s in self.spectrum(best)),
            "affine_iterate_coefficient_max_residual": max(abs(self.linear(projected) - self.targets)),
            "affine_iterate_min_scaled_eigenvalue": min(s[0] for s in self.spectrum(projected)),
            "last_fixed_point_max_residual": fixed_point_error,
        }


def cubic(values, size):
    blocks = []
    rescalers = {}
    for i in range(size):
        vertices = [j for j in range(size) if j != i]
        diagonal = {j: float(values[tuple(sorted((i, j, j)))]) for j in vertices}
        entries = []
        for j, k in combinations_with_replacement(vertices, 2):
            weight = (diagonal[j] * diagonal[k]) ** 0.5
            key = tuple(sorted((i, j, k)))
            rescalers[key] = rescalers.get(key, 0) + weight
            entries.append((key, weight))
        blocks.append((len(vertices), entries))
    scaled = {key: float(values[key]) / weight for key, weight in rescalers.items()}
    scaled_blocks = [(size, [(key, weight / rescalers[key]) for key, weight in entries])
                     for size, entries in blocks]
    return Feasibility(scaled_blocks, scaled), rescalers


def quartic(values, nodes, aware):
    from quartic_certificate import centered, schur

    size = len(nodes)
    blocks = []
    rescalers = {}
    initial = []

    def coefficient(key, weight):
        rescalers[key] = rescalers.get(key, 0) + weight
        return key, weight

    for i, k in combinations_with_replacement(range(size), 2):
        vertices = [j for j in range(size) if i != k or j != i]
        diagonal = {j: float(values[tuple(sorted((i, j, k, j)))]) for j in vertices}
        entries = []
        for j, l in combinations_with_replacement(vertices, 2):
            key = quadrilateral(i, j, k, l)
            alternate = tuple(sorted((j, l))), tuple(sorted((i, k)))
            weight = 1 if alternate == ((i, k), (j, l)) else 0.5
            scale = (diagonal[j] * diagonal[l]) ** 0.5
            entries.append(coefficient(key, weight * scale))
            initial.append(float(centered(nodes[i], nodes[k], nodes[j], nodes[l], pure=not aware)) / (35 * scale))
        blocks.append((len(vertices), entries))
    if aware:
        pairs = list(product(range(size), repeat=2))
        entries = []
        for (i, j), (k, l) in combinations_with_replacement(pairs, 2):
            key = quadrilateral(j, i, k, l)
            # Count the occurrences of this upper-triangular entry in the
            # eight rotations and reversals of its own scalar cycle.
            cycle = (j, i, k, l)
            reversed_cycle = cycle[::-1]
            edge = tuple(sorted(((i, j), (k, l))))
            multiplicity = 0
            for directions in (cycle, reversed_cycle):
                for shift in range(4):
                    a, b, c, d = directions[shift:] + directions[:shift]
                    multiplicity += tuple(sorted(((b, a), (c, d)))) == edge
            if i != j and k != l:
                left = float(values[tuple(sorted((i, i, j, j)))])
                right = float(values[tuple(sorted((k, k, l, l)))])
                scale = (left * right) ** 0.5
                entries.append(coefficient(key, multiplicity / 8 * scale))
                initial.append(float(schur(nodes[i], nodes[j], nodes[k], nodes[l])) / (35 * scale))
        blocks.append((size * (size - 1), entries))
    targets = {key: float(values[tuple(sorted(key))]) / weight for key, weight in rescalers.items()}
    scaled_blocks = [(size, [(key, weight / rescalers[key]) for key, weight in entries])
                     for size, entries in blocks]
    return Feasibility(scaled_blocks, targets), rescalers, np.array(initial)


def cubic_start(roots, degree, values):
    from cubic_certificates import centered, extreme_grid

    size = len(roots)
    triples = [(i, j, k) for i in range(size) for j, k in combinations_with_replacement(
        [v for v in range(size) if v != i], 2)]
    if degree in (3, 4, 6, 12):
        nodes = roots if degree == 4 else [root**3 for root in roots]
        entries = [centered(degree, nodes[i], nodes[j], nodes[k]) / comb(degree+2, 2)
                   for i, j, k in triples]
        evidence = {"formula": "rational_gram_cauchy"}
    else:
        _, entries, centers = extreme_grid(roots, degree)
        evidence = {"formula": "extreme_walk", "centers": centers}
    vector = np.array([float(entry) / (float(values[tuple(sorted((i,j,j)))]) *
                                        float(values[tuple(sorted((i,k,k)))]))**0.5
                       for (i, j, k), entry in zip(triples, entries)])
    return vector, evidence


def run(grid, degrees, iterations, output, cold):
    roots = tuple(map(Fraction, GRIDS[grid]))
    size = len(roots)
    records = []
    for degree, copies in degrees:
        values = grid_values(roots, degree, copies)
        for aware in (False, True) if copies == 4 else (False,):
            start, evidence = None, None
            if copies == 3:
                problem, rescalers = cubic(values, size)
                if not cold:
                    start, evidence = cubic_start(roots, degree, values)
            else:
                problem, rescalers, known = quartic(values, [root**4 for root in roots], aware)
                if not cold:
                    start = known
                    evidence = {"formula": ("opposite_vertices_plus_opposite_edges_schur" if aware
                                            else "opposite_vertices")}
            positive, projected, result = problem.solve(iterations, 5e-14, start)
            residuals = abs(problem.linear(positive) - problem.targets) * list(rescalers.values())
            result.update({"case": [degree, copies], "psd_aware_quartic": aware,
                           "coefficient_equations_nontrivial": len(problem.targets),
                           "max_defect_residual": max(residuals),
                           "affine_scaled_block_spectra": [s.tolist() for s in problem.spectrum(projected)]})
            if evidence:
                result["initial_certificate"] = evidence
            records.append(result)
            print(json.dumps({k: v for k, v in result.items()
                              if k not in ("affine_scaled_block_spectra", "initial_certificate")}), flush=True)
    with open(output + ".json", "w", encoding="utf-8") as out:
        json.dump({"grid": grid, "a_roots": GRIDS[grid],
                   "a_nodes": {str(m): [str(x ** m) for x in roots] for _, m in degrees},
                   "records": records}, out, indent=2, allow_nan=False)
        out.write("\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("grid", choices=GRIDS)
    parser.add_argument("output")
    parser.add_argument("--iterations", type=int, default=3000)
    parser.add_argument("--quartic-only", action="store_true")
    parser.add_argument("--cold", action="store_true")
    args = parser.parse_args()
    cases = [(4, 4)] if args.quartic_only else [(n, 3) for n in (*range(3, 10), 12)] + [(4, 4)]
    run(args.grid, cases, args.iterations, args.output, args.cold)
