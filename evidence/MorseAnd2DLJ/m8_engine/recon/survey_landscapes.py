#!/usr/bin/env python3
"""Search small untruncated LJ and Morse cluster landscapes."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import math
import os
import time

for variable in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np
from scipy.optimize import brentq, minimize

RANGES = (2.5, 3.0, 3.2, 3.5, 3.7, 3.8, 3.9, 4.0, 4.2, 4.5, 5.0, 6.0, 7.0, 8.0, 10.0)
RANDOM_RANGES = (3.0, 3.5, 4.0, 6.0, 8.0, 10.0)
LJ_TAU = ("0.1", "0.2", "0.3", "0.4", "0.5")
MORSE_TAU = (*LJ_TAU, "0.6")
ENERGY_TOL = 1e-9
DISTANCE_TOL = 1e-7
GRADIENT_TOL = 1e-13
HESSIAN_TOL = 1e-7
EXTENDED = np.longdouble
CCD = "https://www-wales.ch.cam.ac.uk/~wales/CCD/jon/structures/Morse/"
# Cambridge Cluster Database 8A and 8B points files at rho=6.
MORSE_8A = np.array([
    [-.357943798843941, .484847030772083, .280845417857238],
    [-.416761002513456, -.101238265689339, -.508119506288902],
    [-.733814602759236, -.437998360612335, .369992967993395],
    [.220737076878098, -.256523434359690, .572254695699536],
    [-.011561328479343, -.922634799117377, -.125846274834508],
    [.625130842027771, .618854803444181, .305705663028004],
    [.553908900949884, -.127011801311289, -.345157077856109],
    [.120186265681394, .741851885697296, -.550028826775126],
])
MORSE_8B = np.array([
    [-.309527001339098, .198701022740889, .072530970771979],
    [-.195419245319042, -.131553696091679, -.855624295665995],
    [-.597732467783071, -.497826467793748, .721132584155445],
    [.363257464757155, -.236716471716775, .664249985853501],
    [-.064513687760534, -.754452851641187, -.081822173118729],
    [.496242828889996, .705572922485505, .350697855669374],
    [.611138642775006, -.054948527351906, -.279325884727439],
    [.156406406956218, .771106422310765, -.591839042938619],
])


class Potential:
    def __init__(self, n, dimension, rho=None):
        self.n, self.dimension, self.rho = n, dimension, rho
        self.i, self.j = np.triu_indices(n, k=1)
        self.incidence = np.eye(n)[self.i] - np.eye(n)[self.j]
        self.identity = np.eye(dimension)

    def evaluate(self, position, hessian=False):
        position = position.reshape(self.n, self.dimension)
        difference = position[self.i] - position[self.j]
        squared = np.sum(difference * difference, axis=1)
        distance = np.sqrt(squared)
        # Only exact coincidences need a denominator surrogate during line search.
        safe_squared = np.where(squared > 0, squared, 1e-24)
        if self.rho is None:
            exponent = -3 * np.log(safe_squared)
            deviation = np.expm1(exponent)
            q = np.exp(exponent)
            first_over_r = -12 * q * deviation / safe_squared
            second = 12 * q * (6 + 13 * deviation) / safe_squared
        else:
            exponent = self.rho * (1 - distance)
            deviation = np.expm1(exponent)
            q = np.exp(exponent)
            first_over_r = -2 * self.rho * q * deviation / np.sqrt(safe_squared)
            second = 2 * self.rho**2 * q * (1 + 2 * deviation)
        values = q * (deviation - 1)
        gradient = (self.incidence.T @ (first_over_r[:, None] * difference)).ravel()
        if not hessian:
            return np.sum(values), gradient

        outer = difference[:, :, None] * difference[:, None, :]
        blocks = (second - first_over_r)[:, None, None] * outer / safe_squared[:, None, None]
        blocks += first_over_r[:, None, None] * self.identity
        full = np.zeros((self.n, self.n, self.dimension, self.dimension), dtype=position.dtype)
        full[self.i, self.j] = -blocks
        full[self.j, self.i] = -blocks
        np.add.at(full, (self.i, self.i), blocks)
        np.add.at(full, (self.j, self.j), blocks)
        size = position.size
        return np.sum(values), gradient, full.transpose(0, 2, 1, 3).reshape(size, size), distance, values


def rigid_complement(position):
    position = np.asarray(position, dtype=float)
    n, dimension = position.shape
    centered = position - position.mean(axis=0)
    rigid = [np.broadcast_to(axis, position.shape).ravel() for axis in np.eye(dimension)]
    if dimension == 2:
        rigid.append(np.column_stack((-centered[:, 1], centered[:, 0])).ravel())
    else:
        rigid.extend(np.cross(axis, centered).ravel() for axis in np.eye(3))
    u, singular, _ = np.linalg.svd(np.column_stack(rigid), full_matrices=True)
    rank = int(np.count_nonzero(singular > 1e-10))
    return u[:, rank:], rank


def norm(vector):
    return np.sqrt(np.sum(vector * vector))


def newton_polish(potential, position):
    position = np.asarray(position, dtype=EXTENDED).reshape(potential.n, potential.dimension)
    position = position - position.mean(axis=0)
    for _ in range(8):
        _, gradient, hessian, _, _ = potential.evaluate(position, hessian=True)
        residual = norm(gradient)
        if residual < EXTENDED("2e-16"):
            break
        basis, _ = rigid_complement(position)
        reduced = basis.T @ hessian.astype(float) @ basis
        try:
            step = basis @ np.linalg.solve(reduced, basis.T @ gradient.astype(float))
        except np.linalg.LinAlgError:
            break
        if norm(step) > 0.15:
            break
        trial = position - step.reshape(position.shape)
        if norm(potential.evaluate(trial)[1]) >= residual:
            break
        position = trial
    return position


def optimize(potential, start):
    x = np.asarray(start, dtype=float)
    x = (x - x.mean(axis=0)).ravel()
    coarse = minimize(
        potential.evaluate, x, jac=True, method="L-BFGS-B",
        options={"ftol": 3e-15, "gtol": 2e-9, "maxiter": 450, "maxls": 35},
    )
    position = newton_polish(potential, coarse.x)
    residual = norm(potential.evaluate(position)[1])
    if residual > 1e-8 and np.isfinite(residual):
        x = position.astype(float).ravel()
        basis, _ = rigid_complement(position)

        def restricted(step):
            return potential.evaluate(x + basis @ step, hessian=True)

        refined = minimize(
            lambda step: restricted(step)[0], np.zeros(basis.shape[1]), method="trust-ncg",
            jac=lambda step: basis.T @ restricted(step)[1],
            hess=lambda step: basis.T @ restricted(step)[2] @ basis,
            options={"gtol": 1e-9, "maxiter": 100},
        )
        position = newton_polish(potential, x + basis @ refined.x)
    energy, gradient, hessian, distance, values = potential.evaluate(position, hessian=True)
    if np.any(distance == 0):
        return "coincident_particles", None
    residual = float(norm(gradient))
    if residual >= GRADIENT_TOL or not np.isfinite(residual):
        return "gradient_above_tolerance", None

    basis, rank = rigid_complement(position)
    if rank != (3 if potential.dimension == 2 else 6):
        return "rank_deficient", None
    eigenvalues = np.linalg.eigvalsh(basis.T @ hessian.astype(float) @ basis)
    status = "minimum"
    if eigenvalues[0] < -HESSIAN_TOL:
        status = "saddle"
    elif eigenvalues[0] <= HESSIAN_TOL:
        status = "nearly_flat"
    return status, {
        "position": position, "energy": energy, "residual": residual, "eigenvalues": eigenvalues,
        "distances": np.sort(distance), "pair_values": values,
    }


def survey_starts(potential, starts, minima, stats, saddles=None):
    for source, start in starts:
        stats["starts_by_source"][source] += 1
        status, stationary = optimize(potential, start)
        stats["outcomes"][status] += 1
        if status == "minimum":
            distinct = minima
        elif status == "saddle" and saddles is not None:
            distinct = saddles
        else:
            continue
        for index, prior in enumerate(distinct):
            if (abs(stationary["energy"] - prior["energy"]) <= ENERGY_TOL
                    and np.max(np.abs(stationary["distances"] - prior["distances"])) <= DISTANCE_TOL):
                if stationary["residual"] < prior["residual"]:
                    stationary["hits"] = prior["hits"] + 1
                    distinct[index] = stationary
                else:
                    prior["hits"] += 1
                break
        else:
            stationary["hits"] = 1
            distinct.append(stationary)
    minima.sort(key=lambda item: item["energy"])
    if saddles is not None:
        saddles.sort(key=lambda item: item["energy"])


def new_stats():
    return {"starts_by_source": Counter(), "outcomes": Counter()}


def polygon(n, radius=1, angle=0):
    theta = angle + np.arange(n) * (2 * np.pi / n)
    return radius * np.column_stack((np.cos(theta), np.sin(theta)))


def lattice(points):
    return np.asarray(points) @ np.array([[1, 0], [.5, np.sqrt(3) / 2]])


def planar_seeds(n):
    seeds = [polygon(n, .5 / np.sin(np.pi / n))]
    if n >= 4:
        seeds.append(np.vstack((np.zeros(2), polygon(n - 1))))
    shapes = {
        4: [[(0, 0), (1, 0), (0, 1), (1, 1)]],
        5: [[(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)],
            [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)]],
        6: [[(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (0, 2)],
            [(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)]],
        7: [[(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]],
    }
    seeds.extend(lattice(points) for points in shapes.get(n, []))
    if n >= 8:
        hexagon = np.vstack((np.zeros(2), polygon(6)))
        for angle in range(3) if n == 9 else range(1):
            caps = polygon(6, np.sqrt(3), np.pi / 6)[[0, angle + 1]]
            seeds.append(np.vstack((hexagon, caps[:n - 7])))
    return seeds


def planar_growth(minima):
    # Add a particle at either equilateral site of an existing short edge.
    seen = []
    for minimum in minima[:24]:
        position = np.asarray(minimum["position"], dtype=float)
        for a, b in combinations(position, 2):
            difference = b - a
            if norm(difference) > 1.15:
                continue
            perpendicular = np.sqrt(3) / 2 * np.array([-difference[1], difference[0]])
            for sign in (-1, 1):
                candidate = (a + b) / 2 + sign * perpendicular
                if np.min(np.linalg.norm(position - candidate, axis=1)) < .78:
                    continue
                extended = np.vstack((position, candidate))
                i, j = np.triu_indices(len(extended), k=1)
                spectrum = np.sort(np.linalg.norm(extended[i] - extended[j], axis=1))
                if any(np.max(np.abs(spectrum - prior)) < 1e-7 for prior in seen):
                    continue
                seen.append(spectrum)
                yield "geometric_growth", extended


def random_start(rng, n, dimension, growth):
    points = [np.zeros(dimension)]
    while len(points) < n:
        direction = rng.normal(size=dimension)
        direction /= norm(direction)
        if growth:
            point = points[rng.integers(len(points))] + rng.uniform(.84, 1.22) * direction
        else:
            point = rng.uniform(0, .52 * n**(1 / dimension))**(1 / dimension) * direction
        if min(norm(point - previous) for previous in points) >= .60:
            points.append(point)
    return np.array(points)


def regular_bipyramid(n):
    radius = .5 / np.sin(np.pi / n)
    ring = np.column_stack((polygon(n, radius), np.zeros(n)))
    height = np.sqrt(1 - radius**2)
    return np.vstack((ring, [0, 0, height], [0, 0, -height]))


def cap_face(shape, indices):
    a, b, c = shape[list(indices)]
    face = (a + b + c) / 3
    normal = np.cross(b - a, c - a)
    normal /= norm(normal)
    if normal @ (face - shape.mean(axis=0)) < 0:
        normal = -normal
    return face + np.sqrt(2 / 3) * normal


def morse_seeds(n):
    tbp = regular_bipyramid(3)
    pbp = regular_bipyramid(5)
    octa = np.vstack((np.eye(3), -np.eye(3))) / np.sqrt(2)
    tet = np.array([(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]) / np.sqrt(8)
    square = np.column_stack((polygon(4, 1 / np.sqrt(2)), np.zeros(4)))
    faces = [(i, (i + 1) % 3, pole) for i in range(3) for pole in (3, 4)]
    if n == 5:
        return {
            "D3h trigonal bipyramid": tbp,
            "C4v square pyramid": np.vstack((square, [0, 0, 1 / np.sqrt(2)])),
        }
    if n == 6:
        return {
            "Oh octahedron": octa,
            "C2v bicapped tetrahedron": np.vstack((tet, cap_face(tet, (0, 1, 2)), cap_face(tet, (0, 1, 3)))),
        }
    if n == 7:
        caps = [cap_face(tbp, faces[i]) for i in (0, 1)]
        skew_caps = [caps[0] + [0, 0, .13], caps[1]]
        return {
            "D5h pentagonal bipyramid": pbp,
            "C3v capped octahedron": np.vstack((octa, cap_face(octa, (0, 1, 2)))),
            "C2v bicapped trigonal bipyramid": np.vstack((tbp, *caps)),
            "same-pole bicapped trigonal bipyramid": np.vstack((tbp, *[cap_face(tbp, faces[i]) for i in (0, 2)])),
            "Cs skew bicapped trigonal bipyramid": np.vstack((tbp, *skew_caps)),
            "C2 skew bicapped trigonal bipyramid": np.vstack((tbp, *[cap_face(tbp, faces[i]) for i in (0, 3)])),
        }
    height = np.sqrt(np.cos(np.pi / 4)) / 2
    antiprism = np.vstack((
        np.column_stack((square[:, :2], np.full(4, height))),
        np.column_stack((polygon(4, 1 / np.sqrt(2), np.pi / 4), np.full(4, -height))),
    ))
    cap = cap_face(octa, (0, 1, 2))
    return {
        "D2d triangular dodecahedron (CCD 8A)": MORSE_8A,
        "Cs capped pentagonal bipyramid (CCD 8B)": MORSE_8B,
        "geometric capped pentagonal bipyramid": np.vstack((pbp, cap_face(pbp, (0, 1, 5)))),
        "D3d oppositely bicapped octahedron": np.vstack((octa, cap, -cap)),
        "C2v adjacent bicapped octahedron": np.vstack((octa, cap, cap_face(octa, (0, 1, 5)))),
        "other bicapped octahedron": np.vstack((octa, cap, cap_face(octa, (0, 4, 5)))),
        "Td stellated tetrahedron": np.vstack((tet, -5 * tet / 3)),
        "D4d square antiprism": antiprism,
    }


def symmetry(position, tolerance=2e-7):
    position = np.asarray(position, dtype=float)
    position = position - position.mean(axis=0)
    n, dimension = position.shape
    distances = np.linalg.norm(position[:, None] - position, axis=2)
    signatures = np.sort(distances, axis=1)
    candidates = np.max(np.abs(signatures[:, None] - signatures), axis=2) < tolerance
    matrices = []

    def match(permutation, used):
        index = len(permutation)
        if index == n:
            matrix = np.linalg.lstsq(position, position[permutation], rcond=None)[0]
            if np.max(np.abs(position @ matrix - position[permutation])) < tolerance:
                matrices.append(matrix)
            return
        for target in np.flatnonzero(candidates[index]):
            if target in used:
                continue
            if np.all(np.abs(distances[index, :index] - distances[target, permutation]) < tolerance):
                match([*permutation, target], used | {target})

    match([], set())
    proper = [matrix for matrix in matrices if np.linalg.det(matrix) > 0]
    improper = [matrix for matrix in matrices if np.linalg.det(matrix) < 0]
    if dimension == 2:
        return (f"C{len(proper)}v" if len(proper) > 1 else "Cs") if improper else f"C{len(proper)}"

    identity = np.eye(3)
    inversion = any(np.max(np.abs(matrix + identity)) < 1e-5 for matrix in improper)
    mirrors = [matrix for matrix in improper if abs(np.trace(matrix) - 1) < 1e-5]
    if len(proper) == 1:
        return "Cs" if mirrors else ("Ci" if inversion else "C1")
    rotations = []
    for matrix in proper:
        cosine = np.clip((np.trace(matrix) - 1) / 2, -1, 1)
        angle = np.arccos(cosine)
        if angle > 1e-5:
            order = min(k for k in range(2, 61) if abs(k * angle / (2 * np.pi) - round(k * angle / (2 * np.pi))) < 1e-5)
            _, _, vh = np.linalg.svd(matrix - identity)
            rotations.append((order, vh[-1]))
    max_order = max(order for order, _ in rotations)
    axes = [axis for order, axis in rotations if order == max_order]
    horizontal = any(norm(matrix @ axis + axis) < 1e-5 for matrix in mirrors for axis in axes)
    if len(proper) == 12 and max_order == 3:
        return "Th" if inversion else ("Td" if improper else "T")
    if len(proper) == 24 and max_order == 4:
        return "Oh" if improper else "O"
    if len(proper) == 60 and max_order == 5:
        return "Ih" if improper else "I"
    if len(proper) == 2 * max_order:
        return f"D{max_order}" + ("h" if horizontal else ("d" if improper else ""))
    if improper and not mirrors:
        return f"S{2 * max_order}"
    return f"C{max_order}" + ("h" if horizontal else ("v" if mirrors else ""))


def distance_shells(distances):
    groups = []
    for distance in distances:
        if not groups or distance - groups[-1][0] > DISTANCE_TOL:
            groups.append([])
        groups[-1].append(distance)
    return [{"distance": float(np.mean(group)), "multiplicity": len(group)} for group in groups]


def geometry(n, dimension, group, short_edges, degrees):
    if dimension == 2:
        return {
            (3, 3): "equilateral triangle",
            (4, 5): "rhombus",
            (5, 7): "two-row trapezoid",
            (6, 9): {"C3v": "triangular patch", "Cs": "centered hexagon with one ring vacancy"}.get(group, "six-site triangular-lattice patch"),
            (7, 12): "centered hexagon",
            (8, 14): "capped centered hexagon" if group == "Cs" else "eight-site triangular-lattice patch",
            (9, 16): "adjacently bicapped centered hexagon" if degrees == (2, 2, 3, 3, 3, 4, 4, 5, 6) else "nine-site triangular-lattice patch",
        }.get((n, short_edges), f"planar cluster with {short_edges} short edges")
    if n == 7 and group == "C3v" and degrees == (3, 3, 3, 5, 5, 5, 6):
        return "same-pole bicapped trigonal bipyramid"
    if n == 8 and group == "C2v":
        return {
            (3, 3, 4, 4, 5, 5, 6, 6): "bicapped octahedron with caps sharing an edge",
            (3, 3, 4, 5, 5, 5, 5, 6): "bicapped octahedron with caps sharing one vertex",
        }.get(degrees, "eight-site C2v cluster")
    return {
        (5, "D3h"): "trigonal bipyramid",
        (5, "C4v"): "square pyramid",
        (6, "Oh"): "octahedron",
        (6, "C2v"): "bicapped tetrahedron",
        (7, "D5h"): "pentagonal bipyramid",
        (7, "C3v"): "capped octahedron",
        (7, "C2v"): "bicapped trigonal bipyramid",
        (7, "Cs"): "skew seven-site cluster",
        (7, "C2"): "skew bicapped trigonal bipyramid",
        (8, "D2d"): "triangular dodecahedron (CCD 8A)",
        (8, "Cs"): "capped pentagonal bipyramid (CCD 8B)" if degrees == (3, 4, 4, 4, 5, 5, 6, 7) else "eight-site mirror-symmetric cluster",
        (8, "D3d"): "oppositely bicapped octahedron",
        (8, "Td"): "stellated tetrahedron",
        (8, "D4d"): "square antiprism",
    }.get((n, group), f"{n}-site cluster with {short_edges} short edges")


def exact_string(value):
    return np.format_float_positional(value, precision=19, unique=False, trim="k")


def energy_bound_radius(slack, rho):
    margin = np.sqrt(max(EXTENDED(0), slack))
    if rho is None:
        return np.exp(-np.log1p(margin) / 6)
    return max(EXTENDED(0), 1 - np.log1p(margin) / rho)


def weak_edge_bounds(slack, taus):
    return {tau: int(np.floor(slack / (1 - EXTENDED(tau)))) for tau in taus}


def morse_value(distance, rho):
    exponent = rho * (1 - distance)
    return np.exp(exponent) * (np.expm1(exponent) - 1)


def morse_distance_roots(tau, rho):
    root = np.sqrt(1 - tau)
    return {
        "r_short": float(1 - np.log1p(root) / rho),
        "r_weak": float(1 - np.log(tau / (1 + root)) / rho),
    }


def shell_separation(minimum, rho, group):
    distances = minimum["distances"]
    # The CCD 8A/8B contact counts define the two near-neighbor shells.
    count = {"D2d": 18, "Cs": 19}[group]
    first_max, second_min = distances[count - 1:count + 1]
    if second_min <= 1 or second_min - first_max <= DISTANCE_TOL:
        return None
    lower = -morse_value(second_min, rho)
    upper_long = -morse_value(first_max, rho) if first_max > 1 else EXTENDED(1)
    short_limit = -morse_value(distances[0], rho) if distances[0] < 1 else EXTENDED(1)
    upper_total = min(upper_long, short_limit)
    feasible = bool(lower < upper_total)
    slack = 28 + minimum["energy"]
    minimum_bound = int(np.floor(slack / (1 - lower)))
    next_bound_threshold = 1 - slack / (minimum_bound + 1)
    sample = (lower + min(upper_total, next_bound_threshold)) / 2 if feasible else None
    return {
        "first_shell_pairs": count,
        "first_shell_max": float(first_max),
        "second_shell_min": float(second_min),
        "tau_lower_inclusive": float(lower),
        "tau_upper_exclusive_long_root": float(upper_long),
        "tau_upper_exclusive_including_short_root": float(upper_total),
        "all_first_shell_edges_strong_feasible": feasible,
        "minimum_m_max_long_root": minimum_bound,
        "minimum_m_max_including_short_root": minimum_bound if feasible else None,
        "tau_example": float(sample) if feasible else None,
        "distance_roots_at_example": morse_distance_roots(sample, rho) if feasible else None,
        "actual_weak_edges_at_example": int(np.count_nonzero(minimum["pair_values"] >= -sample)) if feasible else None,
    }


def describe(potential, minimum, taus):
    position = minimum["position"]
    group = symmetry(position)
    distances = minimum["distances"]
    pair_distances = np.sqrt(np.sum((position[potential.i] - position[potential.j])**2, axis=1))
    contacts = pair_distances < 1.25
    degrees = tuple(sorted(np.bincount(np.r_[potential.i[contacts], potential.j[contacts]], minlength=potential.n)))
    return {
        "energy": float(minimum["energy"]),
        "energy_extended_precision": exact_string(minimum["energy"]),
        "point_group": group,
        "geometry": geometry(potential.n, potential.dimension, group, int(np.count_nonzero(contacts)), degrees),
        "gradient_norm": minimum["residual"],
        "hessian_lambda_min": float(minimum["eigenvalues"][0]),
        "hessian_nonrigid_spectrum": minimum["eigenvalues"].tolist(),
        "r_min": float(distances[0]),
        "r_max": float(distances[-1]),
        "pair_distance_shells": distance_shells(distances),
        "weak_edges_actual": {tau: int(np.count_nonzero(minimum["pair_values"] >= -EXTENDED(tau))) for tau in taus},
        "coordinates": np.asarray(position, dtype=float).tolist(),
        "coordinates_extended_precision": [[exact_string(coord) for coord in row] for row in position],
        "converged_starts": minimum["hits"],
    }


def make_row(potential, minima, stats, previous_energy=None, saddles=None):
    n, rho = potential.n, potential.rho
    stats["total_starts"] = sum(stats["starts_by_source"].values())
    taus = LJ_TAU if rho is None else MORSE_TAU
    if not minima:
        raise RuntimeError(f"No strict minimum found for n={n}, rho={rho}")
    energy = minima[0]["energy"]
    slack = math.comb(n, 2) + energy
    descriptions = [describe(potential, minimum, taus) for minimum in minima]
    row = {
        "n": n,
        "minimum": descriptions[0],
        "runner_up": descriptions[1] if len(minima) > 1 else None,
        "gap": float(minima[1]["energy"] - energy) if len(minima) > 1 else None,
        "distinct_local_minima": len(minima),
        "all_local_minima": descriptions,
        "weak_edges_m_max": weak_edge_bounds(slack, taus),
        "energy_only_pair_potential_upper_bound": float(slack - 1),
        "energy_only_r_min_lower_bound": float(energy_bound_radius(slack, rho)),
        "search": stats,
    }
    if saddles is not None:
        row["saddles_found"] = [describe(potential, saddle, taus) for saddle in saddles]
    if previous_energy is not None:
        difference = energy - previous_energy
        removal_slack = difference + n - 1
        row["one_particle_removal"] = {
            "previous_best_energy": float(previous_energy),
            "difference": float(difference),
            "conditional_pair_potential_upper_bound": float(removal_slack - 1),
            "conditional_r_min_lower_bound": float(energy_bound_radius(removal_slack, rho)),
        }
    if rho is not None:
        row["rho"] = float(rho)
        row["weak_edge_distance_roots"] = {key: morse_distance_roots(EXTENDED(key), rho) for key in taus}
        if n == 8:
            row["shell_separation"] = {}
            for label, minimum, description in zip(("minimum", "runner_up"), minima, descriptions):
                group = description["point_group"]
                if description["geometry"].endswith(("(CCD 8A)", "(CCD 8B)")):
                    row["shell_separation"][label] = shell_separation(minimum, rho, group)
                else:
                    row["shell_separation"][label] = None
    return row


def planar_survey():
    rows = []
    previous_energy = EXTENDED(-1)
    previous_minima = []
    for n in range(3, 10):
        rng = np.random.default_rng(73100 + n)
        potential = Potential(n, 2)
        minima, saddles, stats = [], [], new_stats()
        known = planar_seeds(n)
        starts = [("known_geometry", seed) for seed in known]
        starts.extend(("random", random_start(rng, n, 2, i % 2)) for i in range(192))
        starts.extend(planar_growth(previous_minima))
        for seed in known:
            starts.extend(("perturbed_geometry", seed + rng.normal(0, .12, seed.shape)) for _ in range(4))
        survey_starts(potential, starts, minima, stats, saddles)
        rows.append(make_row(potential, minima, stats, previous_energy, saddles))
        previous_energy = minima[0]["energy"]
        previous_minima = minima
    return rows


def morse_survey():
    rows = []
    for n in range(5, 9):
        minima_by_range = {rho: [] for rho in RANGES}
        stats_by_range = {rho: new_stats() for rho in RANGES}
        known = morse_seeds(n)
        previous = []
        for index, rho in enumerate(reversed(RANGES)):
            rng = np.random.default_rng(83000 + 100 * n + index)
            potential = Potential(n, 3, EXTENDED(str(rho)))
            starts = [(f"seed: {name}", seed) for name, seed in known.items()]
            starts.extend(("perturbed_geometry", seed + rng.normal(0, .075, seed.shape)) for seed in known.values())
            starts.extend(("descending_continuation", item["position"]) for item in previous)
            starts.extend(("random", random_start(rng, n, 3, i % 2)) for i in range(96 if rho in RANDOM_RANGES else 20))
            minima = minima_by_range[rho]
            survey_starts(potential, starts, minima, stats_by_range[rho])
            previous = minima
        previous = []
        for rho in RANGES:
            potential = Potential(n, 3, EXTENDED(str(rho)))
            minima = minima_by_range[rho]
            starts = (("ascending_continuation", item["position"]) for item in previous)
            survey_starts(potential, starts, minima, stats_by_range[rho])
            rows.append(make_row(potential, minima, stats_by_range[rho]))
            previous = minima
    return rows


def morse_crossover(morse_rows):
    def branches(rho):
        potential = Potential(8, 3, EXTENDED(rho))
        results = []
        for group, seed in (("D2d", MORSE_8A), ("Cs", MORSE_8B)):
            status, result = optimize(potential, seed)
            if status != "minimum" or symmetry(result["position"]) != group:
                raise RuntimeError(f"{group} branch at rho={rho}: {status} or changed symmetry")
            results.append(result)
        return results

    def difference(rho):
        dodecahedron, capped = branches(rho)
        return float(dodecahedron["energy"] - capped["energy"])

    endpoints = (5.0, 6.0)
    root, details = brentq(difference, *endpoints, xtol=2e-14, full_output=True)
    potential = Potential(8, 3, EXTENDED(root))
    dodecahedron, capped = branches(root)
    known = morse_seeds(8)
    starts = [(f"seed: {name}", seed) for name, seed in known.items()]
    for row in morse_rows:
        if row["n"] == 8 and row["rho"] in endpoints:
            starts.extend((f'continuation from {row["rho"]}', item["coordinates"]) for item in row["all_local_minima"])
    rng = np.random.default_rng(95391)
    starts.extend(("random", random_start(rng, 8, 3, i % 2)) for i in range(64))
    minima, stats = [], new_stats()
    survey_starts(potential, starts, minima, stats)
    crossing_energy = min(dodecahedron["energy"], capped["energy"])
    if len(minima) < 2 or any(abs(item["energy"] - crossing_energy) > ENERGY_TOL for item in minima[:2]):
        raise RuntimeError("The local minima survey did not reproduce the two lowest crossing branches")
    third = minima[2] if len(minima) > 2 else None
    return {
        "rho": root,
        "rho_to_10_decimal_places": f"{root:.10f}",
        "D2d_minus_Cs": float(dodecahedron["energy"] - capped["energy"]),
        "root_solver_converged": details.converged,
        "bracket_rho": endpoints,
        "bracket_energy_differences": [difference(point) for point in endpoints],
        "multistart_at_root": {
            "starts": sum(stats["starts_by_source"].values()),
            "outcomes": stats["outcomes"],
            "distinct_local_minima": len(minima),
            "gap_to_third": float(third["energy"] - crossing_energy) if third else None,
        },
        "D2d": describe(potential, dodecahedron | {"hits": 1}, MORSE_TAU),
        "Cs": describe(potential, capped | {"hits": 1}, MORSE_TAU),
        "shell_separation": {
            "D2d": shell_separation(dodecahedron, potential.rho, "D2d"),
            "Cs": shell_separation(capped, potential.rho, "Cs"),
        },
    }


def summary_table(report):
    def number(value, digits=9):
        return "—" if value is None else f"{value:.{digits}f}"

    def counts(values):
        return "/".join(str(value) for value in values.values())

    print("2D LJ | weak-edge tau = 0.1/0.2/0.3/0.4/0.5")
    print(" N  group              E_best              E_next          gap n_min      r_min      r_max    lambda_min    weak/m_max")
    for row in report["lj_2d"]:
        best, runner = row["minimum"], row["runner_up"]
        print(f'{row["n"]:2}  {best["point_group"]:5} {number(best["energy"], 15):>20} '
              f'{number(runner["energy"] if runner else None):>16} {number(row["gap"]):>12} '
              f'{row["distinct_local_minima"]:5} {best["r_min"]:10.7f} {best["r_max"]:10.7f} '
              f'{best["hessian_lambda_min"]:12.6g}    {counts(best["weak_edges_actual"])} | {counts(row["weak_edges_m_max"])}')

    print("\n3D Morse | weak-edge tau = 0.1/0.2/0.3/0.4/0.5/0.6")
    print(" N   rho  groups           E_best              E_next          gap n_min      r_min      r_max   lambda_min    weak_best | weak_next | m_max")
    for row in report["morse_3d"]:
        best, runner = row["minimum"], row["runner_up"]
        next_group = runner["point_group"] if runner else "—"
        print(f'{row["n"]:2} {row["rho"]:5.1f}  {best["point_group"]:4}/{next_group:4} '
              f'{number(best["energy"], 12):>18} {number(runner["energy"] if runner else None, 12):>18} '
              f'{number(row["gap"]):>12} {row["distinct_local_minima"]:5} '
              f'{best["r_min"]:10.7f} {best["r_max"]:10.7f} {best["hessian_lambda_min"]:11.6g}    '
              f'{counts(best["weak_edges_actual"])} | {counts(runner["weak_edges_actual"]) if runner else "—"} | '
              f'{counts(row["weak_edges_m_max"])}')

    print("\nM8 lowest minimum | shell interval includes left endpoint; excludes right endpoint")
    print("  rho  group  first_max second_min    tau_low   tau_high   min_m_max  actual    r_short(0.1 … 0.6)                                        r_min_bound")
    for row in report["morse_3d"]:
        if row["n"] != 8:
            continue
        shell = row["shell_separation"]["minimum"]
        roots = " ".join(f'{item["r_short"]:.6f}' for item in row["weak_edge_distance_roots"].values())
        prefix = f'{row["rho"]:5.1f}  {row["minimum"]["point_group"]:5}'
        if shell:
            prefix += (f' {shell["first_shell_max"]:10.6f} {shell["second_shell_min"]:10.6f}'
                       f' {shell["tau_lower_inclusive"]:10.6f} {shell["tau_upper_exclusive_including_short_root"]:10.6f}'
                       f' {str(shell["minimum_m_max_including_short_root"]):>11}'
                       f' {str(shell["actual_weak_edges_at_example"]):>7}')
        print(f'{prefix:69}    {roots}    {row["energy_only_r_min_lower_bound"]:.6f}')
    crossover = report["morse_8_crossover"]
    print(f'\nM8 D2d/Cs crossover rho = {crossover["rho_to_10_decimal_places"]}, '
          f'energy difference = {crossover["D2d_minus_Cs"]:.3g}, E = {crossover["D2d"]["energy"]:.15f}')
    print(f'Elapsed: {report["elapsed_seconds"]:.2f} s')


def main():
    start_time = time.monotonic()
    report = {
        "methods": {
            "status": "Numerical minima from finite multistart search; no global optimality or completeness certificate.",
            "optimizer": "L-BFGS-B, exact projected Newton with extended-precision residuals, trust-ncg rescue",
            "energy_deduplication_tolerance": ENERGY_TOL,
            "distance_spectrum_deduplication_tolerance": DISTANCE_TOL,
            "gradient_norm_tolerance": GRADIENT_TOL,
            "minimum_nonrigid_eigenvalue_tolerance": HESSIAN_TOL,
            "distance_shell_multiplicity_tolerance": DISTANCE_TOL,
            "coordinate_precision_significand_bits": int(np.finfo(EXTENDED).nmant + 1),
            "pair_potential_bound": "V(r_ij) <= E + binom(n,2) - 1 using V >= -1 for all other pairs.",
            "removal_bound": "Sum of incident pair energies <= E_n - E_(n-1), conditional on E_(n-1) being the true global minimum.",
            "weak_edge_bound": "m <= floor((binom(n,2) + E) / (1 - tau)). For runner-up counts its energy differs from E in the displayed global bound.",
            "morse_8_shell_convention": "CCD contact counts (18 for 8A, 19 for 8B); compare the maximum distance of that many shortest pairs with the minimum remaining distance. The shell calculation uses the energy of its own geometry, including for the runner-up.",
            "morse_8_seed_sources": [CCD + "points/8A", CCD + "points/8B", CCD + "tables.html"],
            "workers": 1,
        },
        "lj_2d": planar_survey(),
        "morse_3d": morse_survey(),
    }
    report["morse_8_crossover"] = morse_crossover(report["morse_3d"])
    report["elapsed_seconds"] = time.monotonic() - start_time
    target = Path(__file__).with_name("landscape_survey.json")
    temporary = target.with_suffix(".tmp")
    temporary.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
    temporary.replace(target)
    summary_table(report)


if __name__ == "__main__":
    main()
