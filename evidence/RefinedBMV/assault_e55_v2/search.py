import argparse
from collections import defaultdict
from fractions import Fraction
import json
from math import lcm, sqrt
import os
from pathlib import Path
from time import monotonic

import clarabel
from flint import ctx, fmpq, fmpq_mat
import numpy as np
from scipy import linalg, sparse

from gram_faces import compress, exact_ldl, pack_indices, rational, reduce_affine
from gram_model import HERE, add, build, equations, evaluate_coordinate, permute
from polynomial_gram import exact_blocks


SQRT2 = sqrt(2)
ctx.threads = 1


def pack_cone(sizes):
    order, diagonal = [], []
    for size, positions in zip(sizes, pack_indices(sizes)):
        for j in range(size):
            for i in range(j + 1):
                order.append(positions[i, j])
                diagonal.append(i == j)
    return np.array(order), np.array(diagonal)


def settings(iterations):
    options = clarabel.DefaultSettings()
    options.verbose = False
    options.max_threads = 1
    options.max_iter = iterations
    options.chordal_decomposition_enable = False
    options.tol_feas = 1e-11
    options.tol_gap_abs = 1e-10
    options.tol_gap_rel = 1e-10
    options.direct_solve_method = os.environ.get("REFINED_BMV_CLARABEL_METHOD", "auto")
    return options


def normalized_system(rows, sizes, scaling):
    array = np.array(rows, dtype=float)
    base, rhs = array[:, :-1], array[:, -1]
    norms = np.maximum(1, np.max(abs(base), axis=0))
    if scaling == "block":
        entry_scale = np.ones_like(norms)
    elif scaling == "legacy":
        entry_scale = norms ** -0.5
    else:
        entry_scale = np.empty_like(norms)
        for index in pack_indices(sizes):
            for (i, j), p in index.items():
                entry_scale[p] = (norms[index[i, i]] * norms[index[j, j]]) ** -0.25
    normalized = base * entry_scale
    normalizer = np.maximum(np.max(abs(normalized), axis=1), abs(rhs))
    normalizer[normalizer == 0] = 1
    normalized /= normalizer[:, None]
    target = rhs / normalizer
    u, sigma, vt = linalg.svd(normalized, full_matrices=False, check_finite=False)
    keep = sigma > 5e-13 * sigma[0]
    left = u[:, keep]
    coords = left.T @ target
    error = np.max(abs(left @ coords - target))
    if error > 1e-9:
        return None, float(error)
    return (base, rhs, entry_scale, left / (normalizer[:, None] * sigma[keep]), vt[keep],
            coords / sigma[keep]), float(error)


def conjugate_coefficients(rows, sizes):
    array = np.asarray(rows, dtype=float)
    scales = np.maximum(1, np.max(abs(array), axis=1))
    start = 0
    maps = []
    for size in sizes:
        i, j = np.triu_indices(size)
        end = start + len(i)
        if size == 0:
            maps.append(np.empty((0, 0)))
            continue
        metric = np.where(i == j, 1, 2)
        elements = array[:, start:end] / metric
        matrices = np.zeros((len(array), size, size))
        matrices[:, i, j] = matrices[:, j, i] = elements
        scaled = matrices / scales[:, None, None]
        covariance = np.einsum("rij,rik->jk", scaled, scaled, optimize=True)
        eig, vec = np.linalg.eigh(covariance)
        transform = (vec * np.maximum(eig, eig[-1] * 1e-15) ** -0.25) @ vec.T
        transformed = transform @ matrices @ transform
        array[:, start:end] = transformed[:, i, j] * metric
        maps.append(transform)
        start = end
    return array, maps


def restore_packed(point, maps, sizes):
    result = []
    for matrix, transform, size in zip(exact_blocks(point, sizes), maps, sizes):
        if size:
            original = transform @ np.array(matrix) @ transform.T
            result.extend(original[np.triu_indices(size)])
    return np.array(result)


def primal(system, sizes, iterations, scaling):
    base, rhs, entry_scale, modes, linear, target = system
    width = base.shape[1]
    order, diagonal = pack_cone(sizes)
    metric = np.where(diagonal, 1, SQRT2)
    cone_scale = entry_scale[order] if scaling == "legacy" else 1
    cone_rows = np.arange(width)
    cone = sparse.csc_matrix((np.r_[-metric * cone_scale, np.ones(sum(diagonal))],
                              (np.r_[cone_rows, cone_rows[diagonal]],
                               np.r_[order, np.full(sum(diagonal), width)])),
                             shape=(width, width + 1))
    affine = sparse.csc_matrix(np.c_[linear, np.zeros(len(target))])
    solver = clarabel.DefaultSolver(
        sparse.csc_matrix((width + 1, width + 1)), np.r_[np.zeros(width), -1],
        sparse.vstack((affine, cone), format="csc"), np.r_[target, np.zeros(width)],
        [clarabel.ZeroConeT(len(target)), *[clarabel.PSDTriangleConeT(s) for s in sizes if s]],
        settings(iterations),
    )
    result = solver.solve()
    info = solver.get_info().linsolver
    point = np.array(result.x[:-1])
    point += linear.T @ (target - linear @ point)
    raw = entry_scale * point
    residual = base @ raw - rhs
    row_normalizer = np.maximum(np.max(abs(base * entry_scale), axis=1), abs(rhs))
    row_normalizer[row_normalizer == 0] = 1
    evidence = {"status": str(result.status), "iterations": result.iterations,
                "linear_solver": info.name, "solver_threads": info.threads,
                "affine_rank": len(target), "margin": result.x[-1],
                "coefficient_residual": float(np.max(abs(residual))),
                "scaled_residual": float(np.max(abs(residual / row_normalizer))),
                "orthonormal_affine_residual": float(np.max(abs(linear @ point - target))),
                "minimum_eigenvalue": minimum(raw, sizes),
                "scaled_minimum_eigenvalue": minimum(point, sizes)}
    return raw, modes @ np.array(result.z[:len(target)]), evidence


def minimum(vector, sizes):
    return min(float(np.linalg.eigvalsh(g)[0]) for g in exact_blocks(vector, sizes) if g)


def dual(system, sizes, iterations, *, interior=False, pairing=None):
    _, _, _, modes, linear, target = system
    order, diagonal = pack_cone(sizes)
    metric = np.where(diagonal, 1, SQRT2)
    cone = (linear.T[order] / metric[:, None])
    trace = cone[diagonal].sum(axis=0)
    dim = len(target)
    if interior or pairing is not None:
        objective = np.r_[np.zeros(dim), -1]
        equalities = [np.r_[trace, 0]]
        rhs = [1.0]
        if pairing is not None:
            equalities.append(np.r_[target, 0])
            rhs.append(pairing)
        constraints = np.vstack((*equalities, np.c_[-cone, diagonal]))
    else:
        objective = target
        constraints = np.vstack((trace, -cone))
        rhs = [1.0]
    options = settings(iterations)
    options.static_regularization_constant = 1e-10
    regularization = np.full(len(objective), 1e-12)
    solver = clarabel.DefaultSolver(
        sparse.diags(regularization, format="csc"), objective,
        sparse.csc_matrix(constraints), np.r_[rhs, np.zeros(len(order))],
        [clarabel.ZeroConeT(len(rhs)), *[clarabel.PSDTriangleConeT(s) for s in sizes if s]],
        options,
    )
    result = solver.solve()
    vector = np.array(result.x[:dim])
    return modes @ vector, {"status": str(result.status), "iterations": result.iterations,
                             "scaled_minimum_eigenvalue": minimum(linear.T @ vector / np.where(
                                 np.isin(np.arange(len(order)), order[diagonal]), 1, 2), sizes),
                             "target_pairing": float(target @ vector),
                             "margin": result.x[-1] if len(objective) > dim else None}


def polish_dual(weights, system, sizes, iterations, *, pairing_fraction=1):
    base, rhs, entry_scale, modes, linear, _ = system
    order, diagonal = pack_cone(sizes)
    metric = np.where(diagonal, 1, SQRT2)
    scaled = entry_scale * (base.T @ weights)
    packed_diagonal = np.zeros(len(order), dtype=bool)
    packed_diagonal[order[diagonal]] = True
    pairing = float(rhs @ weights)
    if pairing >= 0 or not np.isfinite(pairing):
        return weights, {"status": "nonnegative_starting_pairing", "target_pairing": pairing}

    # Recenter in the eigenbasis of the proposed separator. An eigenvalue
    # near zero is amplified without amplifying well-conditioned directions.
    trace = linear[:, packed_diagonal].sum(axis=1)
    target = rhs @ modes
    side_conditions = [trace / np.linalg.norm(trace)]
    if pairing_fraction == 1:
        side_conditions.append(target / np.linalg.norm(target))
    null = linalg.null_space(side_conditions)
    adjoint = (linear.T @ null) / np.where(packed_diagonal[:, None], 1, 2)
    spectrum = list(exact_blocks(scaled / np.where(packed_diagonal, 1, 2), sizes))
    cones, offsets = [], []
    position = 0
    for matrix, size in zip(spectrum, sizes):
        if not size:
            continue
        i, j = np.triu_indices(size)
        width = len(i)
        values, vectors = np.linalg.eigh(matrix)
        tolerance = max(1e-11, np.linalg.norm(values) * 1e-8, max(0, -values[0]) * 0.5)
        magnification = np.maximum(abs(values), tolerance) ** -0.5
        transform = vectors * magnification
        directions = np.zeros((size, size, len(null.T)))
        directions[i, j] = directions[j, i] = adjoint[position:position + width]
        rotated = np.einsum("av,abu,bw->vwu", transform, directions, transform, optimize=True)
        k, h = np.tril_indices(size)
        block_metric = metric[position:position + width]
        cones.append(rotated[k, h] * block_metric[:, None])
        offsets.append(np.where(k == h, values[k] * magnification[k] ** 2, 0))
        position += width
    operator = np.concatenate(cones)
    # Whiten the sensitivity of the recentered cone constraints.
    _, singular, vt = linalg.svd(operator, full_matrices=False, check_finite=False)
    active = singular > singular[0] * 1e-13
    directions = vt[active].T / singular[active]
    linear_map = operator @ directions
    objective = np.r_[np.zeros(len(directions.T)), -1]
    options = settings(iterations)
    options.min_terminate_step_length = 1e-8
    options.static_regularization_constant = 1e-10
    constraints = np.c_[-linear_map, diagonal]
    right_hand_side = np.concatenate(offsets)
    cones = [clarabel.PSDTriangleConeT(s) for s in sizes if s]
    if pairing_fraction < 1:
        # Permit a smaller negative pairing while leaving a strict gap for
        # exact rounding. This avoids fixing an inaccurate dual objective.
        change = (target @ null) @ directions
        cap = (pairing_fraction - 1) * pairing
        scale = max(np.max(abs(change)), cap)
        constraints = np.vstack((np.r_[change / scale, 0], constraints))
        right_hand_side = np.r_[cap / scale, right_hand_side]
        cones.insert(0, clarabel.NonnegativeConeT(1))
    result = clarabel.DefaultSolver(
        sparse.diags(np.repeat(1e-8, len(objective)), format="csc"), objective,
        sparse.csc_matrix(constraints), right_hand_side, cones, options,
    ).solve()
    delta = modes @ (null @ (directions @ np.array(result.x[:-1])))
    polished = weights + delta
    return polished, {"status": str(result.status), "iterations": result.iterations,
                      "margin": result.x[-1], "target_pairing": float(rhs @ polished)}


def polish_separation(weights, check, system, sizes, iterations):
    history = []
    for fraction in (1, 0.01, 0.0001, 0.000001):
        polished, result = polish_dual(weights, system, sizes, iterations, pairing_fraction=fraction)
        history.append({"minimum_pairing_fraction": fraction, **result})
        exact, verdict = recover_dual(polished, check)
        if exact is not None:
            return exact, verdict, history
        if result["target_pairing"] < 0 and result["margin"] is not None and result["margin"] > -0.01:
            weights = polished
    return None, None, history


def dual_checker(rows, sizes):
    height, width = len(rows), len(rows[0]) - 1
    transposed = fmpq_mat(width + 1, height, [rational(x) for col in zip(*rows) for x in col])
    order, diag = pack_cone(sizes)
    diagonal = set(order[diag])

    def check(weights):
        result = (transposed * fmpq_mat(height, 1, weights)).entries()
        pairing = result.pop()
        if pairing >= 0:
            return None
        blocks = exact_blocks([v if i in diagonal else v / 2 for i, v in enumerate(result)], sizes)
        pivots = [exact_ldl(g) for g in blocks]
        if any(f is None for f in pivots):
            return None
        return {"status": "exact_infeasible", "negative_pairing": str(pairing),
                "dual_psd_ranks": [sum(x > 0 for x in d) for _, d in pivots]}

    return check


def recover_dual(weights, check, interior=None):
    if not np.all(np.isfinite(weights)) or not np.any(weights):
        return None, None
    weights = weights / np.max(abs(weights))
    if interior is not None:
        interior = interior / np.max(abs(interior))
    corrections = (0,) if interior is None else (0, *[10.0 ** p for p in range(-14, 0)])
    for mix in corrections:
        candidate = weights + mix * interior if mix else weights
        for digits in (14, 18, 22):
            denominator = 10 ** digits
            exact = [fmpq(round(float(w) * denominator), denominator) for w in candidate]
            result = check(exact)
            if result is not None:
                return list(map(str, exact)), result
    return None, None


def recover_primal(rows, sizes, candidate, system):
    # Well-conditioned pivot columns keep the exact affine correction small.
    _, _, _, _, linear, _ = system
    _, _, order = linalg.qr(linear, pivoting=True, mode="economic", check_finite=False)
    affine = reduce_affine(rows, list(map(int, order)))
    base_scale = max(1, np.max(abs(candidate)))
    for digits in (8, 12, 16, 20):
        denominator = 10 ** digits
        vector = [fmpq(round(float(x) * denominator / base_scale), denominator)
                  * rational(Fraction(float(base_scale))) for x in candidate]
        for pivot, (rhs, terms) in affine.items():
            vector[pivot] = rhs - sum(x * vector[j] for j, x in terms.items())
        factors = [exact_ldl(g) for g in exact_blocks(vector, sizes)]
        if all(f is not None for f in factors):
            return factors
    return None


def json_factors(factors):
    return [{"L": [list(map(str, row)) for row in lower], "D": list(map(str, diagonal))}
            for lower, diagonal in factors]


def lift_entries(lifts, factors):
    for u, block in zip(lifts, factors, strict=True):
        lower = [list(map(Fraction, row)) for row in block["L"]]
        diagonal = list(map(Fraction, block["D"]))
        size = len(diagonal)
        assert len(lower) == size and all(d >= 0 for d in diagonal)
        assert all(len(row) == i + 1 and row[i] == 1 for i, row in enumerate(lower))
        assert all(0 <= i < size for row in u for i in row)
        ul = [[sum(Fraction(str(c)) * lower[i][k] for i, c in row.items() if i >= k)
               for k in range(size)] for row in u]
        for i in range(len(u)):
            for j in range(i, len(u)):
                yield sum(ul[i][k] * diagonal[k] * ul[j][k] for k in range(size))


def verify_primal(raw, numerator, lifts, factors):
    local = defaultdict(Fraction)
    for col, value in zip(raw, lift_entries(lifts, factors), strict=True):
        if value:
            for power, coefficient in col.items():
                local[power] += coefficient * value
    cyclic = add(*(permute(local, tuple((i + j) % 5 for i in range(5))) for j in range(5)))
    expected = {p: 5 * c for p, c in numerator.items() if c}
    coefficients = set(cyclic) | set(expected)
    assert all(cyclic.get(p, 0) == expected.get(p, 0) for p in coefficients)
    degree = max(map(sum, expected))
    denominator = lcm(*(c.denominator for c in cyclic.values()))
    lhs = {p: int(v * denominator) for p, v in cyclic.items() if v}
    rhs = {p: v * denominator for p, v in expected.items()}
    grid = [tuple(x**p for p in range(degree + 1)) for x in range(degree + 1)]

    def evaluate_tensor(left, right, dimensions):
        if dimensions == 0:
            assert left.get((), 0) == right.get((), 0)
            return 1
        return sum(evaluate_tensor(evaluate_coordinate(left, powers),
                                   evaluate_coordinate(right, powers), dimensions - 1) for powers in grid)

    count = evaluate_tensor(lhs, rhs, 5)
    return {"status": "exact_feasible", "coefficient_residual": "0",
            "coefficient_equalities": len(coefficients), "tensor_grid_equalities": count,
            "tensor_grid_points_per_coordinate": degree + 1,
            "gram_ranks": [sum(Fraction(d) > 0 for d in block["D"]) for block in factors]}


def emit(data):
    print(json.dumps(data), flush=True)


def save(name, data):
    (HERE / f"{name}.json").write_text(json.dumps(data, indent=2) + "\n")


def search(name, config, iterations, scaling, skip_primal, skip_dual, faces_only=False):
    start = monotonic()
    sizes, columns, rhs, raw, numerator, labels = build(config)
    original = equations(columns, rhs)
    report = {"config": config, "block_sizes": sizes, "block_labels": labels,
              "equations": len(original), "cleared_total_degree": max(map(sum, numerator)),
              "scaling": scaling}
    if config.get("diagonal"):
        report["crossed_cauchy_determinant_identity_residual"] = "0"
    emit({"case": name, **report})
    rows, reduced_sizes, lifts, rounds, failure = compress(original, sizes)
    report.update({"compressed_block_sizes": reduced_sizes, "compression_rounds": rounds})
    emit({"case": name, "compression_rounds": len(rounds), "compressed_block_sizes": reduced_sizes})
    if failure:
        report["status"] = failure
    elif faces_only:
        report["status"] = "exact_face_reduction_checked"
    else:
        if scaling == "block":
            transformed, maps = conjugate_coefficients(rows, reduced_sizes)
        else:
            transformed, maps = rows, None
        system, error = normalized_system(transformed, reduced_sizes, scaling)
        report["numerical_affine_consistency_error"] = error
        if system is None:
            report["status"] = "numerical_affine_inconsistent"
        else:
            report["status"] = "unresolved"
            if not skip_primal:
                point, weights, evidence = primal(system, reduced_sizes, iterations, scaling)
                if maps is not None:
                    point = restore_packed(point, maps, reduced_sizes)
                    evidence["minimum_eigenvalue"] = minimum(point, reduced_sizes)
                    original_float = np.array(rows, dtype=float)
                    evidence["coefficient_residual"] = float(np.max(abs(original_float[:, :-1] @ point - original_float[:, -1])))
                report["primal"] = evidence
                emit({"case": name, "primal": evidence})
                if evidence["scaled_minimum_eigenvalue"] > 0:
                    original_system, _ = normalized_system(rows, reduced_sizes, "congruence") if maps else (system, 0)
                    factors = recover_primal(rows, reduced_sizes, point, original_system)
                    if factors is not None:
                        exact = json_factors(factors)
                        report.update(verify_primal(raw, numerator, lifts, exact))
                        save(name + "_certificate", {"config": config, "LDL": exact})
            if not skip_dual and report["status"] == "unresolved":
                check = dual_checker(rows, reduced_sizes)
                exact, verdict = recover_dual(weights, check) if not skip_primal else (None, None)
                if exact is None and not skip_primal and system[1] @ weights < 0:
                    exact, verdict, history = polish_separation(weights, check, system, reduced_sizes, iterations)
                    report["primal_dual_polishing"] = history
                if exact is None:
                    weights, evidence = dual(system, reduced_sizes, iterations)
                    report["dual"] = evidence
                    emit({"case": name, "dual": evidence})
                    if evidence["target_pairing"] < 0:
                        exact, verdict = recover_dual(weights, check)
                        if exact is None:
                            exact, verdict, history = polish_separation(weights, check, system, reduced_sizes, iterations)
                            report["dual_polishing"] = history
                        if exact is None and evidence["target_pairing"] < -1e-10:
                            strict, strict_evidence = dual(system, reduced_sizes, iterations,
                                                           pairing=evidence["target_pairing"] / 2)
                            report["strict_dual"] = strict_evidence
                            exact, verdict = recover_dual(strict, check)
                        if exact is None:
                            direction, evidence = dual(system, reduced_sizes, iterations, interior=True)
                            report["interior_dual"] = evidence
                            exact, verdict = recover_dual(weights, check, direction)
                if exact is not None:
                    report.update(verdict)
                    save(name + "_certificate", {"config": config, "dual": exact})
    report["elapsed_seconds"] = round(monotonic() - start, 3)
    save(name + "_verification", report)
    emit({"case": name, **report})
    return report


def verify(path):
    record = json.loads(path.read_text())
    sizes, columns, target, raw, numerator, _ = build(record["config"])
    rows, sizes, lifts, _, failure = compress(equations(columns, target), sizes)
    assert failure is None
    if "dual" in record:
        result = dual_checker(rows, sizes)([fmpq(w) for w in record["dual"]])
        assert result is not None
        return result
    return verify_primal(raw, numerator, lifts, record["LDL"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--model", choices=("separable", "laplace", "edge"), default="edge")
    parser.add_argument("--orders", nargs="+", type=int, default=(6, 6))
    parser.add_argument("--k", nargs="+", type=int, default=(1, 2, 3))
    parser.add_argument("--edge-power", type=int, default=1)
    parser.add_argument("--weighted", type=int, default=0)
    parser.add_argument("--quadratic", action="store_true")
    parser.add_argument("--diagonal", action="store_true")
    parser.add_argument("--joint", action="store_true")
    parser.add_argument("--basis", choices=("monomial", "difference"), default="monomial")
    parser.add_argument("--scaling", choices=("legacy", "congruence", "block"), default="congruence")
    parser.add_argument("--iterations", type=int, default=100)
    parser.add_argument("--skip-primal", action="store_true")
    parser.add_argument("--skip-dual", action="store_true")
    parser.add_argument("--faces-only", action="store_true")
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        emit(verify(args.verify))
    else:
        configuration = {"model": args.model, "basis": args.basis}
        if args.model == "edge":
            for k in args.k:
                config = {**configuration, "k": k, "edge_power": args.edge_power,
                          "weighted": args.weighted, "quadratic": args.quadratic, "joint": args.joint,
                          "diagonal": args.diagonal}
                suffix = (f"_weighted{args.weighted}" if args.weighted else "")
                suffix += ("_quadratic" if args.quadratic else "") + ("_joint" if args.joint else "")
                suffix += "_diagonal" if args.diagonal else ""
                name = f"edge{args.edge_power}_s{k}{suffix}_{args.basis}_{args.scaling}"
                name += "_faces_only" if args.faces_only else ""
                search(name, config, args.iterations, args.scaling, args.skip_primal, args.skip_dual, args.faces_only)
        else:
            name = args.model
            if args.model == "laplace":
                configuration["orders"] = args.orders
                name += "_" + "_".join(map(str, args.orders))
            name = f"{name}_{args.basis}_{args.scaling}"
            name += "_faces_only" if args.faces_only else ""
            search(name, configuration, args.iterations, args.scaling, args.skip_primal, args.skip_dual, args.faces_only)
