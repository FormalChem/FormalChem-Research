import argparse
import json
from pathlib import Path

import clarabel
from flint import fmpq
import numpy as np
from scipy import linalg, sparse

from gram_faces import compress, reduce_affine
from gram_model import EDGES, aggregate, build, equations, monomial, multiply, variables
from polynomial_gram import add
from search import dual_checker, normalized_system, pack_cone, save, settings, SQRT2


def orbit_keys(columns, target):
    return sorted(set(target).union(*(column.keys() for column in columns)))


def multiplication_equations(columns, rhs, larger_columns, larger_rhs, factor, values):
    keys = orbit_keys(larger_columns, larger_rhs)
    linear = []
    for power, weight in zip(orbit_keys(columns, rhs), values, strict=True):
        image = aggregate(multiply(monomial(*power), factor))
        linear.append([image.get(p, 0) for p in keys] + [weight])
    return linear, keys


def lift(source):
    config = source["config"]
    assert config["model"] == "edge" and config.get("edge_power", 1) == 1
    assert not any(config.get(key) for key in ("weighted", "quadratic", "joint", "diagonal"))
    sizes, columns, rhs, _, _, _ = build(config)
    weights = list(map(fmpq, source["dual"]))
    assert dual_checker(equations(columns, rhs), sizes)(weights) is not None

    doubled_config = {**config, "edge_power": 2}
    enlarged_sizes, enlarged_columns, enlarged_rhs, _, _, _ = build(doubled_config)
    rows, reduced_sizes, _, rounds, failure = compress(equations(enlarged_columns, enlarged_rhs), enlarged_sizes)
    assert failure is None and reduced_sizes[:len(sizes)] == sizes and not any(reduced_sizes[len(sizes):])

    nodes = variables(5)
    extra = multiply(*(add(nodes[i], nodes[j]) for i, j in EDGES))
    linear, keys = multiplication_equations(columns, rhs, enlarged_columns, enlarged_rhs, extra, weights)
    affine = reduce_affine(linear)
    assert affine is not None
    extended = [fmpq(0) for _ in keys]
    for i, (value, _) in affine.items():
        extended[i] = value
    assert all(sum(a * y for a, y in zip(row, extended)) == row[-1] for row in linear)
    result = dual_checker(rows, reduced_sizes)(extended)
    assert result is not None
    name = f"edge2_s{config['k']}_{config['basis']}_lifted_dual"
    save(name + "_certificate", {"config": doubled_config, "dual": list(map(str, extended))})
    verification = {"config": doubled_config, "exact_face_rounds": len(rounds),
                    "compressed_sizes": reduced_sizes, **result}
    save(name + "_verification", verification)
    return verification


def extend_sum_pole(source):
    config = source["config"]
    assert config["model"] == "edge" and config.get("edge_power", 1) == 1
    assert not any(config.get(key) for key in ("weighted", "quadratic", "joint", "diagonal"))
    sizes, columns, rhs, _, _, _ = build(config)
    weights = list(map(fmpq, source["dual"]))
    assert dual_checker(equations(columns, rhs), sizes)(weights) is not None
    lifted_config = {**config, "k": config["k"] + 1}
    sizes, expanded, target, _, _, _ = build(lifted_config)
    constraints, _ = multiplication_equations(columns, rhs, expanded, target, add(*variables(5)), weights)
    array = np.array(constraints, dtype=float)
    eq, b = array[:, :-1], array[:, -1]
    offset, *_ = linalg.lstsq(eq, b)
    freedom = linalg.null_space(eq)
    rows = equations(expanded, target)
    system, _ = normalized_system(rows, sizes, "congruence")
    base, _, rescale, *_ = system
    order, diagonal = pack_cone(sizes)
    metric = np.where(diagonal, 1, SQRT2)
    operator = (base.T[order] * (rescale[order] / metric)[:, None])
    gap, change = operator @ offset, operator @ freedom
    u, sigma, vt = linalg.svd(change, full_matrices=False)
    keep = sigma > sigma[0] * 1e-12
    map_back = freedom @ (vt[keep].T / sigma[keep])
    opts = settings(100)
    opts.static_regularization_constant = 1e-10
    opt = clarabel.DefaultSolver(
        sparse.diags(np.r_[np.full(sum(keep), 1e-8), 0], format="csc"), np.r_[np.zeros(sum(keep)), -1],
        sparse.csc_matrix(np.c_[-u[:, keep], diagonal]), gap,
        [clarabel.PSDTriangleConeT(s) for s in sizes], opts,
    ).solve()
    report = {"config": lifted_config, "source_k": config["k"], "solver_status": str(opt.status),
              "iterations": opt.iterations, "margin": opt.x[-1], "eq_rank": eq.shape[1] - freedom.shape[1],
              "status": "unresolved"}
    proposed = offset + map_back @ np.array(opt.x[:-1])
    _, _, pivots = linalg.qr(eq, mode="economic", pivoting=True)
    exact_eq = reduce_affine(constraints, list(map(int, pivots)))
    verify = dual_checker(rows, sizes)
    name = f"edge1_s{lifted_config['k']}_{config['basis']}_extended_dual"
    for digits in (12, 16, 20, 24):
        q = 10 ** digits
        vector = [fmpq(round(float(v) * q), q) for v in proposed]
        for pivot, (value, terms) in exact_eq.items():
            vector[pivot] = value - sum(a * vector[i] for i, a in terms.items())
        result = verify(vector)
        if result is not None:
            report.update(result)
            save(name + "_certificate", {"config": lifted_config, "dual": list(map(str, vector))})
            break
    save(name + "_verification", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--extend-sum-pole", action="store_true")
    args = parser.parse_args()
    source = json.loads(args.certificate.read_text())
    print(json.dumps(extend_sum_pole(source) if args.extend_sum_pole else lift(source)), flush=True)
