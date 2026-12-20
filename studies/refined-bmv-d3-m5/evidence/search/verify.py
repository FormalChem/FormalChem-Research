import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal, localcontext
from fractions import Fraction
import csv
import json
import math
import os
from pathlib import Path
import resource
import time


THRESHOLD = Decimal("1e-9")


def zeros(d, zero):
    return [[(zero, zero) for _ in range(d)] for _ in range(d)]


def identity(d, zero):
    matrix = zeros(d, zero)
    for i in range(d):
        matrix[i][i] = (zero + 1, zero)
    return matrix


def multiply(a, b, zero):
    d = len(a)
    result = zeros(d, zero)
    for i, row in enumerate(a):
        for k, (ar, ai) in enumerate(row):
            if not (ar or ai):
                continue
            for j, (br, bi) in enumerate(b[k]):
                if not (br or bi):
                    continue
                rr, ri = result[i][j]
                result[i][j] = (rr + ar * br - ai * bi, ri + ar * bi + ai * br)
    return result


def add(a, b):
    return [[(ar + br, ai + bi) for (ar, ai), (br, bi) in zip(a_row, b_row)]
            for a_row, b_row in zip(a, b)]


def scale(matrix, scalar):
    return [[(re * scalar, im * scalar) for re, im in row] for row in matrix]


def left_diagonal(diagonal, matrix):
    return [[(diagonal[i] * re, diagonal[i] * im) for re, im in row]
            for i, row in enumerate(matrix)]


def trace(matrix):
    return tuple(sum(matrix[i][i][part] for i in range(len(matrix))) for part in (0, 1))


def coefficient_trace(a, b, n, m, zero):
    # Independent DP appends each letter on the right, with A diagonal.
    d = len(a)
    f = [identity(d, zero)]
    for length in range(1, n + m + 1):
        next_f = []
        for k in range(min(length, m) + 1):
            by_a = ([[(re * a[j], im * a[j]) for j, (re, im) in enumerate(row)]
                     for row in f[k]] if k < len(f) else zeros(d, zero))
            next_f.append(add(by_a, multiply(f[k - 1], b, zero)) if k else by_a)
        f = next_f
    re, im = trace(f[m])
    return re / math.comb(n + m, m), im / math.comb(n + m, m)


def power(matrix, exponent, zero):
    product = identity(len(matrix), zero)
    for _ in range(exponent):
        product = multiply(product, matrix, zero)
    return product


def gram(parameters, d, rank, complex_, zero):
    stride = 2 if complex_ else 1
    matrix = zeros(d, zero)
    for i in range(d):
        for j in range(i, d):
            re = im = zero
            for k in range(rank):
                ki, kj = (k * d + i) * stride, (k * d + j) * stride
                ar, br = parameters[ki], parameters[kj]
                ai = parameters[ki + 1] if complex_ else zero
                bi = parameters[kj + 1] if complex_ else zero
                re += ar * br + ai * bi
                im += ar * bi - ai * br
            matrix[i][j] = (re, im)
            matrix[j][i] = (re, -im)
    return matrix


def unpack_beta(parameters, d, complex_, zero):
    matrix = zeros(d, zero)
    for i in range(d):
        matrix[i][i] = (parameters[i], zero)
    k = d
    for i in range(d):
        for j in range(i + 1, d):
            re = parameters[k]
            im = parameters[k + 1] if complex_ else zero
            k += 2 if complex_ else 1
            matrix[i][j] = (re, im)
            matrix[j][i] = (re, -im)
    return matrix


def exp_matrix(matrix, precision):
    norm = max(sum(abs(re) + abs(im) for re, im in row) for row in matrix)
    factor = 1
    while norm > Decimal("0.5") * factor:
        factor *= 2
    reduced = scale(matrix, Decimal(1) / factor)
    term = total = identity(len(matrix), Decimal(0))
    threshold = Decimal(1).scaleb(-precision - 5)
    for k in range(1, 2 * precision + 1):
        term = scale(multiply(term, reduced, Decimal(0)), Decimal(1) / k)
        total = add(total, term)
        if all(abs(re) + abs(im) <= threshold for row in term for re, im in row):
            break
    else:
        raise ArithmeticError("matrix exponential series failed to converge")
    while factor > 1:
        total = multiply(total, total, Decimal(0))
        factor //= 2
    return total


def commutator_norm(a, b):
    aa = sum(x * x for x in a)
    bb = sum(re * re + im * im for row in b for re, im in row)
    cc = sum((a[i] - a[j]) ** 2 * (re * re + im * im)
             for i, row in enumerate(b) for j, (re, im) in enumerate(row))
    return (cc / (aa * bb)).sqrt()


def commute(a, b):
    return all(a[i] == a[j] or not (re or im) for i, row in enumerate(b)
               for j, (re, im) in enumerate(row))


def exact_polynomial(parameters, d, n, m, rank, complex_):
    zero = Fraction(0)
    x, v = parameters[:d], parameters[d:]
    if min(x) < 0:
        raise ArithmeticError("negative x in E candidate")
    a = [xi ** m for xi in x]
    b = gram(v, d, rank, complex_, zero)
    if commute(a, b):
        return zero
    lhs, li = coefficient_trace(a, b, n, m, zero)
    rhs, ri = trace(power(left_diagonal([xi ** n for xi in x], b), m, zero))
    if li or ri:
        raise ArithmeticError("exact Hermitian traces must be real")
    return lhs - rhs


def rationalize(parameters, d, n, m, rank, complex_):
    for denominator in (8, 16, 64, 256, 1024, 4096, 65536, 1048576):
        rounded = [Fraction(round(p * denominator), denominator) for p in parameters]
        delta = exact_polynomial(rounded, d, n, m, rank, complex_)
        if delta < 0:
            return {"denominator_grid": denominator, "parameters": list(map(str, rounded)),
                    "delta_for_unnormalized_gram": str(delta)}
    return None


def decimal_e(parameters, d, n, m, rank, complex_, precision):
    with localcontext() as ctx:
        ctx.prec = precision + 10
        x, v = parameters[:d], parameters[d:]
        if min(x) < 0:
            raise ArithmeticError("negative x in E candidate")
        a = [xi ** m for xi in x]
        b = gram(v, d, rank, complex_, Decimal(0))
        norm = trace(b)[0]
        if norm <= 0:
            raise ArithmeticError("zero Gram factor in E candidate")
        lhs, li = coefficient_trace(a, b, n, m, Decimal(0))
        rhs, ri = trace(power(left_diagonal([xi ** n for xi in x], b), m, Decimal(0)))
        factor = norm ** m
        return lhs / factor, rhs / factor, li / factor, ri / factor, commutator_norm(a, b)


def decimal_l(parameters, d, n, m, complex_, precision):
    with localcontext() as ctx:
        ctx.prec = precision + 10
        alpha = parameters[:d]
        beta = unpack_beta(parameters[d:], d, complex_, Decimal(0))
        shift = max(beta[i][i][0] for i in range(d))
        for i in range(d):
            beta[i][i] = (beta[i][i][0] - shift, Decimal(0))
        a = [entry.exp() for entry in alpha]
        b = exp_matrix(beta, precision)
        h = scale(beta, Decimal(m))
        for i in range(d):
            h[i][i] = (h[i][i][0] + n * alpha[i], Decimal(0))
        lhs, li = coefficient_trace(a, b, n, m, Decimal(0))
        rhs, ri = trace(exp_matrix(h, precision))
        return lhs, rhs, li, ri, commutator_norm(a, b)



def exponential_as_polynomial(parameters, d, m, complex_, precision):
    with localcontext() as ctx:
        ctx.prec = precision + 10
        x = [(alpha / m).exp() for alpha in parameters[:d]]
        zero = Decimal(0)
        beta = unpack_beta(parameters[d:], d, complex_, zero)
        shift = max(beta[i][i][0] for i in range(d))
        for i in range(d):
            beta[i][i] = (beta[i][i][0] - shift, zero)
        b = exp_matrix(beta, precision)
        lower = zeros(d, zero)
        for i in range(d):
            for j in range(i + 1):
                re, im = b[i][j]
                for k in range(j):
                    ar, ai = lower[i][k]
                    br, bi = lower[j][k]
                    re -= ar * br + ai * bi
                    im -= ai * br - ar * bi
                if i == j:
                    lower[i][i] = (re.sqrt(), zero)
                else:
                    pivot = lower[j][j][0]
                    lower[i][j] = (re / pivot, im / pivot)
        for i in range(d):
            for j in range(d):
                re, im = lower[j][i]
                x.append(re)
                if complex_:
                    x.append(-im)
        return [Fraction(entry) for entry in x]


def initialize_worker():
    cap = 256 * 1024 ** 2
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))


def verify(item):
    row_id, roles, target, model, field, rank, point, extended, mandatory_roles = item
    d, n, m = target
    complex_ = field == "complex"
    precision = 48
    exact = None
    rational = None
    counterexample = False
    if model == "E":
        lhs, rhs, li, ri, comm = decimal_e(point, d, n, m, rank, complex_, precision)
        psd = "A=diag(x^m), x>=0; B=V*V, exactly Hermitian PSD"
    else:
        lhs, rhs, li, ri, comm = decimal_l(point, d, n, m, complex_, precision)
        psd = "alpha and beta exactly Hermitian; their exponentials are positive definite"
    with localcontext() as ctx:
        ctx.prec = precision + 10
        delta = lhs - rhs
        decimal_delta = delta
        ext_lhs, ext_rhs = Decimal(extended["lhs"]), Decimal(extended["rhs"])
        ext_ratio = (ext_lhs - ext_rhs) / (ext_rhs if model == "L" else ext_lhs)
        tolerance = Decimal(1).scaleb(-precision + 7) * max(abs(lhs), abs(rhs))
        long_double_status = "agrees"
        decimal_repeat_error = None
        if abs(li) > tolerance or abs(ri) > tolerance or lhs <= 0 or rhs <= 0:
            raise ArithmeticError(f"invalid independent traces in row {row_id}, roles {roles}")
        if model == "E" and delta <= tolerance:
            exact = exact_polynomial([Fraction(x) for x in point], d, n, m, rank, complex_)
            if exact < 0:
                counterexample = True
                rational = rationalize([Fraction(x) for x in point], d, n, m, rank, complex_)
            sign = (exact > 0) - (exact < 0)
            exact_scale = sum(Fraction(x) ** 2 for x in point[d:]) ** m
            normalized = exact / exact_scale
            delta = Decimal(normalized.numerator) / Decimal(normalized.denominator)
        elif model == "L" and (
            delta <= tolerance or abs(ext_ratio - delta / rhs) > Decimal("1e-11") * (1 + abs(delta / rhs))
        ):
            beta = unpack_beta(point[d:], d, complex_, Decimal(0))
            if commute(point[:d], beta):
                sign = 0
            else:
                previous_ratio = delta / rhs
                for precision in (96, 144):
                    ctx.prec = precision + 10
                    lhs, rhs, li, ri, comm = decimal_l(point, d, n, m, complex_, precision)
                    delta = lhs - rhs
                    decimal_delta = delta
                    tolerance = Decimal(1).scaleb(-precision + 7) * max(abs(lhs), abs(rhs))
                    if abs(li) > tolerance or abs(ri) > tolerance or lhs <= 0 or rhs <= 0:
                        raise ArithmeticError(f"invalid repeated Decimal traces in row {row_id}")
                    decimal_repeat_error = abs(previous_ratio - delta / rhs) / (1 + abs(delta / rhs))
                    sign = 1 if delta > tolerance else (-1 if delta < -tolerance else None)
                    if decimal_repeat_error < Decimal("1e-32") and sign == 1:
                        break
                    previous_ratio = delta / rhs
                if decimal_repeat_error >= Decimal("1e-32"):
                    raise ArithmeticError(f"Decimal precision escalation failed for row {row_id}")
                if sign == -1:
                    counterexample = True
                    polynomial = exponential_as_polynomial(point, d, m, complex_, precision)
                    exact = exact_polynomial(polynomial, d, n, m, d, complex_)
                    rational = rationalize(polynomial, d, n, m, d, complex_)
                    if rational is None and exact < 0:
                        rational = {"parameters": list(map(str, polynomial)),
                                    "delta_for_unnormalized_gram": str(exact),
                                    "small_denominator_grid_succeeded": False}
        else:
            sign = 1 if delta > 0 else -1
        if sign == 0:
            delta = Decimal(0)
        ratio_lhs = delta / lhs
        ratio_rhs = delta / rhs
        ratio = ratio_rhs if model == "L" else ratio_lhs
        ext_error = abs(ext_ratio - ratio) / (1 + abs(ratio))
        if ext_error > Decimal("1e-11"):
            if model != "L" or (decimal_repeat_error is None and sign != 0):
                raise ArithmeticError(f"long double versus Decimal discrepancy {ext_error}, row {row_id}")
            long_double_status = "higher_precision_decimal_reproduced" if sign != 0 else "exact_commuting"
        exact_rank_at_least_two = None
        if "noncommuting" in roles:
            if comm <= Decimal(".05") or extended["rank"] < 2:
                raise ArithmeticError(f"noncommuting finalist missed cutoff, row {row_id}")
            exact_rank_at_least_two = True
            if model == "E":
                b = gram([Fraction(x) for x in point[d:]], d, rank, complex_, Fraction(0))
                exact_rank_at_least_two = any(
                    b[i][i][0] * b[j][j][0] > b[i][j][0] ** 2 + b[i][j][1] ** 2
                    for i in range(d) for j in range(i + 1, d))
                if not exact_rank_at_least_two:
                    raise ArithmeticError(f"noncommuting finalist has exact rank below 2, row {row_id}")
    result = {"id": row_id, "roles": roles, "target": list(target), "model": model, "field": field,
              "digits": precision, "lhs": str(lhs), "rhs": str(rhs),
              "mandatory_roles": mandatory_roles, "rounded_decimal_delta": str(decimal_delta),
              "delta": str(delta), "ratio": str(ratio), "ratio_lhs": str(ratio_lhs),
              "ratio_rhs": str(ratio_rhs), "commutator": str(comm), "verified_sign": sign,
              "exact_delta_for_unnormalized_gram": str(exact) if exact is not None else None,
              "max_trace_imaginary_abs": str(max(abs(li), abs(ri))), "psd": psd,
              "exact_rank_at_least_two": exact_rank_at_least_two,
              "long_double_scaled_ratio_difference": str(ext_error),
              "long_double_status": long_double_status,
              "decimal_repeat_scaled_ratio_difference": (str(decimal_repeat_error)
                                                          if decimal_repeat_error is not None else None),
              "counterexample": counterexample,
              "small_rational_counterexample": rational}
    if counterexample:
        result["parameters"] = list(map(str, point))
    return result


def records(directory, id_offset=0, time_offset=Decimal(0)):
    for path in sorted(directory.glob("worker-*.jsonl")):
        with path.open() as stream:
            for line in stream:
                row = json.loads(line, parse_float=Decimal)
                row["id"] += id_offset
                row["start_s"] += time_offset
                row["end_s"] += time_offset
                yield row


def candidates(row):
    for role in ("overall", "noncommuting"):
        if row[role] is not None:
            yield role, row[role]
    for index, point in enumerate(row["material_negative"]):
        yield f"material_negative[{index}]", point


def field_key(row, role):
    return tuple(row["target"]), row["model"], row["field"], role


def summarize(directory, workers, sources):
    start = time.monotonic()
    batches = []
    schedules = []
    id_offset = 0
    time_offset = Decimal(0)
    for source in sources:
        with (source / "campaign.json").open() as input_file:
            batch = json.load(input_file)
        batch["path"] = os.path.relpath(source, directory)
        batch.setdefault("jacobi_relative_tolerance", "4*epsilon")
        batch["first_global_id"] = id_offset
        batch["search_time_offset_s"] = str(time_offset)
        batch["raw_restart_files"] = sorted(path.name for path in source.glob("worker-*.jsonl"))
        schedules.append((source, id_offset, time_offset))
        batches.append(batch)
        id_offset += batch["restarts"]
        time_offset += Decimal(str(batch["wall_s"]))
    campaign = dict(batches[0]) if len(batches) == 1 else {
        "batches": batches, "restarts": id_offset, "wall_s": float(time_offset),
        "workers": max(batch["workers"] for batch in batches)}

    def all_records():
        for schedule in schedules:
            yield from records(*schedule)

    stats = defaultdict(Counter)
    configuration_counts = defaultdict(Counter)
    best_for_audit = {}
    raw_best = {}
    verified_minima = {}
    verification_counts = Counter(dict.fromkeys(
        ("positive", "zero", "negative", "unresolved", "fraction", "long_double_discrepancies"), 0))
    counterexamples = []
    mandatory_count = 0
    ids = set()
    wall_ranges = {}
    for row in all_records():
        row_id = row["id"]
        if row_id in ids:
            raise ValueError(f"duplicate restart: {row_id}")
        ids.add(row_id)
        target = tuple(row["target"])
        key = target, row["model"], row["field"]
        count = stats[key]
        count["restarts"] += 1
        count["invalid_evaluations"] += row["invalid"]
        count["objective_evaluations"] += row["evaluations"]
        count["worker_s"] += row["end_s"] - row["start_s"]
        count["restarts_with_noncommuting_finalist"] += row["noncommuting"] is not None
        configuration_counts[key][row["seed_rank"], row["regime"], row["seed"], row["constrained"]] += 1
        wall_start, wall_end = wall_ranges.get(target, (row["start_s"], row["end_s"]))
        wall_ranges[target] = min(wall_start, row["start_s"]), max(wall_end, row["end_s"])
        for role, point in candidates(row):
            if point["ratio_lhs"] < THRESHOLD:
                mandatory_count += 1
                count["mandatory_candidate_roles"] += 1
            if point["ratio"] < 0:
                count["raw_negative_candidate_roles"] += 1
            if role.startswith("material_negative"):
                count["material_negative_candidate_roles"] += 1
                continue
            key = field_key(row, role)
            rank = (point["ratio"], row_id)
            if key not in raw_best or rank < raw_best[key]:
                raw_best[key] = rank
            if point["ratio_lhs"] < THRESHOLD:
                continue
            if key not in best_for_audit or rank < best_for_audit[key]:
                best_for_audit[key] = rank

    if len(ids) != campaign["restarts"] or ids != set(range(campaign["restarts"])):
        raise ValueError("worker logs are incomplete")

    def verification_jobs():
        for row in all_records():
            unique = {}
            for role, point in candidates(row):
                key = field_key(row, role)
                if point["ratio_lhs"] >= THRESHOLD and best_for_audit.get(key) != (point["ratio"], row["id"]):
                    continue
                params = tuple(Decimal(p) for p in point["parameters"])
                if params not in unique:
                    unique[params] = ([], [], point["long_double"])
                roles, mandatory_roles, _ = unique[params]
                roles.append(role)
                if point["ratio_lhs"] < THRESHOLD:
                    mandatory_roles.append(role)
            for params, (roles, mandatory_roles, extended) in unique.items():
                yield (row["id"], roles, row["target"], row["model"], row["field"],
                       row["seed_rank"], params, extended, mandatory_roles)

    audit_path = directory / "verification.jsonl"
    partial_audit = directory / "verification.partial.jsonl"
    if audit_path.exists():
        raise FileExistsError(audit_path)
    with partial_audit.open("x") as audit:
        with ProcessPoolExecutor(max_workers=workers, initializer=initialize_worker) as pool:
            for result in pool.map(verify, verification_jobs(), chunksize=8):
                audit.write(json.dumps(result, allow_nan=False) + "\n")
                sign = result["verified_sign"]
                verification_counts["unique_points"] += 1
                verification_counts["candidate_roles"] += len(result["roles"])
                verification_counts["mandatory_roles"] += len(result["mandatory_roles"])
                verification_counts["mandatory_unique_points"] += bool(result["mandatory_roles"])
                verification_counts[result["model"]] += 1
                if result["long_double_status"] != "agrees":
                    verification_counts["long_double_discrepancies"] += 1
                verification_counts["positive" if sign == 1 else "zero" if sign == 0
                                    else "negative" if sign == -1 else "unresolved"] += 1
                if result["exact_delta_for_unnormalized_gram"] is not None:
                    verification_counts["fraction"] += 1
                if result["counterexample"]:
                    counterexamples.append(result)
                    audit.flush()
                    print(f"Negative candidate independently reproduced: {result['id']}", flush=True)
                for role in result["roles"]:
                    key = field_key(result, role)
                    if role.startswith("material_negative"):
                        role = "overall"
                        key = field_key(result, role)
                    ordered = Decimal(result["ratio"]), result["id"]
                    if key not in verified_minima or ordered < verified_minima[key][0]:
                        verified_minima[key] = (ordered, result)

    if mandatory_count != verification_counts["mandatory_roles"]:
        raise ValueError("below-threshold finalist coverage is incomplete")
    partial_audit.rename(audit_path)
    winners = {record["id"] for _, record in verified_minima.values()}
    winner_rows = {row["id"]: row for row in all_records() if row["id"] in winners}
    campaign["verification_workers"] = workers
    campaign["verification_and_summary_s"] = time.monotonic() - start
    campaign["parameter_layout"] = {
        "E": "d entries of x, then row-major V with interleaved real and imaginary parts for complex",
        "L": "d diagonal entries of alpha, d diagonal entries of beta, then row-major strict upper "
             "triangle of beta with interleaved real and imaginary parts for complex",
    }
    campaign["minimum_e_objective"] = "Delta_E / average_word_trace"
    campaign["minimum_l_objective"] = "Delta_L / trace_exp"
    campaign["e_trace_scaling"] = "B = V*V / trace(V*V)"
    campaign["l_trace_scaling"] = ("Long double shifts beta by lambda_max(beta). Decimal shifts by "
                                   "max diag(beta). Both traces use the same shift per evaluator.")
    campaign["noncommuting_threshold"] = ".05"
    campaign["numerical_rank_relative_eigenvalue_cutoff"] = "1e-10"
    campaign["mandatory_verification_threshold_delta_over_lhs"] = str(THRESHOLD)
    campaign["candidate_scope"] = (
        "The best point and the best feasible point evaluated per restart, including line-search "
        "trials; also each new within-restart record below -1e-11 in Delta / LHS."
    )
    campaign["minimum_scope"] = "Corrected Decimal values for all below-threshold finalists and the best above-threshold finalist per target, model, field and cutoff condition."

    def public_candidate(record, role):
        row = winner_rows[record["id"]]
        point = dict(candidates(row))[role]
        chosen = dict(record)
        chosen["search"] = {
            "role": role, "ratio": point["ratio"], "ratio_lhs": point["ratio_lhs"],
            "parameters": point["parameters"], "long_double": point["long_double"],
            "regime": row["regime"], "seed": row["seed"], "seed_rank": row["seed_rank"],
            "constrained": row["constrained"],
        }
        return chosen

    data = []
    for target in sorted(wall_ranges):
        d, n, m = target
        first, last = wall_ranges[target]
        fields = []
        for model in ("E", "L"):
            for field in ("real", "complex"):
                key = target, model, field
                if key not in stats:
                    continue
                public = {}
                for role in ("overall", "noncommuting"):
                    minimum = verified_minima.get((*key, role))
                    if minimum is not None:
                        _, result = minimum
                        if role in result["roles"]:
                            original_role = role
                        else:
                            original_role = next(r for r in result["roles"] if r.startswith("material_negative"))
                        public[role] = public_candidate(result, original_role)
                    else:
                        public[role] = None
                cells = configuration_counts[key]
                core_cells = {(r, regime, constrained) for r, regime, _, constrained in cells}
                coverage = [
                    {"seed_rank": r, "regime": regime, "seed": seed, "constrained": constrained,
                     "restarts": count}
                    for (r, regime, seed, constrained), count in sorted(cells.items())
                ]
                fields.append({"model": model, "field": field, **stats[key],
                               "core_cells": len(core_cells), "expected_core_cells": (d - 1) * 10,
                               "coverage": coverage, "raw_best_ratio_and_id": {
                                   role: raw_best.get((*key, role)) for role in ("overall", "noncommuting")},
                               **public})
        data.append({"d": d, "n": n, "m": m, "restarts": sum(f["restarts"] for f in fields),
                     "worker_s": sum(f["worker_s"] for f in fields),
                     "active_interval_s": last - first, "fields": fields})

    merged = {"campaign": campaign, "verification_counts": dict(verification_counts),
              "counterexamples": counterexamples,
              "counterexample_rationalization": "attempted" if counterexamples else "not_run",
              "targets": data}
    with (directory / "results.json").open("x") as out:
        json.dump(merged, out, default=str, indent=2, allow_nan=False)
        out.write("\n")

    with (directory / "summary.tsv").open("x", newline="") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(("d", "n", "m", "model", "restarts", "worker_s", "minimum_ratio",
                         "minimum_field", "minimum_id", "noncommuting_ratio", "noncommuting_field",
                         "noncommuting_id", "noncommuting_commutator", "noncommuting_rank"))
        for target in data:
            for model in ("E", "L"):
                fields = [f for f in target["fields"] if f["model"] == model]
                if not fields:
                    continue
                overall = min((f["overall"] for f in fields if f["overall"]),
                              key=lambda f: Decimal(f["ratio"]), default={})
                separated = min((f["noncommuting"] for f in fields if f["noncommuting"]),
                                key=lambda f: Decimal(f["ratio"]), default={})
                writer.writerow((target["d"], target["n"], target["m"], model,
                                 sum(f["restarts"] for f in fields),
                                 f"{sum(f['worker_s'] for f in fields):.6f}",
                                 overall.get("ratio"), overall.get("field"), overall.get("id"),
                                 separated.get("ratio"), separated.get("field"), separated.get("id"),
                                 separated.get("commutator"),
                                 separated.get("search", {}).get("long_double", {}).get("rank")))
    print(json.dumps({"verification_counts": dict(verification_counts),
                      "targets": len(data), "restarts": campaign["restarts"],
                      "search_wall_s": campaign["wall_s"],
                      "verification_wall_s": campaign["verification_and_summary_s"],
                      "counterexamples": len(counterexamples)}))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--workers", type=int, default=14, choices=range(1, 15))
    parser.add_argument("--source", type=Path, action="append",
                        help="Input batch directory; repeat to merge sequential searches")
    args = parser.parse_args()
    if os.environ.get("OMP_NUM_THREADS") != "1":
        parser.error("set OMP_NUM_THREADS=1")
    if args.source:
        args.directory.mkdir()
    summarize(args.directory, args.workers, args.source or [args.directory])


if __name__ == "__main__":
    main()
