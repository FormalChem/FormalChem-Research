"""Clarabel-free archive replay and exact soundness pressure checks."""

import sys

from .schema import NoClarabel, assert_no_clarabel

assert_no_clarabel()
if not any(isinstance(finder, NoClarabel) for finder in sys.meta_path):
    sys.meta_path.insert(0, NoClarabel())

from collections import Counter
from fractions import Fraction as F
import gzip
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, product
import json
from math import lcm
import os
from pathlib import Path
from random import Random
from resource import RUSAGE_SELF, getrusage
from tempfile import TemporaryDirectory
from time import monotonic

from .interval160 import BITS, Interval
from .localization import _edges, _exact_q, strong_anchor_orders
from .potentials import LJSpec, MorseSpec
from .schema import CertNode, InstanceSpec

THREAD_VARIABLES = ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS")
SAMPLE_COUNT = 1024
UNIT = 1 << BITS


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _archives(directory):
    found = {}
    for path in sorted(directory.rglob("*.json.gz")):
        _require(not path.is_symlink() and path.resolve().is_relative_to(directory) and path.is_file(),
                 f"invalid archive path {path}")
        found[path.relative_to(directory).as_posix()] = path
    return found


def _digests(archives):
    result = {}
    for name, path in archives.items():
        with path.open("rb") as stream:
            digest = sha256()
            while block := stream.read(1 << 20):
                digest.update(block)
        result[name] = digest.hexdigest()
    return result


def write_manifest(directory, manifest):
    """Write SHA-256 digests of the complete relative .json.gz inventory."""
    root, destination = Path(directory).resolve(), Path(manifest)
    _require(root.is_dir() and not destination.name.endswith(".json.gz"), "invalid manifest location")
    entries = _digests(_archives(root))
    _require(bool(entries), "empty certificate inventory")
    data = {"algorithm": "sha256", "archives": entries}
    with TemporaryDirectory(dir=destination.parent) as staged:
        ready = Path(staged) / destination.name
        with ready.open("x", encoding="utf-8") as stream:
            json.dump(data, stream, indent=2, sort_keys=True)
            stream.write("\n")
        try:
            os.link(ready, destination)
        except FileExistsError:
            _require(entries == verify_manifest(root, destination), "existing manifest differs")
    return data


def _unique_keys(pairs):
    out = dict(pairs)
    _require(len(out) == len(pairs), "duplicate manifest key")
    return out


def verify_manifest(directory, manifest):
    root = Path(directory).resolve()
    _require(root.is_dir(), "certificate root does not exist")
    with Path(manifest).open(encoding="utf-8") as stream:
        saved = json.load(stream, object_pairs_hook=_unique_keys)
    _require(set(saved) == {"algorithm", "archives"} and saved["algorithm"] == "sha256",
             "invalid certificate manifest")
    archives = _archives(root)
    _require(bool(archives) and set(saved["archives"]) == set(archives), "certificate archive inventory differs")
    actual = _digests(archives)
    changed = [name for name in archives if saved["archives"][name] != actual[name]]
    _require(not changed, f"certificate digest mismatch: {changed}")
    return actual


def _bounds(value, bits=BITS):
    return value if isinstance(value, Interval) else Interval.rational(value, bits=bits)


def _fields(potential, q, bits=BITS):
    if isinstance(potential, LJSpec):
        u = q**-3
        w = u**2
        return {"u": u, "w": w, "eps": w - 2*u, "energy": w - 2*u,
                "tau": 2*(w - u), "gamma": 2*(w - u)/q}
    q_iv = Interval.rational(q, bits=bits)
    u = potential.u_interval(q_iv)
    w = u.square()
    energy = (u - 1).square() - 1
    gamma = q_iv.sqrt().reciprocal() * u * (u - 1)
    return {"u": u, "w": w, "energy": energy, "eps": energy,
            "tau": q_iv * gamma, "gamma": gamma}


def _polynomial(coefficients, x):
    result = F(0)
    for coefficient in reversed(coefficients):
        result = result * x + coefficient
    return result


def _quadratic_upper(a, b, lo, hi):
    candidates = [lo, hi]
    if a < 0 and lo < -b / (2*a) < hi:
        candidates.append(-b / (2*a))
    return max(x * (a*x + b) for x in candidates)


def _compile(row, rhs_sign=-1):
    multiplier = lcm(row.rhs.denominator, *(c.denominator for c in row.terms.values()))
    return (tuple((j, int(c * multiplier)) for j, c in row.terms.items()),
            int(rhs_sign * row.rhs * multiplier), multiplier)


def _evaluate(compiled, lower, upper, scale):
    terms, constant, _ = compiled
    lo = hi = constant * scale
    for j, coefficient in terms:
        a, b = lower[j], upper[j]
        if coefficient < 0:
            a, b = b, a
        lo += coefficient * a
        hi += coefficient * b
    return lo, hi


def _test(counts, tag, condition):
    counts[tag] += 1
    if not condition:
        counts["violations"] += 1
        counts["violations:" + tag] += 1


def _physical_lift(model, potential, q):
    m = len(q)
    lift = dict(zip(model.variables["s"], q, strict=True))
    lift.update(zip(model.variables["W"], (q[e]*q[f] for e, f in combinations_with_replacement(range(m), 2)),
                    strict=True))
    fields = tuple(_fields(potential, x) for x in q)
    for name in ("u", "w", "eps", "energy", "tau", "gamma"):
        if name in model.variables:
            lift.update(zip(model.variables[name], (entry[name] for entry in fields), strict=True))
    if "force_product" in model.variables:
        lift.update(zip(model.variables["force_product"],
                        (fields[e]["gamma"] * q[f] for e in range(m) for f in range(m) if e != f),
                        strict=True))
    return lift, fields


def _lift_endpoints(lift, model, average):
    intervals = {j: _bounds(value) for j, value in lift.items()}
    factor = lcm(*(len(orbit) for orbit in model.orbits)) if average else 1
    lower = {j: v.lo * factor for j, v in intervals.items()}
    upper = {j: v.hi * factor for j, v in intervals.items()}
    if average:
        for orbit in model.orbits:
            a, b = (sum(ends[j] for j in orbit) // len(orbit) for ends in (lower, upper))
            for j in orbit:
                lower[j], upper[j] = a, b
    return lower, upper, factor * UNIT


def _canonical_order(points, order):
    if not order:
        return points
    pairs = _edges(len(points))
    index = {pair: e for e, pair in enumerate(pairs)}
    q = _exact_q(points)
    pivot_order = tuple(dict.fromkeys(e for e, _ in order))
    best = max(permutations(range(len(points))),
               key=lambda p: tuple(q[index[tuple(sorted((p[pairs[e][0]], p[pairs[e][1]])))]] for e in pivot_order))
    return tuple(points[i] for i in best)


def _samples(d, count):
    random = Random(422093 + d)
    base = ((0, 0), (1024, 0), (0, 1024), (1024, 1024)) if d == 2 else (
        (0, 0, 0), (1024, 0, 0), (512, 896, 0), (512, 256, 896))
    for _ in range(count):
        yield tuple(tuple(F(x + random.randint(-8, 8), 1024) for x in point) for point in base)


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _physical_cone_entries(kind, points, q):
    n, d = len(points), len(points[0])
    if kind == "shor":
        v = (F(1), *q)
        return tuple(v[i] * v[j] for i, j in combinations_with_replacement(range(len(v)), 2))
    if kind == "centered_gram":
        mean = tuple(sum(axis) / n for axis in zip(*points, strict=True))
        vectors = tuple(tuple(a - b for a, b in zip(row, mean, strict=True)) for row in points)
        return tuple(_dot(vectors[i], vectors[j]) + F(1, n)
                     for i, j in combinations_with_replacement(range(n), 2))
    _require(kind == "tensor", f"unsupported Gram comparison {kind}")
    deltas = tuple(tuple(a - b for a, b in zip(points[i], points[j], strict=True)) for i, j in _edges(n))
    return tuple(_dot(deltas[e], deltas[f])**2 - q[e] * q[f] / d
                 for e, f in combinations_with_replacement(range(len(q)), 2))


def _psd(matrix):
    matrix = [list(row) for row in matrix]
    for i, row in enumerate(matrix):
        pivot = row[i]
        if pivot < 0 or (not pivot and any(row[i+1:])):
            return False
        if pivot:
            for j in range(i + 1, len(matrix)):
                multiplier = row[j] / pivot
                for k in range(j, len(matrix)):
                    matrix[j][k] -= multiplier * row[k]
                    matrix[k][j] = matrix[j][k]
    return True


def _cone_audit(cone, compiled, raw, averaged, points, q, counts):
    raw_expected = None if cone.kind == "compression" else _physical_cone_entries(cone.kind, points, q)
    for lift, expected in ((raw, raw_expected), (averaged, None)):
        if lift is None:
            continue
        low, high, scale = lift
        entries = []
        for row in compiled:
            lo, hi = _evaluate(row, low, high, scale)
            _require(lo == hi, "PSD cone depends on an inexact non-geometric variable")
            entries.append(F(lo, row[2] * scale))
        if expected is None:
            matrix = [[F(0)] * cone.size for _ in range(cone.size)]
            for (i, j), value in zip(combinations_with_replacement(range(cone.size), 2), entries, strict=True):
                matrix[i][j] = matrix[j][i] = value
            _test(counts, "cone:" + cone.kind, _psd(matrix))
        else:
            _test(counts, "cone:" + cone.kind, tuple(entries) == expected)


def _scalar_corners(potential, lo, hi, counts):
    for envelope in potential.envelopes(lo, hi):
        if envelope.argument == "q":
            samples = ((q, _fields(potential, q, BITS + 64)[envelope.output]) for q in {lo, hi})
        else:
            u_lo = _bounds(_fields(potential, hi)["u"]).bounds()[0]
            u_hi = _bounds(_fields(potential, lo)["u"]).bounds()[1]
            samples = ((u, u**2) for u in {u_lo, u_hi})
        for argument, output in samples:
            bounds = output.bounds() if isinstance(output, Interval) else (output, output)
            value = _polynomial(envelope.coefficients, argument)
            side = envelope.sense
            _test(counts, "scalar_endpoint:" + envelope.output,
                  value <= bounds[0] if side == "lower" else value >= bounds[1])


def _row_corners(model, potential, rows, counts):
    """Evaluate the actual emitted rows at all corners of their scalar support."""
    m = len(model.box)
    s = {column: e for e, column in enumerate(model.variables["s"])}
    w = dict(zip(model.variables["W"], combinations_with_replacement(range(m), 2), strict=True))
    diag = {column: e for column, (e, f) in w.items() if e == f}
    fields = {column: (name, e) for name in ("u", "w", "eps", "energy", "tau", "gamma")
              for e, column in enumerate(model.variables.get(name, ()))}
    forces = dict(zip(model.variables.get("force_product", ()),
                      ((e, f) for e in range(m) for f in range(m) if e != f)))
    gamma = {e: potential.gamma_interval(Interval.rational(*box)).bounds()
             for e, box in enumerate(model.box)} if "gamma" in model.variables else {}
    endpoint_values = {(e, q): _fields(potential, q, BITS + 64)
                       for e, box in enumerate(model.box) for q in box}
    for row in rows:
        tag = row.tag
        if tag in ("RLT", "order_RLT"):
            supporting = {s[j] for j in row.terms if j in s}
            supporting.update(e for j in row.terms if j in w for e in w[j])
            edges = sorted(supporting)
            corners = set(product(*(dict.fromkeys(model.box[e]) for e in edges)))
            if tag == "order_RLT":
                # Cutting a box by q_e >= q_f can introduce new corners on
                # q_e = q_f even when the original endpoints do not align.
                for e, f in model.order:
                    if e not in supporting or f not in supporting:
                        continue
                    lo = max(model.box[e][0], model.box[f][0])
                    hi = min(model.box[e][1], model.box[f][1])
                    if lo <= hi:
                        for equal in {lo, hi}:
                            corners.update(product(*((equal,) if k in (e, f) else model.box[k] for k in edges)))
            for corner in sorted(corners):
                values = dict(zip(edges, corner, strict=True))
                if tag == "order_RLT" and any(values[e] < values[f] for e, f in model.order
                                             if e in values and f in values):
                    continue
                residual = sum(c * (values[s[j]] if j in s else values[w[j][0]] * values[w[j][1]])
                               for j, c in row.terms.items())
                _test(counts, "corner:" + tag, residual <= row.rhs)
        elif tag in ("force_product", "force_gamma_q"):
            for col in row.terms:
                if col in forces:
                    e, f = forces[col]
                    output = col
                    break
                if col in fields and fields[col][0] == "tau" and tag == "force_gamma_q":
                    e = f = fields[col][1]
                    output = col
                    break
            else:
                raise ValueError("force envelope lacks its product column")
            _require(all(j == output or s.get(j) == f or fields.get(j) == ("gamma", e)
                         for j in row.terms), "force envelope contains an unrelated column")
            for g, q in product(dict.fromkeys(gamma[e]), dict.fromkeys(model.box[f])):
                values = {j: q if j in s else g for j in row.terms}
                values[output] = g*q
                _test(counts, "corner:" + tag, sum(c * values[j] for j, c in row.terms.items()) <= row.rhs)
        elif tag.startswith(("potential_", "LJ_virial_")):
            edges = {s[j] if j in s else diag[j] if j in diag else fields[j][1] for j in row.terms}
            _require(len(edges) == 1, "univariate envelope contains several edges")
            e, = edges
            lo, hi = model.box[e]
            if tag == "potential_w":
                coefficients = {fields[j][0]: c for j, c in row.terms.items()}
                _require(set(coefficients) <= {"u", "w"}, "w envelope uses an unexpected scalar")
                a, b = (coefficients.get(name, F(0)) for name in ("w", "u"))
                u_lo = _bounds(_fields(potential, hi)["u"]).bounds()[0]
                u_hi = _bounds(_fields(potential, lo)["u"]).bounds()[1]
                for u in {u_lo, u_hi}:
                    _test(counts, "lifted_endpoint:" + tag, u * (a*u+b) <= row.rhs)
                # Use the same u in the linear and quadratic terms, including
                # tangent contacts that would be lost by independent rounding.
                _test(counts, "lifted_polynomial:" + tag,
                      _quadratic_upper(a, b, u_lo, u_hi) <= row.rhs)
                continue
            for q in {lo, hi}:
                data = endpoint_values[e, q]
                values = {j: q if j in s else q*q if j in diag else data[fields[j][0]] for j in row.terms}
                bits = BITS + 64
                if all(isinstance(v, F) for v in values.values()):
                    upper = sum(row.terms[j] * v for j, v in values.items())
                else:
                    upper = sum((row.terms[j] * _bounds(v, bits) for j, v in values.items()),
                                Interval(0, 0, bits)).bounds()[1]
                _test(counts, "lifted_endpoint:" + tag, upper <= row.rhs)


def _audit_model(model, potential, points, counts, *, force, compiled_rows, compiled_cones):
    q = _exact_q(points)
    _require(all(lo <= value <= hi for value, (lo, hi) in zip(q, model.box, strict=True))
             and all(q[e] >= q[f] for e, f in model.order), "physical sample outside model support")
    lift, fields = _physical_lift(model, potential, q)
    raw = _lift_endpoints(lift, model, False)
    averaged = _lift_endpoints(lift, model, True) if model.orbits else None
    for compiled, row in compiled_rows:
        for variant in (raw, averaged) if averaged is not None else (raw,):
            _test(counts, "row:" + row.tag, _evaluate(compiled, *variant)[1] <= 0)
    for cone, compiled in compiled_cones:
        _cone_audit(cone, compiled, raw, averaged, points, q, counts)
    if force:
        _audit_force_identities(model, points, fields, raw, counts)
    if averaged is not None:
        counts["orbit_averaged_lifts"] += 1
        aliases = {column: orbit[0] for orbit in model.orbits for column in orbit}
        for row in model.equalities:
            if row.tag == "orbit_average":
                terms = Counter()
                for j, c in row.terms.items():
                    terms[aliases.get(j, j)] += c
                _test(counts, "equality:orbit_average", not any(terms.values()))


def _audit_force_identities(model, points, fields, lift, counts):
    n = len(points)
    pairs = _edges(n)
    index = {pair: e for e, pair in enumerate(pairs)}

    def gamma(i, j):
        a, b = (i, j) if i < j else (j, i)
        return fields[index[a, b]]["gamma"]

    projections = []
    for i in range(n):
        vectors = [tuple(a-b for a, b in zip(points[i], points[j], strict=True))
                   for j in range(n)]
        for k in range(n):
            if i != k:
                projections.append(2 * sum((_bounds(gamma(i, j)) * _dot(vectors[j], vectors[k])
                                            for j in range(n) if j != i), Interval(0, 0)))
    expected = {
        "force_projection": iter(projections),
        "virial": iter((sum((_bounds(field["tau"]) for field in fields), Interval(0, 0)),)),
    }
    for row in model.equalities:
        _require(row.tag in expected, f"unhandled stationary equality {row.tag}")
        identity = next(expected[row.tag])
        compiled = _compile(row)
        lower, upper = _evaluate(compiled, *lift)
        denominator = compiled[2] * lift[2]
        _test(counts, "identity:" + row.tag,
              lower * UNIT <= identity.hi * denominator and identity.lo * denominator <= upper * UNIT)


def check_row_family_soundness(potential, d, *, samples=SAMPLE_COUNT, envelope_models=()):
    """Audit the real WP-1A row builders under physical and orbit-averaged lifts.

    Additional models supply every archive box encountered by the master
    replay. Their actual envelope rows are audited at endpoints and corners.
    Stationarity equalities on generic clouds are checked as identities for
    the Cartesian force residual, whose zero value requires stationarity.
    """
    assert_no_clarabel()
    from . import relaxation_sdp as sdp

    _require(d in (2, 3) and samples >= 1000, "row gate requires at least 1,000 physical configurations")
    started = monotonic()
    n = 4
    kind, rho = ("lj", None) if isinstance(potential, LJSpec) else ("morse", potential.rho)
    instance = InstanceSpec(d, n, kind, rho, F(0), F(1, 100000), F(17, 20), F(8, 5), True)
    order = strong_anchor_orders(n, 0)
    ordered = sdp.make_model(instance, 0, is_stationary=True, symmetry=False,
                             order=order, order_rlt=True, force_rows=True)
    symmetric = sdp.make_model(instance, 0, is_stationary=True, symmetry=True, order=())
    _require(bool(symmetric.orbits), "row gate has no nontrivial orbit lift")
    # Keep the centers interior so the CurvedForceRows Taylor derivatives
    # are exercised separately from the endpoint supports.
    curvature = sdp.curved_force_rows(ordered, tuple((lo+hi)/2 for lo, hi in ordered.box))
    counts = Counter()
    for model, extra, force in ((ordered, curvature, True), (symmetric, (), False)):
        rows = (*model.inequalities, *extra)
        compiled_rows = tuple((_compile(row), row) for row in rows)
        compiled_cones = tuple((cone, tuple(_compile(row, 1) for row in cone.entries))
                               for cone in model.psd_cones)
        _row_corners(model, potential, rows, counts)
        for points in _samples(d, samples):
            points = _canonical_order(points, model.order)
            _audit_model(model, potential, points, counts, force=force,
                         compiled_rows=compiled_rows, compiled_cones=compiled_cones)
    counts["curved_force_rows"] = len(curvature)
    seen_boxes = set(ordered.box) | set(symmetric.box)
    for model in envelope_models:
        _require((model.instance.potential_kind, model.instance.rho) == (kind, rho),
                 "audit model potential differs")
        _row_corners(model, potential, model.inequalities, counts)
        seen_boxes.update(model.box)
    for lo, hi in sorted(seen_boxes):
        _scalar_corners(potential, lo, hi, counts)
    required = ("row:distance_moment", "row:centered_moment", "cone:tensor", "cone:centered_gram",
                "cone:shor", "row:RLT", "row:order_RLT", "row:potential_energy",
                "identity:force_projection", "corner:RLT", "corner:order_RLT",
                "corner:force_product", "corner:force_gamma_q", "curved_force_rows",
                "orbit_averaged_lifts", "scalar_endpoint:energy")
    _require(all(counts[tag] > 0 for tag in required), "incomplete row family or corner coverage")
    assert_no_clarabel()
    return {"configurations": samples, "violations": 0, **counts, "wall_time": monotonic() - started}


def _physical_axial(points, q, potential, counts):
    n = len(points)
    pairs = _edges(n)
    distances = dict(zip(pairs, q, strict=True))
    bits = BITS + 64
    zero = Interval(0, 0, bits)
    factor = F(-6) if isinstance(potential, LJSpec) else -2 * potential.rho
    gamma = {edge: _bounds(_fields(potential, value, bits)["gamma"], bits)
             for edge, value in distances.items()}
    hessian_tangent = {edge: potential.radial_hessian_intervals(Interval.rational(value, bits=bits))[0]
                       for edge, value in distances.items()}

    def edge(i, j):
        return (i, j) if i < j else (j, i)

    for i in range(n):
        deltas = tuple(tuple(a-b for a, b in zip(points[j], points[i], strict=True))
                       for j in range(n))
        force = tuple(sum((hessian_tangent[edge(i, j)] * vec[a] for j, vec in enumerate(deltas)
                           if j != i), zero) for a in range(len(points[0])))
        for j in range(n):
            if i == j:
                continue
            e = edge(i, j)
            axial = gamma[e] * distances[e]
            for k in range(n):
                if k != i and k != j:
                    f = edge(i, k)
                    inner = (distances[e] + distances[f] - distances[edge(j, k)]) / 2
                    _test(counts, "axial_geometry", inner == _dot(deltas[j], deltas[k]))
                    axial += gamma[f] * inner
            direct = sum((x * y for x, y in zip(deltas[j], force, strict=True)), zero)
            predicted = axial * factor
            _test(counts, "axial_force", max(direct.lo, predicted.lo) <= min(direct.hi, predicted.hi))


def _separation_profile(points, q, potential, separator, counts):
    n = len(points)
    distances = dict(zip(_edges(n), q, strict=True))
    i, j = min(distances, key=distances.__getitem__)
    r_sq = distances[i, j]
    bits = BITS + 64
    r = Interval.rational(r_sq, bits=bits).sqrt()
    shift = F(1, 4) if isinstance(potential, LJSpec) else F(0)
    left, right, mix = F(1, 4), F(1, 3), F(1, 3)
    for k in range(n):
        if k in (i, j):
            continue
        l, h = i, j
        a_sq, b_sq = (distances[tuple(sorted((v, k)))] for v in (l, h))
        if a_sq > b_sq:
            l, h = h, l
            a_sq, b_sq = b_sq, a_sq
        a, b = (Interval.rational(x, bits=bits).sqrt() for x in (a_sq, b_sq))
        x, t = (a / r), ((b-a) / r)
        bound = separator._bound_cell(
            potential, n - 2, Interval.rational(*r.bounds()), Interval.rational(*x.bounds()),
            Interval.rational(*t.bounds()), shift, (left, right), mix,
            (True, None, None), F(10))
        uv = [_bounds(_fields(potential, value, bits)["u"], bits) for value in (r_sq, a_sq, b_sq)]
        energies = [potential.energy_interval(Interval.rational(value, bits=bits))
                    for value in (r_sq, a_sq, b_sq)]
        h0, ha, hb = (u * (u - 1) for u in uv)
        axis = tuple(y-x for x, y in zip(points[l], points[h], strict=True))
        projections = [_dot(tuple(y-x for x, y in zip(points[v], points[k], strict=True)), direction)
                       for v, direction in ((l, axis), (h, tuple(-x for x in axis)))]
        normal = tuple(Interval.rational(p / q, bits=bits) if isinstance(potential, LJSpec)
                       else Interval.rational(p, bits=bits) / (distance * r)
                       for p, q, distance in zip(projections, (a_sq, b_sq), (a, b), strict=True))
        actual = (energies[0] + (shift+left+right)*h0) * F(1, n-2)
        actual += (1-mix/2) * (energies[1] + energies[2] + shift*(ha+hb))
        actual += left*ha*normal[0] + right*hb*normal[1]
        _test(counts, "profile_slack", bound is not None and bound <= actual.bounds()[0])


def _separation_background(points, potential, separator, counts):
    bits = BITS + 64
    # Add two endpoints to the background cloud. The diameter criterion and
    # optional normalized-LJ background use independent physical distances.
    base = tuple(tuple(F(4, 3) * x for x in point) for point in points)
    end = (F(5, 2), *(F(0) for _ in points[0][1:]))
    cloud = (*base, tuple(F(0) for _ in end), end)
    # A translated base avoids coincidence with either extra endpoint.
    cloud = tuple(tuple(x + F(3, 8) for x in point) for point in cloud[:-2]) + cloud[-2:]
    n = len(cloud)
    q = dict(zip(_edges(n), _exact_q(cloud), strict=True))
    trial = F(5, 2)
    field = separator.field(potential, trial)
    energy = {e: potential.energy_interval(Interval.rational(value, bits=bits)) for e, value in q.items()}
    for k in range(n - 2):
        _test(counts, "field_slack", field <= (energy[k, n-2] + energy[k, n-1]).bounds()[0])
    total = sum(energy.values(), Interval(0, 0, bits))
    lower = separator._diameter_lower(n, potential, trial, {})
    _test(counts, "background_slack", lower <= total.bounds()[0])
    shift = F(1, 4) if isinstance(potential, LJSpec) else F(0)
    background = (*base[:-1], end)
    q_bg = _exact_q(background)
    # The background includes a long pair between its first point and end.
    # Use a dyadic threshold below the smallest possible length of that pair.
    threshold = F(19, 8)
    _require(q_bg[len(background)-2] >= threshold**2, "background cloud misses the test threshold")
    shifted = []
    for value in q_bg:
        data = _fields(potential, value, bits)
        u = _bounds(data["u"], bits)
        shifted.append(_bounds(data["energy"], bits) + shift*u*(u-1))
    background_energy = sum(shifted, Interval(0, 0, bits)).bounds()[0]
    lower = separator._scaled_background(potential, len(background)+2, {}, threshold, shift)
    _test(counts, "scaled_background_slack", lower <= background_energy)


def check_separation_identities(potential, d, *, samples=128):
    """Pressure-check the axial identity and the certified profile/background bounds."""
    assert_no_clarabel()
    from . import separation

    _require(d in (2, 3) and samples > 0, "invalid separation audit sample size")
    started = monotonic()
    counts = Counter()
    for points in _samples(d, samples):
        points = tuple(tuple(F(4, 5) * x for x in point) for point in points)
        q = _exact_q(points)
        _physical_axial(points, q, potential, counts)
        _separation_profile(points, q, potential, separation, counts)
        _separation_background(points, potential, separation, counts)
    assert_no_clarabel()
    return {"configurations": samples, "violations": 0, **counts, "wall_time": monotonic() - started}


def exclusion_archive_replay(instance, weak_mask):
    """Bind a WP-1A exclusion archive to its trusted instance and graph."""
    def run(path, audit_model):
        from . import branch_and_bound as branch
        from . import relaxation_sdp as sdp
        from .localization import _child_boxes

        result = branch.verify_exclusion_tree(path, instance, weak_mask)
        with gzip.open(path, "rt", encoding="utf-8") as stream:
            header = json.loads(stream.readline())
            order = tuple(map(tuple, header["order"]))
            pending = [sdp.initial_box(instance, weak_mask)]
            for line in stream:
                row = json.loads(line)
                node = CertNode.from_json(row["node"])
                box = pending.pop()
                if node.kind == "split":
                    pending.extend(reversed(_child_boxes(box, node.split_edge, node.split_value)))
                elif node.kind in ("dual", "farkas"):
                    audit_model(sdp.make_model(instance, weak_mask, box, is_stationary=instance.is_stationary,
                                               order=order, **row["model"]))
        return result

    return run


def localization_archive_replay(root, potential, **kwargs):
    """Bind a localization archive to its trusted root and exact SDP replay."""
    def run(path, audit_model):
        from .localization import read_localization_tree, verify_localization_tree

        with path.open("rb") as stream:
            tree = read_localization_tree(stream)
        summary = verify_localization_tree(root, potential, tree, audit_model=audit_model, **kwargs)
        return {"reference_orbits_ordered": summary.reference_orbits_ordered,
                "localized_leaves": summary.localized_leaves, "excluded_leaves": summary.excluded_leaves,
                "failures": 0}

    return run


def verify_all(directory, manifest, archive_replays, instances):
    """Verify the archive inventory and replay every archive under NoClarabel.

    archive_replays maps each manifest-relative path to a callback accepting
    (path, audit_model). A callback raises on an invalid certificate or returns
    its replay summary. It calls audit_model on the exact rebuilt box models
    used in replay so that actual certificate envelopes reach the corner gate.
    instances supplies (potential, dimension) pairs for the pressure gates.
    """
    assert_no_clarabel()
    started = monotonic()
    threads = {name: os.environ.get(name) for name in THREAD_VARIABLES}
    _require(all(value == "1" for value in threads.values()), "verification thread variables must all equal 1")
    instances = tuple(instances)
    _require(bool(instances), "missing pressure-gate instances")
    root = Path(directory).resolve()
    hashes = verify_manifest(root, manifest)
    _require(set(archive_replays) == set(hashes), "archive replay coverage differs from the manifest")
    corner_counts = Counter()
    scalar_boxes = set()

    def audit_model(model):
        instance = model.instance
        potential = LJSpec() if instance.potential_kind == "lj" else MorseSpec(instance.rho)
        _row_corners(model, potential, model.inequalities, corner_counts)
        for lo, hi in model.box:
            key = potential, lo, hi
            if key not in scalar_boxes:
                _scalar_corners(potential, lo, hi, corner_counts)
                scalar_boxes.add(key)

    rows = []
    separation = []
    for potential, d in instances:
        rows.append(check_row_family_soundness(potential, d))
        separation.append(check_separation_identities(potential, d))
    _require(not any(record["violations"] for record in (*rows, *separation)),
             "physical or endpoint pressure gate reported a violation")
    records = {}
    for name, callback in sorted(archive_replays.items()):
        report = callback(root / name, audit_model)
        _require(report is not None and report is not False, f"replay supplied no result for {name}")
        if isinstance(report, dict):
            _require(all(report.get(key, 0) == 0 for key in
                         ("failures", "verification_failures", "total_failures", "violations")),
                     f"archive replay reported a failure in {name}")
        records[name] = report
    _require(not corner_counts["violations"], "archive endpoint or corner pressure gate reported a violation")
    assert_no_clarabel()
    return {
        "archive_count": len(hashes), "replays": records, "row_soundness": rows,
        "separation_identities": separation, "archive_box_audit": dict(corner_counts),
        "sha256_verified": len(hashes), "threads": threads, "clarabel_imported": False,
        "wall_time": monotonic() - started, "peak_rss_kib": getrusage(RUSAGE_SELF).ru_maxrss,
        "total_failures": 0,
    }
