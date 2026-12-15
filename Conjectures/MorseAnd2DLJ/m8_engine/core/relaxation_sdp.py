"""Lifted distance-box relaxations and solver-independent rational replay."""

from collections import defaultdict
from dataclasses import dataclass, replace
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, isfinite

from .census import automorphisms, edges
from .interval160 import Interval
from .potentials import LJSpec, MorseSpec
from .schema import (BoxModelSpec, ExactRow, InstanceSpec, PSDConeSpec, assert_dyadic,
                     assert_no_clarabel, centered_moment_coeff, distance_moment_coeff,
                     tensor_denom)

FACTOR_BITS = 44
UNIT = 1 << FACTOR_BITS


class OrderInfeasible(ValueError):
    pass


def potential_for(instance):
    return LJSpec() if instance.potential_kind == "lj" else MorseSpec(instance.rho)


@lru_cache(maxsize=64)
def initial_box(instance: InstanceSpec, weak_mask: int):
    m = comb(instance.n, 2)
    if not 0 <= weak_mask < 1 << m:
        raise ValueError("weak mask outside graph")
    short, weak = potential_for(instance).weak_edge_root_brackets(instance.tau)
    weak_lo, weak_hi = weak.bounds()
    weak_radial_lo = max(instance.r_min, weak_lo) if instance.r_min > short.bounds()[1] else instance.r_min
    strong_radial_hi = min(instance.diameter, weak_hi)
    # Keep empty physical cases representable by contradictory energy rows.
    # The exact Farkas certificate can then account for their exclusion.
    if weak_radial_lo > instance.diameter:
        weak_radial_lo = instance.r_min
    if strong_radial_hi < instance.r_min:
        strong_radial_hi = instance.diameter
    return tuple((weak_radial_lo ** 2, instance.diameter ** 2)
                 if weak_mask >> e & 1 else (instance.r_min ** 2, strong_radial_hi ** 2)
                 for e in range(m))


@lru_cache(maxsize=64)
def _actions(n, mask):
    return tuple(sorted(set(automorphisms(n, mask))))


def order_chain(n, mask):
    group = _actions(n, mask)
    order = []
    for i in range(comb(n, 2)):
        orbit = sorted({p[i] for p in group} - {i})
        order.extend((i, j) for j in orbit)
        group = tuple(p for p in group if p[i] == i)
    return tuple(order)


def check_order(n, mask, order):
    """Verify successive maximizations within the current point stabilizer."""
    group = _actions(n, mask)
    remaining = list(order)
    while remaining:
        i = remaining[0][0]
        if not 0 <= i < comb(n, 2):
            raise ValueError("order pivot outside graph")
        orbit = {(i, p[i]) for p in group if p[i] != i}
        prefix = remaining[:len(orbit)]
        if not orbit or set(prefix) != orbit or len(prefix) != len(orbit):
            raise ValueError("order violates stabilizer chain")
        remaining = remaining[len(orbit):]
        group = tuple(p for p in group if p[i] == i)
    fixed = {e for pair in order for e in pair}
    return tuple(p for p in group if all(p[e] == e for e in fixed))


def check_support(model: BoxModelSpec):
    group = check_order(model.instance.n, model.weak_mask, model.order)
    group = tuple(p for p in group if all(model.box[e] == model.box[f] for e, f in enumerate(p)))
    if model.stabilizer and model.stabilizer != group:
        raise ValueError("stabilizer must fix order and box pointwise as constraints")
    m = len(model.box)
    lookup = _lift_indices(m)
    if model.orbits != _orbits(model.variables, model.stabilizer, m, lookup):
        raise ValueError("stored orbits do not match the stabilizer")
    return True


@lru_cache(maxsize=32)
def _lift_indices(m):
    return {pair: k for k, pair in enumerate(combinations_with_replacement(range(m), 2))}


def _orbits(variables, group, m, lookup):
    orbits = set()
    if len(group) <= 1:
        return ()
    for name, columns in variables.items():
        if name == "W":
            for i, j in lookup:
                orbit = tuple(sorted({columns[lookup[tuple(sorted((p[i], p[j])))]] for p in group}))
                if len(orbit) > 1:
                    orbits.add(orbit)
        else:
            for i in range(m):
                orbit = tuple(sorted({columns[p[i]] for p in group}))
                if len(orbit) > 1:
                    orbits.add(orbit)
    return tuple(sorted(orbits))


def _row(terms, rhs=0, tag=""):
    result = defaultdict(F)
    for i, value in terms:
        result[i] += value
    return ExactRow(result, rhs, tag)


def _affine(terms, rhs=0, tag=""):
    return ExactRow(dict(terms), rhs, tag)


@lru_cache(maxsize=8192)
def _scalar_bounds(potential, lo, hi):
    energy = potential.energy_range(lo, hi)
    q = Interval.rational(lo, hi)
    tau = potential.virial_interval(q).bounds()
    gamma = potential.gamma_interval(q).bounds()
    if isinstance(potential, MorseSpec):
        u = potential.u_interval(q)
        return {"energy": energy, "tau": tau, "gamma": gamma,
                "u": u.bounds(), "w": u.square().bounds()}
    return {"energy": energy, "tau": tau, "gamma": gamma}


def _interval_box(model):
    potential = potential_for(model.instance)
    cols = model.variables
    m = len(model.box)
    out = dict(zip(cols["s"], model.box))
    for (i, j), column in zip(_lift_indices(m), cols["W"]):
        a, b = model.box[i]
        c, d = model.box[j]
        out[column] = a*c, b*d
    for i, (lo, hi) in enumerate(model.box):
        for name, limits in _scalar_bounds(potential, lo, hi).items():
            if name in cols:
                out[cols[name][i]] = limits
            elif name == "energy" and "eps" in cols:
                out[cols["eps"][i]] = limits
    if "force_product" in cols:
        for (e, f), column in zip(((e, f) for e in range(m) for f in range(m) if e != f),
                                   cols["force_product"]):
            a, b = out[cols["gamma"][e]]
            c, d = model.box[f]
            corners = a*c, a*d, b*c, b*d
            out[column] = min(corners), max(corners)
    return out


def _energy_terms(variables, e):
    if "eps" in variables:
        return ((variables["eps"][e], F(1)),)
    return ((variables["w"][e], F(1)), (variables["u"][e], F(-2)))


def energy_objective(model):
    return dict(pair for e in range(len(model.box)) for pair in _energy_terms(model.variables, e))


def _mccormick(x, y, xy, a, b, c, d, tag):
    return (_row(((xy, -1), (x, c), (y, a)), a*c, tag),
            _row(((xy, -1), (x, d), (y, b)), b*d, tag),
            _row(((xy, 1), (x, -c), (y, -b)), -b*c, tag),
            _row(((xy, 1), (x, -d), (y, -a)), -a*d, tag))


@lru_cache(maxsize=4096)
def _envelopes(potential, lo, hi):
    return potential.envelopes(lo, hi)


def exact_row(model, e, envelope):
    """Translate a certified rational envelope into one lifted inequality."""
    cols = model.variables
    sign = 1 if envelope.sense == "upper" else -1
    output = _energy_terms(cols, e) if envelope.output == "energy" else (
        (cols[envelope.output][e], F(1)),)
    if envelope.argument == "q":
        arguments = cols["s"][e], cols["W"][_lift_indices(len(model.box))[e, e]]
    else:
        arguments = cols["u"][e], cols["w"][e]
    constant, *coefficients = envelope.coefficients
    return _row([(i, sign * c) for i, c in output] +
                [(i, -sign * c) for i, c in zip(arguments, coefficients)],
                sign * constant, "potential_" + envelope.output)


@lru_cache(maxsize=32)
def _gram_map(n):
    centering = tuple(tuple(F(i == j) - F(1, n) for j in range(n)) for i in range(n))
    return tuple(tuple(tuple(-(centering[i][a] * centering[j][b] +
                               centering[i][b] * centering[j][a]) / 2
                             for a, b in edges(n)) for j in range(n)) for i in range(n))


@lru_cache(maxsize=32)
def _tensor_entries(d, n):
    """Integer numerator of the Gram of traceless direction tensors."""
    m = len(edges(n))
    index = {pair: e for e, pair in enumerate(edges(n))}
    lift = _lift_indices(m)
    den = tensor_denom(d)

    def delta(coefficients, a, b, sign):
        if a != b:
            coefficients[index[tuple(sorted((a, b)))]] += sign

    result = []
    for e, f in lift:
        i, j = edges(n)[e]
        k, l = edges(n)[f]
        coefficients = defaultdict(int)
        delta(coefficients, i, l, 1)
        delta(coefficients, j, k, 1)
        delta(coefficients, i, k, -1)
        delta(coefficients, j, l, -1)
        values = defaultdict(int)
        for a, b in combinations_with_replacement(sorted(coefficients), 2):
            values[lift[a, b]] += (den // 4) * coefficients[a] * coefficients[b] * (1 + (a != b))
        values[lift[e, f]] -= den // d
        result.append(tuple((c, v) for c, v in sorted(values.items()) if v))
    return tuple(result)


def cone_maps(model):
    n, d = model.instance.n, model.instance.d
    s, W = model.variables["s"], model.variables["W"]
    m = len(s)
    gram = _gram_map(n)
    tensor = tuple(_affine(((W[i], F(c, tensor_denom(d))) for i, c in entries), tag="tensor")
                   for entries in _tensor_entries(d, n))
    # Adding the all-ones projector preserves PSD and removes the fixed null direction.
    centered = tuple(_affine(zip(s, gram[i][j]), F(1, n), "centered_gram")
                     for i, j in combinations_with_replacement(range(n), 2))
    lift = tuple(_affine((), 1, "shor") if j == 0 else
                 _affine(((s[j - 1], 1),), tag="shor") if i == 0 else
                 _affine(((W[_lift_indices(m)[i - 1, j - 1]], 1),), tag="shor")
                 for i, j in combinations_with_replacement(range(m + 1), 2))
    return (PSDConeSpec("tensor", m, tensor), PSDConeSpec("centered_gram", n, centered),
            PSDConeSpec("shor", m + 1, lift))


def _geometry_rows(model, order_rlt):
    d, n = model.instance.d, model.instance.n
    pairs = edges(n)
    m = len(pairs)
    s, W = model.variables["s"], model.variables["W"]
    w = lambda i, j: W[_lift_indices(m)[tuple(sorted((i, j)))]]
    for (i, j), column in zip(_lift_indices(m), W):
        yield from _mccormick(s[i], s[j], column, *model.box[i], *model.box[j], "RLT")
    for i, j in model.order:
        yield _row(((s[j], 1), (s[i], -1)), 0, "order")
        if order_rlt:
            for k, (lo, hi) in enumerate(model.box):
                yield _row(((w(j, k), 1), (w(i, k), -1), (s[i], lo), (s[j], -lo)),
                           0, "order_RLT")
                yield _row(((w(i, k), 1), (w(j, k), -1), (s[i], -hi), (s[j], hi)),
                           0, "order_RLT")

    pair_index = {pair: e for e, pair in enumerate(pairs)}
    for vertex_set in combinations(range(n), 3):
        ids = tuple(pair_index[pair] for pair in combinations(vertex_set, 2))
        yield _row([(w(i, i), 1) for i in ids] +
                   [(w(i, j), -2) for i, j in combinations(ids, 2)], 0, "Heron")
        for i in ids:
            j, k = (j for j in ids if j != i)
            # q_i <= q_j+q_k+2 sqrt(q_j*q_k), via weighted AM-GM.
            for ratio in (F(1), (Interval.rational(model.box[k][0] + model.box[k][1]) /
                                (model.box[j][0] + model.box[j][1])).sqrt().bounds()[0]):
                yield _row(((s[i], 1), (s[j], -1 - ratio), (s[k], -1 - 1/ratio)),
                           0, "triangle")

    for k in range(d + 1, n + 1):
        for vertices in combinations(range(n), k):
            indices = tuple(pair_index[pair] for pair in combinations(vertices, 2))
            diag = [(w(i, i), -1) for i in indices]
            coeff = distance_moment_coeff(d, k)
            yield _row(diag + [(w(i, j), coeff * (1 + (i != j)))
                              for i, j in combinations_with_replacement(indices, 2)],
                       0, "distance_moment")
            yield _row(diag + [(w(i, j), centered_moment_coeff(
                d, k, len(set(pairs[i]).intersection(pairs[j]))) * (1 + (i != j)))
                for i, j in combinations_with_replacement(indices, 2)],
                0, "centered_moment")


def _force_geometry(model):
    """Stationarity gives sum_{e at vertex i} gamma_e (x_i-x_j)=0.

    Project against each x_i-x_k. The lifted gamma*q terms are bounded
    simultaneously by three-distance interval McCormick inequalities.
    """
    cols = model.variables
    s, gamma, tau = cols["s"], cols["gamma"], cols["tau"]
    potential = potential_for(model.instance)
    n = model.instance.n
    index = {pair: e for e, pair in enumerate(edges(n))}
    for (e, f), auxiliary in zip(((e, f) for e in range(len(s))
                                 for f in range(len(s)) if e != f), cols["force_product"]):
        yield from _mccormick(gamma[e], s[f], auxiliary,
                               *_scalar_bounds(potential, *model.box[e])["gamma"], *model.box[f],
                               "force_product")
    for e, (lo, hi) in enumerate(model.box):
        yield from _mccormick(gamma[e], s[e], tau[e],
                               *_scalar_bounds(potential, lo, hi)["gamma"], lo, hi, "force_gamma_q")

    def edge(i, j):
        return index[tuple(sorted((i, j)))]

    def force_product(e, f):
        if e == f:
            return tau[e]
        return cols["force_product"][e * (len(s) - 1) + f - (f > e)]

    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            terms = [(tau[edge(i, k)], 2)]
            for j in range(n):
                if j != i and j != k:
                    e = edge(i, j)
                    terms.extend(((tau[e], 1), (force_product(e, edge(i, k)), 1),
                                  (force_product(e, edge(j, k)), -1)))
            yield _row(terms, 0, "force_projection")


def make_model(instance: InstanceSpec, weak_mask: int, box=None, *, is_stationary: bool,
               sdp=True, symmetry=True, order=None, order_rlt=False, rank_cuts=(),
               force_rows=False):
    if type(is_stationary) is not bool or is_stationary is not instance.is_stationary:
        raise ValueError("explicit is_stationary must match InstanceSpec")
    if force_rows and symmetry:
        raise ValueError("force products require full coordinates")
    potential = potential_for(instance)
    root = initial_box(instance, weak_mask)
    box = root if box is None else tuple((F(lo), F(hi)) for lo, hi in box)
    m = len(root)
    if len(box) != m:
        raise ValueError("wrong number of box edges")
    if any(lo > hi for lo, hi in box):
        raise OrderInfeasible("empty distance interval")
    if any(lo < rlo or hi > rhi for (lo, hi), (rlo, rhi) in zip(box, root)):
        raise ValueError("model box extends beyond its graph root")
    order = (order_chain(instance.n, weak_mask) if symmetry else ()) if order is None else tuple(order)
    group = check_order(instance.n, weak_mask, order) if symmetry or order else ()
    group = tuple(p for p in group if all(box[e] == box[f] for e, f in enumerate(p))) if symmetry else ()
    if any(box[a][1] < box[b][0] for a, b in order):
        raise OrderInfeasible("distance box violates its order chain")
    variables = {}
    count = 0
    layout = [("s", m), ("W", m * (m + 1) // 2)]
    layout.extend((name, m) for name in (("eps",) if isinstance(potential, LJSpec) else ("u", "w")))
    if is_stationary or force_rows:
        layout.append(("tau", m))
    if force_rows:
        layout.extend((("gamma", m), ("force_product", m * (m - 1))))
    for name, size in layout:
        variables[name] = tuple(range(count, count + size))
        count += size
    orbits = _orbits(variables, group, m, _lift_indices(m))
    model = BoxModelSpec(instance, weak_mask, box, variables, stabilizer=group,
                         orbits=orbits, order=order)
    rows = list(_geometry_rows(model, order_rlt))
    equalities = [_row(((i, 1), (orbit[0], -1)), 0, "orbit_average")
                  for orbit in orbits for i in orbit[1:]]
    for e, (lo, hi) in enumerate(box):
        energy = _energy_terms(variables, e)
        energy_lb, energy_ub = potential.energy_range(lo, hi)
        if weak_mask >> e & 1:
            energy_lb = max(-instance.tau, energy_lb)
        else:
            energy_ub = min(-instance.tau, energy_ub)
        rows.extend((_row(energy, energy_ub, "energy_upper"),
                     _row(((i, -c) for i, c in energy), -energy_lb, "energy_lower")))
        # The divided ratio |u(q)-1| / |q-1| decreases with q, so
        # evaluating at hi gives a quadratic support through the minimum.
        if isinstance(potential, LJSpec):
            ratio = hi**-1 + hi**-2 + hi**-3
        else:
            if hi == 1:
                ratio = potential.rho/2
            else:
                u = potential.u_interval(Interval.rational(hi))
                ratio = ((u-1) / (1-hi)).bounds()[0]
            ratio = max(ratio, F(0))
        curvature = ratio**2
        diag = variables["W"][_lift_indices(m)[e,e]]
        rows.append(_row([(diag,curvature),(variables["s"][e],-2*curvature)] +
                         [(i,-a) for i,a in energy],1-curvature,"pair_minimum"))
        for envelope in _envelopes(potential, lo, hi):
            if (envelope.output in variables or envelope.output == "energy") and (
                    envelope.argument == "q" or "u" in variables):
                rows.append(exact_row(model, e, envelope))
    if is_stationary:
        equalities.append(_row(((i, 1) for i in variables["tau"]), 0, "virial"))
        # For LJ, 2 eps - tau = -2 q^-3. Convex q^-3 yields additional
        # affine inverse-power bounds and its tangent inequality in tau/eps.
        if isinstance(potential, LJSpec):
            for e, (lo, hi) in enumerate(box):
                s, eps, tau = (variables[name][e] for name in ("s", "eps", "tau"))
                for q in sorted({lo, hi, (lo + hi) / 2, *({F(1)} if lo <= 1 <= hi else set())}):
                    rows.append(_row(((eps, 2), (tau, -1), (s, -6*q**-4)),
                                     -8*q**-3, "LJ_virial_tangent"))
                slope = (hi**-3 - lo**-3) / (hi - lo) if hi > lo else -3*lo**-4
                rows.append(_row(((eps, -2), (tau, 1), (s, -2*slope)),
                                 2*(lo**-3 - slope*lo), "LJ_virial_secant"))
    if force_rows:
        for row in _force_geometry(model):
            if row.tag != "force_projection":
                rows.append(row)
            elif is_stationary:
                equalities.append(row)
    rows.extend(exact_rank_row(model, cut) for cut in rank_cuts)
    return replace(model, inequalities=tuple(rows), equalities=tuple(equalities),
                   psd_cones=cone_maps(model) if sdp else ())


def _compression_maps(n, transform):
    n_axes = len(transform)
    centered = [tuple(a - sum(row) / n for a in row) for row in transform]
    return tuple(tuple(-(centered[i][a] * centered[j][b] +
                         centered[i][b] * centered[j][a]) / 2 for a, b in edges(n))
                 for i in range(n_axes) for j in range(n_axes))


def _upper_inertia(matrix, upper):
    work = [[a - (upper if i == j else 0) for j, a in enumerate(row)]
            for i, row in enumerate(matrix)]
    positive = 0
    for k, row in enumerate(work):
        pivot = row[k]
        if not pivot:
            raise ValueError("zero pivot in spectral cut evidence")
        positive += pivot > 0
        for i in range(k + 1, len(work)):
            scale = work[i][k] / pivot
            for j in range(i, len(work)):
                work[i][j] -= scale * work[j][k]
                work[j][i] = work[i][j]
    return positive


def exact_rank_row(model, cut):
    n, d = model.instance.n, model.instance.d
    size = d + 1
    transform = tuple(tuple(F(x) for x in row) for row in cut["transform"])
    if len(transform) != size or any(len(row) != n for row in transform):
        raise ValueError("invalid rank compression")
    for row in transform:
        for a in row:
            assert_dyadic(a)
    maps = _compression_maps(n, transform)
    m = len(model.box)
    s, W = model.variables["s"], model.variables["W"]
    trace = [sum(maps[i*(size+1)][e] for i in range(size)) for e in range(m)]
    if cut["kind"] == "trace":
        return _row(((W[k], (1 + (e != f)) *
                      (trace[e]*trace[f] - d*sum(row[e]*row[f] for row in maps)))
                     for (e, f), k in _lift_indices(m).items()), 0, "rank_trace")
    if cut["kind"] != "frobenius":
        raise ValueError("unknown rank cut")
    center = tuple(tuple(F(x) for x in row) for row in cut["center"])
    uppers = tuple(F(x) for x in cut["upper"])
    if (len(center) != size or any(len(row) != size for row in center) or
            any(center[i][j] != center[j][i] for i in range(size) for j in range(i)) or
            len(uppers) != d or any(a < 0 for a in uppers)):
        raise ValueError("invalid Frobenius rank cut")
    for i, upper in enumerate(uppers):
        assert_dyadic(upper)
        if _upper_inertia(center, upper) > i:
            raise ValueError("eigenvalue upper bound failed replay")
    h = tuple(a for row in center for a in row)
    for a in h:
        assert_dyadic(a)
    terms = [(s[e], 2 * sum(a * row[e] for a, row in zip(h, maps))) for e in range(m)]
    terms.extend((W[k], -(1 + (e != f)) * sum(row[e]*row[f] for row in maps))
                 for (e, f), k in _lift_indices(m).items())
    return _row(terms, sum(a*a for a in uppers), "rank_frobenius")


def spectral_cuts(model, primal, *, limit=4):
    """Propose only violated cuts; all numerical proposals have exact replay."""
    import numpy as np

    n, d = model.instance.n, model.instance.d
    if n <= d + 1 or primal is None or limit <= 0:
        return ()
    s = np.asarray([primal[i] for i in model.variables["s"]])
    gram = np.asarray(_gram_map(n), dtype=float) @ s
    eigenvalues, vectors = np.linalg.eigh(gram)
    if eigenvalues[-(d + 1)] <= 1e-4:
        return ()
    active = tuple(np.flatnonzero(eigenvalues > 1e-4))
    candidates = []
    for indices in combinations(active, d + 1):
        directions = vectors[:, indices].T
        directions /= np.sqrt(eigenvalues[list(indices)])[:, None]
        transform = [[str(F(round(float(a) * 2**12), 2**12)) for a in row]
                     for row in directions]
        directions = np.array([[float(F(a)) for a in row] for row in transform])
        compressed = directions @ gram @ directions.T
        # A scalar center is especially effective in nearly isotropic compressions.
        center_value = F(round(float(np.trace(compressed)/(d+1)) * 2**16), 2**16)
        centers = [np.eye(d + 1) * float(center_value), compressed]
        proposals = [{"kind": "trace", "transform": transform}]
        for center in centers:
            center = np.rint((center + center.T) * 2**15).astype("int64")
            eigen = np.linalg.eigvalsh(center / 2**16)[::-1]
            proposals.append({
                "kind": "frobenius", "transform": transform,
                "center": [[str(F(int(a), 2**16)) for a in row] for row in center],
                "upper": [str(F(max(1, int(np.ceil(a * 2**22)) + 4), 2**22)) for a in eigen[:d]],
            })
        for cut in proposals:
            try:
                row = exact_rank_row(model, cut)
            except ValueError:
                continue
            violation = sum(float(c) * primal[i] for i, c in row.terms.items()) - float(row.rhs)
            if violation > 1e-7:
                candidates.append((violation, cut))
    return tuple(cut for _, cut in sorted(candidates, key=lambda item: -item[0])[:limit])


def factorize(triangle, size):
    """Convert a Clarabel svec dual into 44-bit fixed-point PSD factors."""
    import numpy as np

    matrix = np.zeros((size, size))
    for z, (i, j) in zip(triangle, _clarabel_indices(size), strict=True):
        matrix[i, j] = matrix[j, i] = z if i == j else z / np.sqrt(2.)
    eigenvalues, vectors = np.linalg.eigh(matrix)
    return tuple(tuple(int(round(a * UNIT)) for a in vectors[:, i] * np.sqrt(value))
                 for i, value in enumerate(eigenvalues) if value > 0)


def exact_psd_rows(model, factors):
    if len(factors) != len(model.psd_cones):
        raise ValueError("wrong number of PSD dual factors")
    for cone, block in zip(model.psd_cones, factors):
        if any(len(v) != cone.size or any(type(a) is not int for a in v) for v in block):
            raise ValueError("invalid integer PSD factor")
        terms = defaultdict(F)
        constant = F(0)
        for row, (i, j) in zip(cone.entries, combinations_with_replacement(range(cone.size), 2)):
            coefficient = F((1 + (i != j)) * sum(v[i] * v[j] for v in block), UNIT**2)
            if coefficient:
                constant += coefficient * row.rhs
                for k, a in row.terms.items():
                    terms[k] -= coefficient * a
        yield ExactRow(terms, constant, "psd_dual")


def _shared_objective(model, objective):
    cols = _interval_box(model)
    if any(i not in cols for i in objective):
        raise ValueError("objective column outside model")
    if any(len({objective.get(i, 0) for i in orbit}) > 1 for orbit in model.orbits):
        raise ValueError("objective must be invariant under model orbit averaging")


def certificate_bound(model, certificate, objective=None, constant=0):
    """Bound the Lagrangian over the finite physical variable ranges."""
    if type(certificate["farkas"]) is not bool:
        raise ValueError("invalid dual mode")
    objective = energy_objective(model) if objective is None else objective
    _shared_objective(model, objective)
    if certificate["farkas"]:
        objective, constant = {}, 0
    residual = defaultdict(F, {i: F(c) for i, c in objective.items()})
    lower = F(constant)

    def apply(row, weight):
        nonlocal lower
        lower -= weight * row.rhs
        for j, a in row.terms.items():
            residual[j] += weight * a

    for key, collection in (("linear", model.inequalities), ("equality", model.equalities)):
        seen = set()
        for i, weight in certificate[key]:
            if (type(i) is not int or not 0 <= i < len(collection) or i in seen or
                    type(weight) is not int or (key == "linear" and weight < 0)):
                raise ValueError("invalid dual weight or row index")
            seen.add(i)
            apply(collection[i], F(weight, UNIT))
    for row in exact_psd_rows(model, certificate["factors"]):
        apply(row, F(1))
    # The equalities used in the numerical solve also allow eliminating
    # cancellation residuals on coincident orbit coordinates.
    for orbit in model.orbits:
        for i in orbit[1:]:
            residual[orbit[0]] += residual.pop(i, 0)
    bounds = _interval_box(model)
    return lower + sum(a * bounds[i][a < 0] for i, a in residual.items() if a)


def replay_certificate(model, certificate, objective=None, constant=0):
    assert_no_clarabel()
    check_support(model)
    lower = certificate_bound(model, certificate, objective, constant)
    if certificate["farkas"] and lower <= 0:
        raise ValueError("Farkas contradiction is not strict")
    assert_no_clarabel()
    return lower


def _clarabel_indices(size):
    return tuple((i, j) for j in range(size) for i in range(j + 1))


@dataclass(frozen=True, slots=True)
class SolveResult:
    status: str
    primal: tuple[float, ...] | None
    certificate: dict | None
    lower: F | None
    solve_seconds: float


def solve(model, *, objective=None, constant=0, seconds=8, precision=1e-8, ceiling=None, certify_above=None):
    """Recover an exact bound, optionally screening closure-only proposals.

    Never set certify_above when a dual is needed for propagation. A screened
    result has neither a certificate nor a bound and cannot close a cell.
    """
    import clarabel
    import numpy as np
    from scipy.sparse import csc_matrix, coo_matrix

    objective = energy_objective(model) if objective is None else dict(objective)
    _shared_objective(model, objective)
    eq_model = tuple((i, row) for i, row in enumerate(model.equalities) if row.tag != "orbit_average")
    bounds = _interval_box(model)
    representatives = {i: i for i in bounds}
    for orbit in model.orbits:
        for i in orbit[1:]:
            representatives[i] = orbit[0]
    active = sorted(set(representatives.values()))
    col = {i: j for j, i in enumerate(active)}
    compressed = {i: col[r] for i, r in representatives.items()}
    ii, jj, values, rhs, scales = [], [], [], [], []

    def append(row, *, psd_scale=None):
        if psd_scale is None:
            scale = 1. / max(1., abs(float(row.rhs)), *(abs(float(a)) for a in row.terms.values()))
            sign = 1
        else:
            scale, sign = psd_scale, -1
        offset = len(rhs)
        for i, a in row.terms.items():
            ii.append(offset)
            jj.append(compressed[i])
            values.append(sign * float(a) * scale)
        rhs.append(float(row.rhs) * scale)
        scales.append(scale)

    cones = []
    if eq_model:
        cones.append(clarabel.ZeroConeT(len(eq_model)))
    for _, row in eq_model:
        append(row)
    for row in model.inequalities:
        append(row)
    # The ceiling is used only for feasibility; record its multiplier as a
    # separate objective rescaling when recovering a dual.
    if ceiling is not None:
        append(ExactRow(objective, F(ceiling)-F(constant), "objective_ceiling"))
    for i in active:
        lo, hi = bounds[i]
        append(_affine(((i, 1),), hi))
        append(_affine(((i, -1),), -lo))
    cones.append(clarabel.NonnegativeConeT(len(rhs) - len(eq_model)))
    offset = len(rhs)
    for cone in model.psd_cones:
        rows = dict(zip(combinations_with_replacement(range(cone.size), 2), cone.entries))
        for i, j in _clarabel_indices(cone.size):
            append(rows[i, j], psd_scale=1. if i == j else np.sqrt(2.))
        cones.append(clarabel.PSDTriangleConeT(cone.size))
    A = coo_matrix((values, (ii, jj)), shape=(len(rhs), len(active))).tocsc()
    cost = np.zeros(len(active))
    for i, a in objective.items():
        cost[compressed[i]] += float(a)
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_threads = 1
    settings.time_limit = seconds
    settings.tol_feas = settings.tol_gap_abs = settings.tol_gap_rel = precision
    settings.chordal_decomposition_enable = False
    engine = clarabel.DefaultSolver(csc_matrix((len(active), len(active))), cost, A,
                                    np.asarray(rhs), cones, settings)
    result = engine.solve()
    status = str(result.status)
    phase = status in ("PrimalInfeasible", "AlmostPrimalInfeasible")
    certificate = None
    lower = None
    if all(isfinite(a) for a in result.z):
        eq, linear = len(eq_model), len(model.inequalities)
        multiplier = (max(0., result.z[eq + linear] * scales[eq + linear])
                      if ceiling is not None else 0.)
        divisor = multiplier + (0 if phase else 1)
        farkas = phase and not divisor
        divisor = divisor or 1.
        if (certify_above is not None and not phase and status in ("Solved", "AlmostSolved")
                and isfinite(result.obj_val_dual) and isfinite(multiplier)):
            # Remove the objective ceiling's multiplier exactly as in recovery.
            dual = F(result.obj_val_dual) + F(constant)
            if ceiling is not None:
                dual = (dual + F(multiplier)*F(ceiling))/(1 + F(multiplier))
            if dual < F(certify_above) - F(1, 2):
                primal = (tuple(float(result.x[compressed[i]]) for i in sorted(bounds))
                          if all(isfinite(a) for a in result.x) else None)
                return SolveResult(status, primal, None, None, result.solve_time)
        data = {"farkas": farkas, "linear": [], "equality": [], "factors": []}
        for pos, (i, _) in enumerate(eq_model):
            weight = round(UNIT * result.z[pos] * scales[pos] / divisor)
            if weight:
                data["equality"].append((i, weight))
        for i in range(linear):
            weight = round(UNIT * result.z[eq+i] * scales[eq+i] / divisor)
            if weight > 0:
                data["linear"].append((i, weight))
        for cone in model.psd_cones:
            count = cone.size * (cone.size + 1) // 2
            data["factors"].append(factorize(np.asarray(result.z[offset:offset+count]) / divisor,
                                              cone.size))
            offset += count
        exact = certificate_bound(model, data, objective, constant)
        if not farkas or exact > 0:
            certificate, lower = data, exact
    primal = (tuple(float(result.x[compressed[i]]) for i in sorted(bounds))
              if not phase and all(isfinite(a) for a in result.x) else None)
    return SolveResult(status, primal, certificate, lower, result.solve_time)


def curved_force_rows(model: BoxModelSpec, reference_distances: tuple[F, ...]):
    """Enclose each projected force equation by Taylor and product intervals."""
    if len(reference_distances) != len(model.box) or not model.instance.is_stationary:
        raise ValueError("force rows require one reference squared distance per edge and stationarity")
    if "gamma" not in model.variables:
        raise ValueError("build with force_rows=True before projecting forces")
    potential = potential_for(model.instance)
    from .interval160 import taylor_quadratic_bounds

    def gamma_derivatives(q):
        r = q.sqrt()
        if isinstance(potential, LJSpec):
            return (8*q.inverse_power(5)-14*q.inverse_power(8),
                    112*q.inverse_power(9)-40*q.inverse_power(6))
        u = potential.u_interval(q)
        w = u.square()
        h = w-u
        dh = potential.rho*(u-2*w)
        d2h = potential.rho**2*(4*w-u)
        return ((dh*r.inverse_power(2)-h*r.inverse_power(3)).half(),
                (d2h*r.inverse_power(3)-3*dh*r.inverse_power(4)+3*h*r.inverse_power(5)).half().half())

    from .potentials import ScalarEnvelope

    rows = []
    for e, (lo, hi) in enumerate(model.box):
        pivot = min(hi, max(lo, F(reference_distances[e])))
        result = taylor_quadratic_bounds(potential.gamma_interval, lambda q: gamma_derivatives(q)[0],
                                         lambda q: gamma_derivatives(q)[1], lo, hi, pivot)
        for sense in ("lower", "upper"):
            rows.append(exact_row(model, e, ScalarEnvelope("gamma", "q", sense, getattr(result, sense))))
    return tuple(rows)


def _force_model(model, reference_distances):
    # Localization objectives need full coordinates because the reference
    # shape and the particular order representative need not be invariant.
    if model.orbits or "gamma" not in model.variables:
        geometry = make_model(model.instance, model.weak_mask, model.box,
                              is_stationary=model.instance.is_stationary, sdp=bool(model.psd_cones),
                              symmetry=False, order=model.order, order_rlt=True, force_rows=True)
        model = replace(geometry, inequalities=geometry.inequalities + tuple(
            row for row in model.inequalities if row.tag.startswith("rank_")))
    return replace(model, inequalities=model.inequalities + curved_force_rows(model, reference_distances))


def distance_model(model: BoxModelSpec, reference_distances: tuple[F, ...]):
    """Minimize the negative squared q-distance from a reference."""
    model = _force_model(model, reference_distances)
    s, W = model.variables["s"], model.variables["W"]
    w = _lift_indices(len(s))
    coefficients = {i: 2*F(q) for i, q in zip(s, reference_distances)}
    coefficients.update((W[w[i, i]], F(-1)) for i in range(len(s)))
    return model, coefficients, -sum(F(q)**2 for q in reference_distances)


def energy_model(model: BoxModelSpec, reference_distances: tuple[F, ...]):
    model = _force_model(model, reference_distances)
    return model, energy_objective(model), F(0)


def gram_model(model: BoxModelSpec, reference):
    """Minimize the negative squared Frobenius deviation from the reference Gram."""
    n, d = model.instance.n, model.instance.d
    if len(reference) != n or any(len(row) != d for row in reference):
        raise ValueError("reference coordinates do not match instance")
    means = tuple(sum(F(row[j]) for row in reference)/n for j in range(d))
    centered = [tuple(F(a)-b for a, b in zip(row, means)) for row in reference]
    h = [sum(a*b for a,b in zip(row, other)) for row in centered for other in centered]
    q = tuple(sum((F(a)-F(b))**2 for a,b in zip(reference[i], reference[j])) for i,j in edges(n))
    model = _force_model(model, q)
    maps = [row for grid in _gram_map(n) for row in grid]
    m = len(q)
    s, W = model.variables["s"], model.variables["W"]
    coefficients = {s[e]: 2*sum(a*row[e] for a,row in zip(h,maps)) for e in range(m)}
    coefficients.update((W[k], -(1+(e!=f))*sum(row[e]*row[f] for row in maps))
                        for (e,f), k in _lift_indices(m).items())
    return model, coefficients, -sum(a*a for a in h)
