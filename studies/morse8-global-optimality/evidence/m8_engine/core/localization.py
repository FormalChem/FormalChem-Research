"""Exact gauge, rigidity, and candidate-graph certificates.

Search may use an SDP solver to propose receipts. Replay reconstructs each
objective from the trusted root model and checks the receipts independently.
"""

from collections import Counter
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
import gzip
from itertools import combinations, product
import json
from typing import Callable, Mapping

from .interval160 import BITS, Interval, Jet
from .potentials import LJSpec, MorseSpec, PotentialSpec
from .schema import (
    Box, BoxModelSpec, CertArchiveSpec, CertNode, Coordinates, ForceRowInterface,
    LocalizationSummary, ModelObjective, Order, RigidityCertificate,
    assert_dyadic, assert_no_clarabel,
)

UNIT = 1 << BITS
ZERO = Interval(0, 0)
ONE = Interval(UNIT, UNIT)
SQRT2 = (2 * ONE).sqrt()
SLICES = 32


def _require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=8)
def _edges(n):
    return tuple(combinations(range(n), 2))


def _transpose(matrix):
    return tuple(zip(*matrix, strict=True))


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _matmul(a, b):
    columns = _transpose(b)
    return [[_dot(row, col) for col in columns] for row in a]


def _contains(outer, inner, *, strict=False):
    if strict:
        return all(a.lo < b.lo and b.hi < a.hi for a, b in zip(outer, inner, strict=True))
    return all(a.lo <= b.lo and b.hi <= a.hi for a, b in zip(outer, inner, strict=True))


def _interval(value):
    if isinstance(value, Interval):
        _require(value.bits == BITS, "a 160-bit interval is required")
        return value
    if isinstance(value, (tuple, list)):
        return Interval.rational(*value)
    return Interval.rational(value)


def _q(points):
    return tuple(sum((a - b).square() for a, b in zip(points[i], points[j], strict=True))
                 for i, j in _edges(len(points)))


def _exact_q(points):
    return tuple(sum((a - b)**2 for a, b in zip(points[i], points[j], strict=True))
                 for i, j in _edges(len(points)))


def _potential_key(potential):
    if isinstance(potential, LJSpec):
        return "lj", None
    if isinstance(potential, MorseSpec):
        return "morse", str(potential.rho)
    raise ValueError("unsupported potential")


@dataclass(frozen=True, slots=True)
class Gauge:
    d: int
    n: int
    anchor: int
    reflection: int = 1

    def __post_init__(self):
        _require(self.d in (2, 3) and self.d <= self.anchor < self.n
                 and self.reflection in (-1, 1), "invalid gauge anchors or reflection")

    @property
    def dimension(self):
        return self.d * self.n - self.d * (self.d + 1) // 2

    @property
    def active(self):
        return _active(self.d, self.n)

    def points(self, active):
        values = iter(active)
        points = tuple(tuple(next(values) if a < i else ZERO for a in range(self.d))
                       for i in range(self.n))
        _require(next(values, None) is None, "incorrect gauge dimension")
        return points


@lru_cache(maxsize=16)
def _active(d, n):
    return tuple((i, a) for i in range(1, n) for a in range(min(i, d)))


def gauge_coordinates(q, gauge: Gauge):
    """Recover active coordinates from squared distances, with a fixed reflection."""
    if not any(isinstance(v, Jet) for v in q):
        q = tuple(map(_interval, q))
    edges = dict(zip(_edges(gauge.n), q, strict=True))

    def distance(i, j):
        return edges[min(i, j), max(i, j)]

    axes = (*range(1, gauge.d), gauge.anchor)
    coordinates = [[] for _ in range(gauge.n)]
    for a, anchor in enumerate(axes):
        radial = distance(0, anchor)
        anchor_prefix = tuple(coordinates[anchor])
        for value in anchor_prefix:
            radial = radial - value.square()
        pivot = radial.sqrt()
        if a == gauge.d - 1:
            pivot = pivot.scale(gauge.reflection)
        inverse = pivot.reciprocal()
        for i in range(a + 1, gauge.n):
            value = pivot
            if i != anchor:
                inner = (distance(0, i) + distance(0, anchor) - distance(i, anchor)).half()
                for x, y in zip(coordinates[i], anchor_prefix, strict=True):
                    inner = inner - x * y
                value = inner * inverse
            coordinates[i].append(value)
    return tuple(coordinates[i][a] for i, a in gauge.active)


def chart_enclosure(q, gauge: Gauge, *, reference=None, squared_radius=None):
    """Intersect the direct chart with its interval mean-value enclosure."""
    q = tuple(map(_interval, q))
    direct = gauge_coordinates(q, gauge)
    center = tuple(v.midpoint() for v in q) if reference is None else tuple(map(_interval, reference))
    hull = tuple(Interval(min(v.lo, c.lo), max(v.hi, c.hi))
                 for v, c in zip(q, center, strict=True))
    try:
        jets = gauge_coordinates(tuple(Jet(v, {e: ONE}) for e, v in enumerate(hull)), gauge)
        origins = gauge_coordinates(center, gauge)
    except ValueError:
        return direct
    result = []
    for coordinate, origin, jet in zip(direct, origins, jets, strict=True):
        deviation = sum((slope * (q[e] - center[e]) for e, slope in jet.derivatives.items()), ZERO)
        if squared_radius is not None:
            _require(reference is not None and squared_radius >= 0, "invalid chart distance ball")
            derivative_sq = F(sum(v.magnitude()**2 for v in jet.derivatives.values()), UNIT**2)
            limit = Interval.rational(squared_radius * derivative_sq).sqrt().hi
            deviation = Interval(max(deviation.lo, -limit), min(deviation.hi, limit))
        enclosure = origin + deviation
        result.append(Interval(max(coordinate.lo, enclosure.lo), min(coordinate.hi, enclosure.hi)))
    return tuple(result)


def _coordinates(points) -> Coordinates:
    points = tuple(tuple(map(F, point)) for point in points)
    _require(bool(points), "empty configuration")
    d = len(points[0])
    _require(d in (2, 3) and len(points) >= d + 1 and all(len(p) == d for p in points),
             "coordinates do not span a supported gauge dimension")
    return points


def _energy(points, potential):
    return sum((potential.energy_interval(q) for q in _q(points)), ZERO)


def certify_witness(points, potential: PotentialSpec, upper: F) -> Interval:
    """Certify that the input rational configuration has energy strictly below upper."""
    rounded = tuple(tuple(map(_interval, point)) for point in _coordinates(points))
    energy = _energy(rounded, potential)
    _require(energy.bounds()[1] < F(upper), "witness energy is not below the threshold")
    return energy


@lru_cache(maxsize=16)
def _pair_slots(d, n):
    active = {slot: k for k, slot in enumerate(_active(d, n))}
    return tuple(tuple(tuple((active[v, a], sign) for v, sign in ((i, 1), (j, -1))
                             if (v, a) in active)
                       for a in range(d)) for i, j in _edges(n))


def _pair_data(box, gauge):
    points = gauge.points(box)
    return ((tuple(a - b for a, b in zip(points[i], points[j], strict=True)), slots)
            for (i, j), slots in zip(_edges(gauge.n), _pair_slots(gauge.d, gauge.n), strict=True))


def _gradient_hessian(box, gauge, potential):
    m = gauge.dimension
    gradient = [ZERO] * m
    hessian = [[ZERO] * m for _ in range(m)]
    for delta, slots in _pair_data(box, gauge):
        squares = [x.square() for x in delta]
        a, _, b = potential.radial_hessian_intervals(sum(squares))
        for k, left in enumerate(slots):
            for i, sign in left:
                gradient[i] += (a * delta[k]).scale(sign)
            for l, right in enumerate(slots):
                entry = a + b * squares[k] if k == l else b * delta[k] * delta[l]
                for i, sign in left:
                    for j, other_sign in right:
                        hessian[i][j] += entry.scale(sign * other_sign)
    return gradient, hessian


def _propose_p(hessian):
    """Use Decimal Cholesky only to propose a dyadic inverse factor."""
    d = len(hessian)
    with localcontext() as ctx:
        ctx.prec = 65
        mid = [[Decimal(x.lo + x.hi) / (2 * UNIT) for x in row] for row in hessian]
        lower = [[Decimal(0)] * d for _ in range(d)]
        for i in range(d):
            for j in range(i + 1):
                value = mid[i][j] - sum(lower[i][k] * lower[j][k] for k in range(j))
                lower[i][j] = value.sqrt() if i == j else value / lower[j][j]
        upper = _transpose(lower)
        inverse = [[Decimal(0)] * d for _ in range(d)]
        for j in range(d):
            for i in range(j, -1, -1):
                residual = Decimal(i == j) - sum(upper[i][k] * inverse[k][j] for k in range(i + 1, j + 1))
                inverse[i][j] = residual / upper[i][i]
        scale = 1 << 64
        return tuple(tuple(F(round(x * scale), scale) for x in row) for row in inverse)


def _checked_p(raw, dimension):
    p = tuple(tuple(map(F, row)) for row in raw)
    _require(len(p) == dimension and all(len(row) == dimension for row in p)
             and all(row[i] > 0 and all(x == 0 for x in row[:i]) for i, row in enumerate(p)),
             "invalid triangular preconditioner")
    return p


def _interval_matrix(rows):
    return tuple(tuple(map(Interval.rational, row)) for row in rows)


def _newton_preconditioner(p):
    return _interval_matrix(tuple(tuple(sum(x * y for x, y in zip(a, b, strict=True))
                                        for b in p) for a in p))


def _bisect_interval(value):
    middle = value.midpoint().lo
    return Interval(value.lo, middle), Interval(middle, value.hi)


def _preconditioned_hessian(box, gauge, potential, y):
    """Enclose YH pairwise, with up to 2**d Cartesian subboxes per pair."""
    hessian = [[ZERO] * gauge.dimension for _ in y]
    for delta, slots in _pair_data(box, gauge):
        projected = tuple(tuple(sum((row[j].scale(sign) for j, sign in axis), ZERO)
                                for axis in slots) for row in y)
        pieces = tuple(_bisect_interval(v) if v.hi - v.lo > UNIT // 2048 else (v,) for v in delta)
        lower = upper = None
        for sub in product(*pieces):
            a, _, b = potential.radial_hessian_intervals(sum(x.square() for x in sub))
            inner = [b * _dot(row, sub) for row in projected]
            entries = [[a * wk + scalar * dk for wk, dk in zip(row, sub, strict=True)]
                       for row, scalar in zip(projected, inner, strict=True)]
            if lower is None:
                lower = [[v.lo for v in row] for row in entries]
                upper = [[v.hi for v in row] for row in entries]
            else:
                for i, row in enumerate(entries):
                    for k, v in enumerate(row):
                        lower[i][k] = min(lower[i][k], v.lo)
                        upper[i][k] = max(upper[i][k], v.hi)
        for i in range(len(y)):
            for k, axis in enumerate(slots):
                enclosure = Interval(lower[i][k], upper[i][k])
                for j, sign in axis:
                    hessian[i][j] += enclosure.scale(sign)
    return hessian


def _newton_image(box, center, gauge, potential, y, *, pairwise):
    gradient, center_hessian = _gradient_hessian(center, gauge, potential)
    if pairwise:
        yh = _preconditioned_hessian(box, gauge, potential, y)
    else:
        _, hessian = _gradient_hessian(box, gauge, potential) if box != center else (gradient, center_hessian)
        yh = _matmul(y, hessian)
    defect = [[(ONE if i == j else ZERO) - v for j, v in enumerate(row)]
              for i, row in enumerate(yh)]
    correction = [_dot(row, gradient) for row in y]
    delta = tuple(v - c for v, c in zip(box, center, strict=True))
    image = tuple(c - g + _dot(row, delta)
                  for c, g, row in zip(center, correction, defect, strict=True))
    return image, F(max(sum(v.magnitude() for v in row) for row in defect), UNIT)


def _verify_gauge_box(box, gauge):
    values = dict(zip(gauge.active, box, strict=True))
    _require(all(values[i, i - 1].lo > 0 for i in range(1, gauge.d))
             and values[gauge.anchor, gauge.d - 1].scale(gauge.reflection).lo > 0,
             "degenerate gauge or reflection box")


def _krawczyk(gauge, potential, upper, center, radius, raw_p):
    _require(len(center) == gauge.dimension and all(v.lo == v.hi for v in center),
             "Krawczyk center must be a 160-bit dyadic point")
    width = Interval.rational(radius)
    _require(width.lo == width.hi and width.lo > 0, "invalid Krawczyk radius")
    target = tuple(Interval(v.lo - width.lo, v.hi + width.hi) for v in center)
    _verify_gauge_box(target, gauge)
    p = _checked_p(raw_p, gauge.dimension)
    y = _newton_preconditioner(p)
    image, norm = _newton_image(target, center, gauge, potential, y, pairwise=True)
    _require(norm < 1 and _contains(target, image, strict=True), "Krawczyk contraction failed")
    # A reduced stationary point is stationary in the full Cartesian space:
    # translations and infinitesimal rotations are annihilated by the gradient,
    # and positive gauge pivots make those directions complementary to the chart.
    critical = image
    for _ in range(2):
        next_image, _ = _newton_image(critical, tuple(v.midpoint() for v in critical),
                                      gauge, potential, y, pairwise=False)
        critical = tuple(Interval(max(a.lo, b.lo), min(a.hi, b.hi))
                         for a, b in zip(critical, next_image, strict=True))
    energy = _energy(gauge.points(center), potential)
    critical_energy = _energy(gauge.points(critical), potential)
    _require(max(energy.hi, critical_energy.hi) < upper * UNIT,
             "gauge witness or stationary energy is not below the threshold")
    payload = {
        "bits": BITS, "d": gauge.d, "n": gauge.n, "anchor": gauge.anchor,
        "reflection": gauge.reflection, "potential": list(_potential_key(potential)),
        "threshold": str(upper), "center": [str(v.bounds()[0]) for v in center],
        "radius": str(radius), "P": [[str(v) for v in row] for row in p],
        "contraction_inf": str(norm),
        "critical_box": [[str(x) for x in v.bounds()] for v in critical],
        "witness_energy_upper": str(energy.bounds()[1]),
        "energy_upper": str(critical_energy.bounds()[1]),
    }
    return payload, target, critical, y


def certify_krawczyk(points, potential: PotentialSpec, upper: F, *,
                     anchor=None, reflection=1, radius=F(1, 1 << 18)):
    """Construct a strict Krawczyk inclusion and an enclosure of its exact root."""
    points = _coordinates(points)
    d, n = len(points[0]), len(points)
    distances = _exact_q(points)
    if anchor is None:
        gauges = (Gauge(d, n, i, reflection) for i in range(d, n))
        # The largest final pivot gives the most stable distance-to-gauge chart.
        candidates = []
        for gauge in gauges:
            try:
                chart = gauge_coordinates(distances, gauge)
            except ValueError:
                continue
            pivot = chart[gauge.active.index((gauge.anchor, d - 1))]
            candidates.append((pivot.magnitude(), gauge, chart))
        _require(bool(candidates), "no nondegenerate orientation anchor")
        _, gauge, chart = max(candidates, key=lambda entry: entry[0])
    else:
        gauge = Gauge(d, n, anchor, reflection)
        chart = gauge_coordinates(distances, gauge)
    center = tuple(v.midpoint() for v in chart)
    _, hessian = _gradient_hessian(center, gauge, potential)
    return _krawczyk(gauge, potential, F(upper), center, F(radius), _propose_p(hessian))[0]


def _replay_krawczyk(payload, potential):
    gauge = Gauge(payload["d"], payload["n"], payload["anchor"], payload["reflection"])
    receipt, target, critical, y = _krawczyk(
        gauge, potential, F(payload["threshold"]), tuple(map(_interval, map(F, payload["center"]))),
        F(payload["radius"]), payload["P"])
    _require(receipt == payload, "Krawczyk receipt differs from exact replay")
    return gauge, target, critical, y


def verify_krawczyk(payload, potential: PotentialSpec):
    assert_no_clarabel()
    _replay_krawczyk(payload, potential)
    return payload


def _bridge(box, gauge, potential, target, y, steps=6):
    try:
        chart = chart_enclosure(box, gauge)
        for step in range(steps + 1):
            if _contains(target, chart):
                return "krawczyk"
            if step == steps:
                break
            image, _ = _newton_image(chart, tuple(v.midpoint() for v in chart), gauge,
                                     potential, y, pairwise=True)
            endpoints = [(max(a.lo, b.lo), min(a.hi, b.hi)) for a, b in zip(chart, image, strict=True)]
            if any(lo > hi for lo, hi in endpoints):
                return "excluded_distance"
            chart = tuple(Interval(lo, hi) for lo, hi in endpoints)
    except ValueError:
        # A wide distance box may hit a singular chart or include collisions.
        return None
    return None


def lower_gram(matrix):
    """Certify a 2-by-2 or 3-by-3 Gram matrix by interval LDL pivots."""
    n = len(matrix)
    _require(n in (2, 3) and all(len(row) == n for row in matrix), "invalid Gram shape")
    l = [[ZERO] * n for _ in range(n)]
    for j in range(n):
        pivot = matrix[j][j] - sum((l[j][k].square() * l[k][k] for k in range(j)), ZERO)
        if pivot.lo <= 0:
            return False
        l[j][j] = pivot
        for i in range(j + 1, n):
            residual = matrix[i][j] - sum((l[i][k] * l[j][k] * l[k][k] for k in range(j)), ZERO)
            l[i][j] = residual / pivot
    return True


def _cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def inverse3(matrix):
    a, b, c = matrix
    cofactors = (_cross(b, c), _cross(c, a), _cross(a, b))
    det = _dot(a, cofactors[0])
    return [[v / det for v in row] for row in _transpose(cofactors)]


def _center(points):
    mean = tuple(sum(col) * F(1, len(points)) for col in _transpose(points))
    return tuple(tuple(a - b for a, b in zip(row, mean, strict=True)) for row in points)


def _slice_geometry(gauge, points):
    zero, one = (ZERO, ONE) if isinstance(points[0][0], Interval) else (F(0), F(1))
    centered = _center(points)
    gram = _matmul(_transpose(centered), centered)
    if gauge.d == 2:
        rotations = [tuple(v for x, y in centered for v in (-y, x))]
        rotation_gram = _matmul(rotations, _transpose(rotations))
        inverse = [[one / rotation_gram[0][0]]]
    else:
        axes = [[one if i == j else zero for i in range(3)] for j in range(3)]
        rotations = [tuple(v for row in centered for v in _cross(axis, row)) for axis in axes]
        inverse = inverse3(_matmul(rotations, _transpose(rotations)))
    # Center the coordinate gauge columns, then project off rotations at the
    # unknown exact root. The gauge is complementary to the rigid motions,
    # so its projected columns are a basis of the Procrustes slice.
    gauge_basis = tuple(tuple(one * (F(int((j, b) == (i, a))) - F(int(b == a), gauge.n))
                              for i, a in gauge.active)
                        for j in range(gauge.n) for b in range(gauge.d))
    correction = _matmul(_transpose(rotations), _matmul(inverse, _matmul(rotations, gauge_basis)))
    basis = [[a - b for a, b in zip(row, corr, strict=True)]
             for row, corr in zip(gauge_basis, correction, strict=True)]
    return gram, basis


def _lambda_lower(gram, given=None):
    def positive_at(value):
        return lower_gram(tuple(tuple(v - value if i == j else v for j, v in enumerate(row))
                                for i, row in enumerate(gram)))

    if given is not None:
        _require(given > 0 and positive_at(given), "invalid Gram eigenvalue lower bound")
        return given
    scale = 1 << 24
    lo, hi = 0, min(row[i].lo for i, row in enumerate(gram)) * scale // UNIT + 1
    while hi - lo > 1:
        middle = (lo + hi) // 2
        if positive_at(F(middle, scale)):
            lo = middle
        else:
            hi = middle
    _require(lo > 0, "could not certify a positive Gram eigenvalue bound")
    return F(lo, scale)


def _integrated_weights(points, potential, radius, theta_scale):
    radii = [SQRT2 * Interval.rational(radius * F(i, SLICES)) for i in range(1, SLICES + 1)]
    theta = [Interval.rational(radius * theta_scale * F(i, SLICES)) for i in range(1, SLICES + 1)]
    _require(0 < theta[0].lo and theta[-1].hi < UNIT, "invalid direction-mode Young factors")
    weights = [Interval.rational(F(2 * (SLICES - i) + 1, 2 * SLICES**2))
               for i in range(1, SLICES + 1)]
    inverse_theta = [t.reciprocal() for t in theta]
    pairs = []
    minimum = None
    for i, j in _edges(len(points)):
        delta = tuple(a - b for a, b in zip(points[i], points[j], strict=True))
        q = sum(x.square() for x in delta)
        distance = q.sqrt()
        inverse_q = q.reciprocal()
        diagonal = along = ZERO
        for weight, pair_radius, factor, inv_factor in zip(weights, radii, theta, inverse_theta, strict=True):
            low = distance.lo - pair_radius.hi
            _require(low > 0, "rigidity ball may contain a collision")
            square = Interval(low, distance.hi + pair_radius.hi).square()
            minimum = square.lo if minimum is None else min(minimum, square.lo)
            a, longitudinal, _ = potential.radial_hessian_intervals(square)
            gap = Interval(longitudinal.lo - a.lo, longitudinal.lo - a.lo)
            sin_sq = pair_radius.square() * inverse_q
            sign = 1 if gap.lo >= 0 else -1
            # Young bounds on the direction projector, using the tangent cone
            # about the original edge and sin²(angle) <= (sqrt(2) R)^2 / q.
            loss = gap.scale(sign) * (inv_factor - sign) * sin_sq
            cosine = ONE - sin_sq if sign > 0 else ONE
            diagonal += weight * (Interval(a.lo, a.lo) - loss)
            along += weight * (gap * (ONE - factor.scale(sign)) * cosine + loss) * inverse_q
        pairs.append((i, j, delta, diagonal, along))
    return pairs, F(minimum, UNIT)


def _integrated_hessian(pairs, basis, d):
    m = len(basis[0])
    hessian = [[ZERO] * m for _ in range(m)]
    for i, j, delta, diagonal, along in pairs:
        rows = tuple(tuple(a - b for a, b in zip(basis[i*d+k], basis[j*d+k], strict=True))
                     for k in range(d))
        vectors = _transpose(rows)
        projected = [_dot(v, delta) for v in vectors]
        for k, v in enumerate(vectors):
            for l in range(k + 1):
                hessian[k][l] += diagonal * _dot(v, vectors[l]) + along * (projected[k] * projected[l])
    for k in range(m):
        for l in range(k):
            hessian[l][k] = hessian[k][l]
    return hessian


def _margin(matrix):
    return F(min(row[i].lo - sum(x.magnitude() for j, x in enumerate(row) if j != i)
                 for i, row in enumerate(matrix)), UNIT)


def _rigidity(local, potential, replay, *, saved=None, radius=None, theta_scale=F(5)):
    gauge, _, critical, _ = replay
    points = gauge.points(critical)
    gram, basis = _slice_geometry(gauge, points)
    lam = _lambda_lower(gram, F(saved["lambda_0"]) if saved is not None else None)
    center = _center(tuple(tuple(v.bounds()[0] for v in row)
                           for row in gauge.points(tuple(_interval(F(x)) for x in local["center"]))))
    references = _exact_q(center)
    ref_error = sum(((q - ref).square() for q, ref in zip(_q(points), references, strict=True)), ZERO).bounds()[1]
    if saved is not None:
        radius, theta_scale = F(saved["R_max"]), F(saved["theta_scale"])
        p = _checked_p(saved["P"], gauge.dimension)
        weights, minimum = _integrated_weights(points, potential, radius, theta_scale)
        projected = _matmul(basis, _interval_matrix(p))
        margin = _margin(_integrated_hessian(weights, projected, gauge.d))
    else:
        candidates = (F(radius),) if radius is not None else (F(1, 1 << k) for k in range(5, 17))
        for radius in candidates:
            try:
                weights, minimum = _integrated_weights(points, potential, radius, theta_scale)
                p = _propose_p(_integrated_hessian(weights, basis, gauge.d))
                projected = _matmul(basis, _interval_matrix(p))
                margin = _margin(_integrated_hessian(weights, projected, gauge.d))
                if margin > 0:
                    break
            except (ValueError, ArithmeticError):
                continue
        else:
            raise ValueError("no certified Taylor-integral rigidity radius")
    _require(radius > 0 and margin > 0 and minimum > 0, "invalid Taylor-integral rigidity bound")
    eps = (Interval.rational(radius**4 + 2 * radius**2 * lam).sqrt() - radius**2).bounds()[0]
    _require(0 < eps < lam and eps**2 <= 2 * radius**2 * (lam - eps), "invalid Procrustes constant")
    reference_radius = Interval.rational(ref_error).sqrt()
    cutoff = Interval.rational(eps) * SQRT2 - reference_radius
    _require(cutoff.lo > 1, "reference uncertainty exhausts the rigidity radius")
    # Leave one endpoint unit for the final outward square root in replay.
    d_max = F(Interval(cutoff.lo - 1, cutoff.lo - 1).square().lo, UNIT)
    _require(d_max > 0 and (Interval.rational(d_max).sqrt() + reference_radius).hi
             <= (Interval.rational(eps) * SQRT2).lo, "invalid distance cutoff")
    basis_norm_sq = sum((v.square() for row in projected for v in row), ZERO).bounds()[1]
    coercivity = margin / basis_norm_sq
    basis_bounds = [[[str(x) for x in v.bounds()] for v in row] for row in projected]
    _, reference_basis = _slice_geometry(gauge, center)
    reference_basis = _matmul(reference_basis, p)
    slices = tuple(tuple(tuple(reference_basis[gauge.d*i + a][j] for a in range(gauge.d))
                         for i in range(gauge.n)) for j in range(gauge.dimension))
    result = {
        "bits": BITS, "slices": SLICES, "pair_bound": "direction",
        "lambda_0": str(lam), "R_max": str(radius), "epsilon_max": str(eps),
        "D_max": str(d_max), "theta_scale": str(theta_scale),
        "gershgorin_margin": str(margin), "minimum_squared_distance": str(minimum),
        "reference_error_squared": str(ref_error), "coercivity_lower": str(coercivity),
        "P": [[str(v) for v in row] for row in p],
        "slice_basis_bounds": basis_bounds, "krawczyk": local,
    }
    certificate = RigidityCertificate(center, radius, coercivity, slices, "rigidity_ball")
    return certificate, result


def certify_rigidity_ball(krawczyk, potential: PotentialSpec, *, radius=None, theta_scale=F(5)):
    """Return rational reference geometry and the exact replay payload.

    The coercivity bound is for the Taylor-integrated Hessian. The certificate
    record gives the exact slice basis at the rational reference. Replay uses
    the enclosed basis at the exact stationary point.
    """
    return _rigidity(krawczyk, potential, _replay_krawczyk(krawczyk, potential),
                     radius=radius, theta_scale=F(theta_scale))


def verify_rigidity_ball(payload, potential: PotentialSpec) -> RigidityCertificate:
    assert_no_clarabel()
    krawczyk = payload["krawczyk"]
    certificate, computed = _rigidity(krawczyk, potential, _replay_krawczyk(krawczyk, potential),
                                      saved=payload)
    _require(computed == payload, "rigidity receipt differs from exact replay")
    return certificate


@lru_cache(maxsize=16)
def _graph_actions(n, weak_mask):
    pairs = _edges(n)
    index = {pair: e for e, pair in enumerate(pairs)}
    _require(0 <= weak_mask < 1 << len(pairs), "weak mask outside graph")

    def edge(i, j):
        return index[min(i, j), max(i, j)]

    def weak(i, j):
        return (weak_mask >> edge(i, j)) & 1

    degrees = tuple(sum(weak(i, j) for j in range(n) if j != i) for i in range(n))

    def extend(prefix, unused):
        i = len(prefix)
        if not unused:
            yield tuple(edge(prefix[j], prefix[k]) for j, k in pairs)
            return
        for j in sorted(unused):
            if degrees[i] == degrees[j] and all(weak(i, k) == weak(j, p) for k, p in enumerate(prefix)):
                yield from extend((*prefix, j), unused - {j})

    return tuple(extend((), set(range(n))))


def strong_anchor_orders(n: int, weak_mask: int, anchors=()) -> Order:
    """Successively maximize anchor/strong edges, then the remaining edges.

    Each step uses the point stabilizer of the preceding pivots. Every graph
    orbit therefore meets the resulting ordered domain, including ties.
    """
    pairs = _edges(n)
    anchors = frozenset(anchors)
    _require(all(0 <= a < n for a in anchors), "anchor outside graph")
    group = _graph_actions(n, weak_mask)
    priority = sorted(range(len(pairs)),
                      key=lambda e: ((weak_mask >> e) & 1, -len(anchors.intersection(pairs[e])), e))
    order = []
    for e in priority:
        orbit = sorted({p[e] for p in group} - {e})
        order.extend((e, f) for f in orbit)
        group = tuple(p for p in group if p[e] == e)
        if len(group) == 1:
            break
    return tuple(order)


def _check_order(n, mask, order):
    group = _graph_actions(n, mask)
    offset = 0
    while offset < len(order):
        edge = order[offset][0]
        orbit = {(edge, p[edge]) for p in group if p[edge] != edge}
        end = offset + len(orbit)
        prefix = order[offset:end]
        _require(bool(orbit) and len(prefix) == len(orbit) and set(prefix) == orbit,
                 "order does not cover the current graph stabilizer orbit")
        group = tuple(p for p in group if p[edge] == edge)
        offset = end


def _ordered_actions(model, potential, replay):
    gauge, target, critical, _ = replay
    distances = _q(gauge.points(critical))
    group = _graph_actions(gauge.n, model.weak_mask)
    # Distance equality detects O(d) congruence, including reflections. First
    # eliminate permutations by disjoint intervals, then prove each remaining
    # symmetry by transporting its stationary point into the unique root box.
    symmetries = []
    for action in group:
        permuted = tuple(distances[e] for e in action)
        if any(a.hi < b.lo or b.hi < a.lo for a, b in zip(distances, permuted, strict=True)):
            continue
        _require(_contains(target, chart_enclosure(permuted, gauge)),
                 "distance symmetry is unresolved by the gauge certificate")
        symmetries.append(action)
    _require(bool(symmetries), "reference symmetry group is empty")
    for e, q in enumerate(distances):
        energy = potential.energy_interval(q)
        weak = bool(model.weak_mask >> e & 1)
        _require(energy.lo > -model.instance.tau * UNIT if weak else energy.hi < -model.instance.tau * UNIT,
                 "stationary reference weak mask is unresolved or differs from the candidate graph")
    classes = tuple(min(p[e] for p in symmetries) for e in range(len(distances)))
    seen = set()
    ordered = []
    for action in group:
        key = tuple(classes[e] for e in action)
        if key in seen:
            continue
        seen.add(key)
        order_signs = set()
        for e, f in model.order:
            a, b = action[e], action[f]
            if classes[a] == classes[b] or distances[a].lo >= distances[b].hi:
                continue
            if distances[a].hi < distances[b].lo:
                order_signs.add(-1)
                break
            order_signs.add(0)
        if -1 not in order_signs:
            _require(0 not in order_signs, "order comparison of exact representatives is unresolved")
            ordered.append(action)
    _require(bool(ordered), "no representative lies in the ordered fundamental domain")
    return tuple(ordered)


@dataclass(frozen=True, slots=True)
class _Reference:
    action: tuple[int, ...]
    inverse_action: tuple[int, ...]
    distances: tuple[F, ...]
    points: Coordinates

    def unpermute(self, box):
        return tuple(box[i] for i in self.inverse_action)


def _reference_for_action(center, action):
    pairs = _edges(len(center))
    inverse = tuple(sorted(range(len(action)), key=action.__getitem__))
    incident = [None] * len(center)
    for i in range(len(center)):
        images = [set(pairs[action[e]]) for e, edge in enumerate(pairs) if i in edge]
        incident[i], = set.intersection(*images)
    points = tuple(center[i] for i in incident)
    return _Reference(action, inverse, _exact_q(points), points)


def _clip_order(box, order):
    bounds = list(box)
    for _ in range(len(box)):
        changed = False
        for e, f in order:
            a, b = bounds[e]
            c, d = bounds[f]
            if b < c:
                return None
            if a < c or d > b:
                bounds[e], bounds[f] = (max(a, c), b), (c, min(d, b))
                changed = True
        if not changed:
            break
    return tuple(bounds)


def _box_distance_upper(box, reference):
    return sum(max((lo - q)**2, (hi - q)**2)
               for (lo, hi), q in zip(box, reference, strict=True))


def _triangle_impossible(box, n):
    radii = {e: Interval.rational(lo, hi).sqrt() for e, (lo, hi) in zip(_edges(n), box, strict=True)}
    for i, j, k in combinations(range(n), 3):
        a, b, c = (radii[i, j], radii[i, k], radii[j, k])
        if a.lo > b.hi + c.hi or b.lo > a.hi + c.hi or c.lo > a.hi + b.hi:
            return True
    return False


def _root_references(root, payload, potential):
    instance = root.instance
    _require(instance.is_stationary, "candidate graph localization requires stationarity")
    _require(_potential_key(potential) == (instance.potential_kind,
             None if instance.rho is None else str(instance.rho)), "potential does not match root model")
    _require(len(root.box) == len(_edges(instance.n)) and all(0 < lo <= hi for lo, hi in root.box),
             "invalid root distance box")
    _require(all(0 <= e < len(root.box) and 0 <= f < len(root.box) and e != f for e, f in root.order),
             "invalid order indices")
    _check_order(instance.n, root.weak_mask, root.order)
    local = payload["krawczyk"]
    _require((local["d"], local["n"], F(local["threshold"])) == (instance.d, instance.n, instance.U),
             "rigidity certificate does not match instance")
    replay = _replay_krawczyk(local, potential)
    certificate, computed = _rigidity(local, potential, replay, saved=payload)
    _require(computed == payload, "rigidity receipt differs from exact replay")
    refs = tuple(_reference_for_action(certificate.center, action)
                 for action in _ordered_actions(root, potential, replay))
    return certificate, refs, replay


def _analytic_leaf(root, box, potential, refs, replay, d_max):
    if box is None:
        return "order_infeasible", None
    if sum(potential.energy_range(lo, hi)[0] for lo, hi in box) > root.instance.U:
        return "excluded_energy", None
    if _triangle_impossible(box, root.instance.n):
        return "excluded_distance", None
    gauge, target, _, y = replay
    # Close against any ordered representative. Each was obtained by a graph
    # relabeling from the same exact stationary point.
    closest = sorted(enumerate(refs), key=lambda entry: _box_distance_upper(box, entry[1].distances))
    for i, ref in closest:
        if _box_distance_upper(box, ref.distances) <= d_max:
            return "rigidity_ball", i
    all_excluded = True
    for i, ref in closest:
        result = _bridge(ref.unpermute(box), gauge, potential, target, y)
        if result == "krawczyk":
            return result, i
        all_excluded &= result == "excluded_distance"
    if all_excluded:
        return "excluded_distance", None
    return None


def _gram_cutoff(rigidity):
    error_upper = Interval.rational(F(rigidity["reference_error_squared"]) / 2).sqrt().bounds()[1]
    remaining = F(rigidity["epsilon_max"]) - error_upper
    return remaining**2 if remaining > 0 else F(0)


# The model factory constructs the exact relaxation on the supplied support.
# Objective conventions: minimize energy, negative squared distance, or
# negative squared centered-Gram distance. The replay callback returns an exact
# lower bound or None after proving Farkas infeasibility, and raises on failure.
ModelFactory = Callable[[BoxModelSpec, Box], BoxModelSpec]
SolveHook = Callable[[str, ModelObjective], Mapping | None]
ReplayHook = Callable[[str, ModelObjective, Mapping], F | None]


def _objective(root, box, refs, kind, index, model_for_box, force_rows):
    base = model_for_box(root, box)
    _require((base.instance, base.weak_mask, base.box, base.order) ==
             (root.instance, root.weak_mask, box, root.order), "rebuilt model has wrong support")
    ref = refs[index]
    if kind == "energy":
        objective = force_rows.energy_model(base, ref.distances)
    elif kind == "distance":
        objective = force_rows.distance_model(base, ref.distances)
    elif kind == "gram":
        objective = force_rows.gram_model(base, ref.points)
    else:
        raise ValueError("unknown localization objective")
    model, terms, offset = objective
    _require((model.instance, model.weak_mask, model.box, model.order) ==
             (base.instance, base.weak_mask, base.box, base.order), "force model changed the support")
    _require(isinstance(offset, (int, F)) and all(isinstance(c, (int, F)) for c in terms.values()),
             "localization objective must have exact rational coefficients")
    return model, terms, F(offset)


def check_sdp_proposal(_kind, objective: ModelObjective, proof: Mapping) -> F | None:
    """Check a numerical search proposal in a process that may contain Clarabel."""
    from .relaxation_sdp import certificate_bound, check_support

    model, coefficients, offset = objective
    check_support(model)
    result = certificate_bound(model, proof, objective=coefficients, constant=offset)
    if proof["farkas"]:
        _require(result > 0, "Farkas contradiction is not strict")
        return None
    return result


def replay_sdp_objective(_kind, objective: ModelObjective, proof: Mapping) -> F | None:
    """Adapt the exact WP-1A dual and Farkas verifier to the localization hook."""
    assert_no_clarabel()
    from .relaxation_sdp import replay_certificate

    model, coefficients, offset = objective
    result = replay_certificate(model, proof, objective=coefficients, constant=offset)
    return None if proof["farkas"] else result


def _objective_leaf(kind, bound, upper, d_max, gram_cutoff):
    if bound is None:
        return "excluded_farkas"
    _require(isinstance(bound, F), "solver proof must replay to an exact Fraction")
    if kind == "energy":
        return "excluded_energy" if bound > upper else None
    if bound > 0:
        return "excluded_distance"
    if kind == "distance" and -bound <= d_max:
        return "rigidity_ball"
    if kind == "gram" and gram_cutoff > 0 and -bound <= gram_cutoff:
        return "gram_ball"
    return None


def _child_boxes(box, edge, cut):
    _require(type(edge) is int and 0 <= edge < len(box), "split edge outside distance box")
    assert_dyadic(cut)
    lo, hi = box[edge]
    _require(lo < cut < hi, "split cut is not interior")
    return (box[:edge] + ((lo, cut),) + box[edge+1:],
            box[:edge] + ((cut, hi),) + box[edge+1:])


def _split(box):
    for e in sorted(range(len(box)), key=lambda i: box[i][1] - box[i][0], reverse=True):
        lo, hi = box[e]
        cut = F(float((lo + hi) / 2))
        if lo < cut < hi:
            return e, cut
    raise ValueError("no interior binary64 split in open distance box")


def localize_candidate_graph(
    root: BoxModelSpec, potential: PotentialSpec, rigidity_payload,
    *, force_rows: ForceRowInterface | None = None, model_for_box: ModelFactory | None = None,
    solve: SolveHook | None = None, replay: ReplayHook | None = None, max_nodes: int = 10_000,
):
    """Build one exact-replayable tree or raise if an open leaf exceeds the budget.

    The trusted root supplies the graph and initial distance support, including
    any order chain. An optional SDP hook proposes local receipts. It must be
    paired with a rational checker and a box-model builder.
    """
    _require(max_nodes >= 1, "node limit must be positive")
    if solve is not None:
        _require(force_rows is not None and model_for_box is not None,
                 "SDP search requires a force interface and model factory")
        replay = check_sdp_proposal if replay is None else replay
    _, refs, local = _root_references(root, rigidity_payload, potential)
    d_max = F(rigidity_payload["D_max"])
    gram_cutoff = _gram_cutoff(rigidity_payload)
    next_id = 1
    pending = [(0, root.box)]
    nodes, receipts = [], {}
    while pending:
        node_id, inherited = pending.pop()
        box = _clip_order(inherited, root.order)
        analytic = _analytic_leaf(root, box, potential, refs, local, d_max)
        record = None
        if analytic is not None:
            closure, rep = analytic
            record = {"closure": closure, "representative": rep}
        elif solve is not None:
            # Try the closest representative first. Energy and positive
            # distance/Gram bounds can exclude the entire box.
            choice = min(range(len(refs)), key=lambda i: _box_distance_upper(box, refs[i].distances))
            for kind in ("distance", "energy", "gram"):
                objective = _objective(root, box, refs, kind, choice, model_for_box, force_rows)
                proof = solve(kind, objective)
                if proof is None:
                    continue
                exact = replay(kind, objective, proof)
                closure = _objective_leaf(kind, exact, root.instance.U, d_max, gram_cutoff)
                if closure is not None:
                    record = {"closure": closure, "representative": choice,
                              "objective": kind, "proof": proof,
                              "lower": None if exact is None else str(exact)}
                    break
        if record is not None:
            key = str(node_id)
            receipts[key] = record
            closure = record["closure"]
            kinds = {"excluded_energy": "dual", "excluded_farkas": "farkas",
                     "order_infeasible": "order_infeasible", "excluded_distance": "dual"}
            nodes.append(CertNode(node_id, kinds.get(closure, "localized"), certificate=key).to_json())
            continue
        _require(next_id + 2 <= max_nodes, f"localization exceeded {max_nodes} nodes at open node {node_id}")
        edge, cut = _split(box)
        left, right = _child_boxes(box, edge, cut)
        children = (next_id, next_id + 1)
        nodes.append(CertNode(node_id, "split", children, edge, cut).to_json())
        pending.extend(((children[1], right), (children[0], left)))
        next_id += 2
    archive = CertArchiveSpec("localization", 0, len(nodes))
    return {"archive": archive.to_json(), "nodes": nodes, "receipts": receipts,
            "rigidity": rigidity_payload, "reference_orbits_ordered": len(refs),
            "ordered_representatives": [list(ref.action) for ref in refs]}


def verify_localization_tree(
    root: BoxModelSpec, potential: PotentialSpec, tree,
    *, force_rows: ForceRowInterface | None = None, model_for_box: ModelFactory | None = None,
    replay: ReplayHook | None = None, audit_model: Callable[[BoxModelSpec], None] | None = None,
) -> LocalizationSummary:
    """Replay every split, order clip, leaf and exact reference against the trusted root."""
    assert_no_clarabel()
    replay = replay_sdp_objective if replay is None else replay
    certificate, refs, local = _root_references(root, tree["rigidity"], potential)
    _require(tree["reference_orbits_ordered"] == len(refs) and tree["ordered_representatives"] ==
             [list(ref.action) for ref in refs], "ordered representative inventory differs")
    archive = CertArchiveSpec.from_json(tree["archive"])
    _require(archive.version == 1 and archive.kind == "localization", "unexpected localization archive")
    nodes = {node.node_id: node for node in map(CertNode.from_json, tree["nodes"])}
    _require(len(nodes) == len(tree["nodes"]) == archive.node_count, "wrong node inventory")
    d_max = F(tree["rigidity"]["D_max"])
    gram_cutoff = _gram_cutoff(tree["rigidity"])
    visited, used = set(), set()
    counts = Counter()
    pending = [(archive.root, root.box)]
    while pending:
        node_id, inherited = pending.pop()
        _require(node_id in nodes and node_id not in visited, "missing or repeated tree node")
        visited.add(node_id)
        node = nodes[node_id]
        box = _clip_order(inherited, root.order)
        if node.kind == "split":
            _require(box is not None and node.certificate is None, "invalid localization split")
            left, right = _child_boxes(box, node.split_edge, node.split_value)
            pending.extend(zip(node.children, (left, right), strict=True))
            continue
        key = node.certificate
        _require(key is not None and key not in used and key in tree["receipts"],
                 "missing or repeated localization receipt")
        used.add(key)
        receipt = tree["receipts"][key]
        expected = receipt["closure"], receipt["representative"]
        if "objective" not in receipt:
            _require(expected == _analytic_leaf(root, box, potential, refs, local, d_max),
                     "analytic localization leaf differs from replay")
        else:
            _require(box is not None and all(x is not None for x in (force_rows, model_for_box, replay)),
                     "missing exact SDP replay interface")
            index = expected[1]
            _require(type(index) is int and 0 <= index < len(refs), "invalid receipt representative")
            kind = receipt["objective"]
            objective = _objective(root, box, refs, kind, index, model_for_box, force_rows)
            if audit_model is not None:
                audit_model(objective[0])
            exact = replay(kind, objective, receipt["proof"])
            _require(exact is None or isinstance(exact, F), "nonexact SDP replay result")
            _require(receipt["lower"] == (None if exact is None else str(exact)), "SDP lower bound differs")
            _require(expected[0] == _objective_leaf(kind, exact, root.instance.U, d_max, gram_cutoff),
                     "SDP receipt does not close the leaf")
        closure = expected[0]
        kinds = {"excluded_energy": "dual", "excluded_farkas": "farkas",
                 "order_infeasible": "order_infeasible", "excluded_distance": "dual"}
        _require(closure in ("krawczyk", "rigidity_ball", "gram_ball", *kinds)
                 and node.kind == kinds.get(closure, "localized"), "localization leaf type differs")
        counts[node.kind] += 1
    _require(len(visited) == len(nodes) and used == set(tree["receipts"]), "unused nodes or receipts")
    assert_no_clarabel()
    return LocalizationSummary(root.weak_mask, len(refs), counts["localized"],
                               sum(counts.values()) - counts["localized"], certificate, root.order)


def write_localization_tree(tree, destination):
    """Stream a localization header followed by one node and its receipt per line."""
    archive = CertArchiveSpec.from_json(tree["archive"])
    _require(archive.kind == "localization" and archive.node_count == len(tree["nodes"]),
             "invalid localization archive inventory")
    with gzip.GzipFile(fileobj=destination, mode="wb", filename="", mtime=0) as stream:
        def emit(record):
            stream.write(json.dumps(record, separators=(",", ":"), sort_keys=True).encode() + b"\n")

        emit({key: value for key, value in tree.items() if key not in ("nodes", "receipts")})
        for node in tree["nodes"]:
            key = node.get("certificate")
            record = {"node": node}
            if key is not None:
                record["receipt"] = tree["receipts"][key]
            emit(record)


def read_localization_tree(source):
    """Read the gzip JSON-lines archive emitted by write_localization_tree."""
    with gzip.GzipFile(fileobj=source, mode="rb") as stream:
        tree = json.loads(stream.readline())
        archive = CertArchiveSpec.from_json(tree["archive"])
        _require(archive.kind == "localization" and archive.node_count > 0, "invalid localization archive")
        nodes, receipts = [], {}
        for line in stream:
            _require(len(nodes) < archive.node_count, "extra localization archive record")
            record = json.loads(line)
            node = record["node"]
            key = node.get("certificate")
            if key is None:
                _require("receipt" not in record, "unexpected localization receipt")
            else:
                _require(key not in receipts, "duplicate localization receipt")
                receipts[key] = record["receipt"]
            nodes.append(node)
    _require(len(nodes) == archive.node_count, "incomplete localization archive")
    return {**tree, "nodes": nodes, "receipts": receipts}
