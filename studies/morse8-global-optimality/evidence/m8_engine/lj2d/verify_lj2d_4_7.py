"""Independently replay the LJ4–LJ7 certificate archives without Clarabel.

The witness gives a nonempty energy sublevel. The star and diameter bounds
make it compact after fixing a translation, so it contains a global
minimizer. Any minimizer is stationary. The verified graph cover brings
each minimizer into either the unique Krawczyk root box or a rigidity ball
with strict energy growth away from the reference orbit. The corresponding
stationary energy interval supplies the next induction bound.
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import contextmanager, nullcontext
from dataclasses import asdict, replace
from fractions import Fraction as F
from functools import lru_cache, partial
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
import json
from math import comb
from multiprocessing import get_context
import os
from pathlib import Path
from resource import RLIMIT_AS, RUSAGE_SELF, getrlimit, getrusage, setrlimit
import sys
from tempfile import TemporaryDirectory
from time import monotonic

CORE = "Conjectures.MorseAnd2DLJ.m8_engine.core"
RESULTS = Path(__file__).resolve().parent / "results_4_7"
THREAD_LIMITS = dict.fromkeys(
    ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"), "1"
)
BASE_LOWER = {2: F(-1), 3: F(-3)}
FILTERED_COUNTS = {4: 2, 5: 7, 6: 42, 7: 143}
TAU = F(1, 10)
MANIFEST = "manifest.json"
REPORT = "master_lj2d_4_7_report.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def configure_process(memory_gib):
    os.environ.update(THREAD_LIMITS)
    sys.set_int_max_str_digits(100_000)
    current, maximum = getrlimit(RLIMIT_AS)
    limit = int(memory_gib * (1 << 30))
    if current == -1 or current > limit:
        setrlimit(RLIMIT_AS, (limit, maximum))


def peak_rss_kib():
    # VmHWM belongs to this process image. On Linux ru_maxrss can retain a
    # higher limit from the process that exec'd the verifier.
    status = Path("/proc/self/status")
    if status.is_file():
        for line in status.read_text(encoding="ascii").splitlines():
            if line.startswith("VmHWM:"):
                return int(line.split()[1])
    return getrusage(RUSAGE_SELF).ru_maxrss


def install_no_clarabel():
    # Preload the independent schema without executing core/__init__.py.
    name = CORE + ".schema"
    require(not any(key == CORE or key.startswith(CORE + ".") for key in sys.modules),
            "the verifier must start in a fresh Python process")
    spec = spec_from_file_location(name, RESULTS.parent.parent / "core" / "schema.py")
    schema = module_from_spec(spec)
    sys.modules[name] = schema
    spec.loader.exec_module(schema)
    schema.assert_no_clarabel()
    sys.meta_path.insert(0, schema.NoClarabel())
    return schema.assert_no_clarabel


def unique_keys(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def read_json(path):
    with path.open(encoding="utf-8") as source:
        return json.load(source, object_pairs_hook=unique_keys)


def write_json(path, value):
    with TemporaryDirectory(dir=path.parent) as staging:
        ready = Path(staging) / path.name
        ready.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        os.replace(ready, path)


def certificate_inventory(directory):
    inventory = {}
    for path in sorted(directory.rglob("*")):
        name = path.relative_to(directory).as_posix()
        if name in (MANIFEST, REPORT) or not name.endswith((".json", ".json.gz")):
            continue
        require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(directory),
                f"invalid certificate path {name}")
        inventory[name] = path
    return inventory


def hash_inventory(inventory):
    from hashlib import sha256

    result = {}
    for name, path in inventory.items():
        digest = sha256()
        with path.open("rb") as source:
            while block := source.read(1 << 20):
                digest.update(block)
        result[name] = digest.hexdigest()
    return result


def check_manifest(directory):
    saved = read_json(directory / MANIFEST)
    require(set(saved) == {"algorithm", "archives"} and saved["algorithm"] == "sha256",
            "invalid certificate manifest")
    inventory = certificate_inventory(directory)
    require(set(inventory) == set(saved["archives"]), "certificate manifest inventory differs")
    hashes = hash_inventory(inventory)
    require(hashes == saved["archives"], "certificate SHA-256 mismatch")
    return hashes


def separation_record(separation):
    record = {k: str(v) if isinstance(v, F) else v for k, v in asdict(separation).items()}
    record["certificates"] = list(record["certificates"])
    return record


def unpack_separation(record):
    from ..core.schema import SeparationResult

    fields = {key: F(value) for key, value in record.items() if key not in ("tier", "certificates")}
    return SeparationResult(**fields, tier=record["tier"], certificates=tuple(record["certificates"]))


def deletion_records(exclusions):
    return [[row.mask, row.aut_order, list(row.deleted_vertices), row.incident_weak_edges,
             str(row.certified_lower_bound)] for row in exclusions]


def census_record(n, upper, lower, graphs):
    from ..core.census import filter_by_deletion, verify_census

    maximum = (comb(n, 2) + upper) // (1 - TAU)
    mass = verify_census(n, maximum, graphs)
    retained, deletions = filter_by_deletion(n, graphs, TAU, upper, lower)
    by_size = {}
    for count in (1, 2, 3):
        size = n - count
        bound = F(0) if size == 1 else lower[size]
        _, records = filter_by_deletion(n, graphs, TAU, upper, {size: bound})
        by_size[str(count)] = deletion_records(records)
    return retained, {
        "max_weak_edges": maximum,
        "burnside_mass": list(mass),
        "graphs": [list(graph) for graph in graphs],
        "retained": [list(graph) for graph in retained],
        "deletions": deletion_records(deletions),
        "deletions_by_size": by_size,
    }


def witness_mask(points, potential):
    from ..core.interval160 import Interval
    from ..core.localization import _exact_q

    mask = 0
    for i, q in enumerate(_exact_q(points)):
        lo, hi = potential.energy_interval(Interval.rational(q)).bounds()
        require(lo > -TAU or hi < -TAU, "uncertain weak-edge classification for the witness")
        if lo > -TAU:
            mask |= 1 << i
    return mask


def subclusters(n, lower):
    from ..core.census import edges

    pairs = edges(n)
    for size in range(3, n):
        for vertices in combinations(range(n), size):
            yield tuple(e for e, (i, j) in enumerate(pairs) if i in vertices and j in vertices), lower[size]


class EmptySupport(ValueError):
    """Exact subcluster or triangle bounds contradict this graph."""


def project_planar_distances(n, box, pair_index, scale):
    from ..core.interval160 import Interval

    values = tuple(Interval.rational(lo, hi) for lo, hi in box)
    updated = list(box)

    def q(i, j):
        return values[pair_index[min(i, j), max(i, j)]]

    for a, b in combinations(range(n), 2):
        ab = q(a, b)
        others = tuple(i for i in range(n) if i not in (a, b))
        differences = {i: q(a, i) - q(b, i) for i in others}
        heights = {}
        for i in others:
            ha = q(a, i) - (ab + differences[i]).square() / (4 * ab)
            hb = q(b, i) - (ab - differences[i]).square() / (4 * ab)
            lo, hi = max(0, ha.lo, hb.lo), min(ha.hi, hb.hi)
            if lo > hi:
                raise EmptySupport("no planar height above the anchor edge")
            heights[i] = Interval(lo, hi).sqrt()
        relations = {i: [] for i in others}
        choices = {}
        for i, j in combinations(others, 2):
            horizontal = (differences[i] - differences[j]).square() / (4 * ab)
            e = pair_index[i, j]
            allowed = {}
            for opposite, delta in enumerate((heights[i] - heights[j], heights[i] + heights[j])):
                lo, hi = (horizontal + delta.square()).bounds()
                lo = max(updated[e][0], F((lo * scale).__floor__(), scale))
                hi = min(updated[e][1], F((hi * scale).__ceil__(), scale))
                if lo <= hi:
                    allowed[opposite] = lo, hi
            if not allowed:
                raise EmptySupport("both planar orientations contradict a pair distance")
            if len(allowed) == 1:
                opposite, = allowed
                relations[i].append((j, opposite))
                relations[j].append((i, opposite))
            choices[i, j] = allowed

        signs = {}
        for start in others:
            if start in signs:
                continue
            signs[start] = start, 0
            stack = [start]
            while stack:
                node = stack.pop()
                group, sign = signs[node]
                for other, opposite in relations[node]:
                    expected = group, sign ^ opposite
                    if other in signs:
                        if signs[other] != expected:
                            raise EmptySupport("planar orientation constraints form an inconsistent cycle")
                    else:
                        signs[other] = expected
                        stack.append(other)
        for (i, j), allowed in choices.items():
            component_i, sign_i = signs[i]
            component_j, sign_j = signs[j]
            if component_i == component_j:
                updated[pair_index[i, j]] = allowed[sign_i ^ sign_j]
            else:
                updated[pair_index[i, j]] = (min(lo for lo, hi in allowed.values()),
                                             max(hi for lo, hi in allowed.values()))
    return updated


def tighten_support(instance, mask, box, lower, *, planar=False):
    from ..core.census import edges
    from ..core.interval160 import Interval
    from ..core.potentials import LJSpec

    potential = LJSpec()
    scale = 1 << 24
    pair_index = {pair: e for e, pair in enumerate(edges(instance.n))}
    triangles = [tuple(pair_index[pair] for pair in combinations(vertices, 2))
                 for vertices in combinations(range(instance.n), 3)]
    outside = [(tuple(e for e in range(len(box)) if e not in keep), bound)
               for keep, bound in subclusters(instance.n, lower)]
    outside.append((tuple(range(len(box))), F(0)))

    def clip(lo, hi, cap):
        # Monotonicity on either side of q=1 gives a conservative
        # dyadic interval for all q satisfying the pair energy cap.
        def energy(q):
            return (q**-3 - 1)**2 - 1

        if cap < -1:
            raise EmptySupport("pair energy cannot be below its global minimum")
        if lo < 1 and energy(lo) > cap:
            left, right = lo, min(hi, F(1))
            if energy(right) > cap:
                raise EmptySupport("empty decreasing-side distance interval")
            while right - left > F(2, scale):
                midpoint = F((((left + right) / 2) * scale).__floor__(), scale)
                if energy(midpoint) > cap:
                    left = midpoint
                else:
                    right = midpoint
            lo = left
        if hi > 1 and energy(hi) > cap:
            left, right = max(lo, F(1)), hi
            if energy(left) > cap:
                raise EmptySupport("empty increasing-side distance interval")
            while right - left > F(2, scale):
                midpoint = F((((left + right) / 2) * scale).__floor__(), scale)
                if energy(midpoint) > cap:
                    right = midpoint
                else:
                    left = midpoint
            hi = right
        return lo, hi

    for _ in range(6):
        minima = tuple(max(potential.energy_range(lo, hi)[0],
                           -instance.tau if mask >> e & 1 else F(-1))
                       for e, (lo, hi) in enumerate(box))
        caps = [None] * len(box)
        for removed, bound in outside:
            residual = instance.U - bound - sum(minima[e] for e in removed)
            for e in removed:
                cap = residual + minima[e]
                caps[e] = cap if caps[e] is None else min(caps[e], cap)
        updated = [clip(lo, hi, cap) for (lo, hi), cap in zip(box, caps, strict=True)]
        radial = [Interval.rational(lo, hi).sqrt().bounds() for lo, hi in updated]
        for triangle in triangles:
            for i in triangle:
                j, k = (e for e in triangle if e != i)
                a, b = radial[j]
                c, d = radial[k]
                lo, hi = updated[i]
                lower_q = F((max(a - d, c - b, 0)**2 * scale).__floor__(), scale)
                upper_q = F(((b + d)**2 * scale).__ceil__(), scale)
                updated[i] = max(lo, lower_q), min(hi, upper_q)
        if any(lo > hi for lo, hi in updated):
            raise EmptySupport("triangle distances contradict the energy support")
        if planar:
            updated = project_planar_distances(instance.n, tuple(updated), pair_index, scale)
        if tuple(updated) == box:
            break
        box = tuple(updated)
    return box


def candidate_root(instance, mask, lower, *, planar=False):
    from ..core.localization import strong_anchor_orders
    from ..core.relaxation_sdp import initial_box
    from ..core.schema import BoxModelSpec

    box = initial_box(instance, mask)
    if instance.n >= 6:
        box = tighten_support(instance, mask, box, lower, planar=planar)
    return BoxModelSpec(instance, mask, box, {},
                        order=strong_anchor_orders(instance.n, mask))


def sublevel_model(model, lower, empty=False):
    from ..core.relaxation_sdp import energy_objective
    from ..core.schema import ExactRow

    instance = model.instance
    ceiling = ExactRow(energy_objective(model), instance.U, "sublevel_energy")
    rows = [ceiling]
    if lower:
        energy_columns = model.variables["eps"]
        rows.extend(ExactRow({energy_columns[e]: -1 for e in keep}, -bound, "subcluster_energy")
                    for keep, bound in subclusters(instance.n, lower))
    if empty:
        rows.append(ExactRow({}, -1, "empty_sublevel_support"))
    return replace(model, inequalities=(*model.inequalities, *rows))


def candidate_model(root, box, *, lower, reduce_box=None):
    from ..core.relaxation_sdp import make_model
    from ..core.schema import ExactRow

    model = make_model(root.instance, root.weak_mask, box, is_stationary=True,
                       symmetry=False, order=root.order, order_rlt=True, force_rows=True)
    model = sublevel_model(model, lower if root.instance.n >= 6 else {})
    if reduce_box is None:
        return model
    reduced = reduce_box(box)
    require(reduced is not None, "empty support should have been closed analytically")
    rows = []
    for column, (lo, hi), (left, right) in zip(model.variables["s"], box, reduced, strict=True):
        if left > lo:
            rows.append(ExactRow({column: -1}, -left, "sublevel_distance_lower"))
        if right < hi:
            rows.append(ExactRow({column: 1}, right, "sublevel_distance_upper"))
    return replace(model, inequalities=(*model.inequalities, *rows))


@contextmanager
def candidate_support(root, lower, *, planar=False):
    from ..core import localization

    if root.instance.n < 6:
        yield partial(candidate_model, lower=lower)
        return
    analytic_leaf, split = localization._analytic_leaf, localization._split

    @lru_cache(maxsize=1)
    def reduce_box(box):
        try:
            tightened = tighten_support(root.instance, root.weak_mask, box, lower, planar=planar)
        except EmptySupport:
            return None
        return localization._clip_order(tightened, root.order)

    def close(actual, box, *args):
        if box is None:
            return "order_infeasible", None
        tightened = reduce_box(box)
        if tightened is None:
            return "excluded_distance", None
        return analytic_leaf(actual, tightened, *args)

    def choose_split(box):
        tight = reduce_box(box)
        if planar:
            for e in sorted(range(len(tight)),
                            key=lambda i: (tight[i][1] - tight[i][0]) / sum(tight[i]),
                            reverse=True):
                lo, hi = tight[e]
                cut = F(float((lo + hi) / 2))
                if lo < cut < hi:
                    return e, cut
        return split(tight)

    localization._analytic_leaf, localization._split = close, choose_split
    try:
        yield partial(candidate_model, lower=lower, reduce_box=reduce_box)
    finally:
        localization._analytic_leaf, localization._split = analytic_leaf, split


@contextmanager
def exclusion_support(instance, mask, lower, *, planar=False):
    from ..core import branch_and_bound as branch

    initial_box, make_model = branch.initial_box, branch.make_model
    box = initial_box(instance, mask)
    empty = False
    try:
        box = tighten_support(instance, mask, box, lower, planar=planar)
    except EmptySupport:
        empty = True

    def choose_root(actual, actual_mask):
        require((actual, actual_mask) == (instance, mask), "wrong exclusion root")
        return box

    @lru_cache(maxsize=1)
    def reduce_box(original, order):
        try:
            reduced = tighten_support(instance, mask, original, lower, planar=planar)
        except EmptySupport:
            return None
        if any(reduced[a][1] < reduced[b][0] for a, b in order):
            return None
        return reduced

    def build_model(actual, actual_mask, original, **kwargs):
        require((actual, actual_mask) == (instance, mask), "wrong exclusion model")
        reduced = None if empty else reduce_box(original, kwargs["order"])
        model = make_model(actual, actual_mask, original if reduced is None else reduced, **kwargs)
        return sublevel_model(model, lower, reduced is None)

    # The frozen exclusion routines select their root and model through
    # module bindings. Keep the alternative support local to this one tree.
    branch.initial_box, branch.make_model = choose_root, build_model
    try:
        yield
    finally:
        branch.initial_box, branch.make_model = initial_box, make_model


def replay_tight_exclusion(path, instance, mask, lower, audit_model, *, planar):
    import gzip

    from ..core import branch_and_bound as branch
    from ..core.schema import CertNode

    with exclusion_support(instance, mask, lower, planar=planar):
        result = branch.verify_exclusion_tree(path, instance, mask)
        if audit_model is None:
            return result
        with gzip.open(path, "rt", encoding="utf-8") as source:
            header = json.loads(source.readline())
            order = tuple(map(tuple, header["order"]))
            pending = [branch.initial_box(instance, mask)]
            for line in source:
                row = json.loads(line)
                node = CertNode.from_json(row["node"])
                box = pending.pop()
                if node.kind == "split":
                    pending.extend(reversed(branch._children(box, node.split_edge, node.split_value)))
                elif node.kind in ("dual", "farkas"):
                    audit_model(branch.make_model(instance, mask, box, is_stationary=True,
                                                  order=order, **row["model"]))
    return result


def replay_exclusion(path, instance, mask, lower, mode, audit_model):
    from ..core.branch_and_bound import verify_exclusion_tree
    from ..core.master_verify import exclusion_archive_replay

    if mode is not None:
        return replay_tight_exclusion(path, instance, mask, lower, audit_model,
                                      planar=mode == "planar")
    if audit_model is None:
        return verify_exclusion_tree(path, instance, mask)
    return exclusion_archive_replay(instance, mask)(path, audit_model)


class BoxAudit:
    def __init__(self):
        from ..core.potentials import LJSpec

        self.potential = LJSpec()
        self.counts = Counter()
        self.scalar_boxes = set()

    def __call__(self, model):
        from ..core.master_verify import _row_corners, _scalar_corners

        _row_corners(model, self.potential, model.inequalities, self.counts)
        for lo, hi in model.box:
            if (lo, hi) not in self.scalar_boxes:
                _scalar_corners(self.potential, lo, hi, self.counts)
                self.scalar_boxes.add((lo, hi))


def replay_exclusion_worker(task):
    from ..core.schema import assert_no_clarabel

    path, instance, mask, lower, mode, audit = task
    assert_no_clarabel()
    box_audit = BoxAudit() if audit else None
    result = replay_exclusion(path, instance, mask, lower, mode, box_audit)
    assert_no_clarabel()
    return result, box_audit.counts if audit else {}, peak_rss_kib()


def stationary_energy(rigidity, potential):
    from ..core.interval160 import Interval
    from ..core.localization import Gauge, _energy

    local = rigidity["krawczyk"]
    gauge = Gauge(local["d"], local["n"], local["anchor"], local["reflection"])
    box = tuple(Interval.rational(F(lo), F(hi)) for lo, hi in local["critical_box"])
    return _energy(gauge.points(box), potential).bounds()


def rounded_lower(energy_lower):
    return F((energy_lower * 10**9).__floor__(), 10**9)


def verify_centered_hexagon(root, rigidity, potential):
    from ..core.census import automorphisms, edges
    from ..core.localization import _contains, _q, _replay_krawczyk, chart_enclosure

    adjacency = [set() for _ in range(7)]
    for e, (i, j) in enumerate(edges(7)):
        if not root.weak_mask >> e & 1:
            adjacency[i].add(j)
            adjacency[j].add(i)
    centers = [i for i, neighbors in enumerate(adjacency) if len(neighbors) == 6]
    require(len(centers) == 1, "hexagon graph lacks a unique universal vertex")
    center, = centers
    cycle = adjacency[center]
    require(all(len(adjacency[i] & cycle) == 2 for i in cycle),
            "each outer vertex must have two outer neighbors")
    first = min(cycle)
    reached, frontier = {first}, [first]
    while frontier:
        node = frontier.pop()
        new = (adjacency[node] & cycle) - reached
        reached.update(new)
        frontier.extend(new)
    require(reached == cycle, "outer strong edges do not form a six-cycle")
    actions = tuple(automorphisms(7, root.weak_mask))
    require(len(actions) == 12, "wheel graph does not have twelve automorphisms")
    gauge, target, critical, _ = _replay_krawczyk(rigidity["krawczyk"], potential)
    distances = _q(gauge.points(critical))
    for action in actions:
        transported = chart_enclosure(tuple(distances[e] for e in action), gauge)
        require(_contains(target, transported), "stationary wheel symmetry failed exact replay")
    # The twelve wheel automorphisms therefore act by plane isometries fixing
    # the hub. The cycle permutation is a rotation of order six and its orbit
    # is the outer regular hexagon, centered at the hub.
    inverse_sixth_sum = 12 + F(6, 3**3) + F(3, 4**3)
    inverse_twelfth_sum = 12 + F(6, 3**6) + F(3, 4**6)
    return -inverse_sixth_sum**2 / inverse_twelfth_sum


def level_replay(directory, n, lower, audit_model, hashes=None, *, executor=None):
    from ..core import relaxation_sdp as sdp
    from ..core.census import burnside_census, canonical
    from ..core.localization import certify_witness, read_localization_tree, verify_localization_tree
    from ..core.potentials import LJSpec
    from ..core.schema import InstanceSpec
    from ..core.separation import replay_separation

    started = monotonic()
    folder = directory / f"N{n}"
    record = read_json(folder / "level.json")
    require(record["n"] == n and F(record["tau"]) == TAU, "wrong level instance")
    require(record["prior_lower_bounds"] == {str(k): str(v) for k, v in lower.items()},
            f"LJ{n} uses a lower bound absent from the induction")
    upper = F(record["U_N"])
    potential = LJSpec()
    points = tuple(tuple(map(F, row)) for row in record["witness_coordinates"])
    require(len(points) == n and all(len(row) == 2 for row in points), "invalid witness shape")
    witness = certify_witness(points, potential, upper)
    require(F(record["witness_energy_upper"]) == witness.bounds()[1],
            f"LJ{n} witness upper bound differs")
    separation = unpack_separation(record["separation"])
    replay_separation(2, n, potential, upper, lower, TAU, separation)
    require(separation.excludes_short_weak_edges, f"LJ{n} short weak branch remains open")
    instance = InstanceSpec(2, n, "lj", None, upper, TAU, separation.r_min, separation.diameter, True)
    graphs = burnside_census(n, (comb(n, 2) + upper) // (1 - TAU))
    retained, exact_census = census_record(n, upper, lower, graphs)
    require(record["census"] == exact_census and len(retained) == FILTERED_COUNTS[n],
            f"LJ{n} census or deletion replay differs")
    mask = record["candidate"]
    require(witness_mask(points, potential) == mask and canonical(n, mask)[0] == mask,
            f"LJ{n} witness is incompatible with its canonical graph")
    remaining = {graph.mask for graph in retained}
    require(mask in remaining, f"LJ{n} candidate is absent from the filtered census")
    remaining.remove(mask)

    names = {f"N{n}/level.json", f"N{n}/localization.json.gz"}
    exclusion_counts = Counter()
    worker_peak = 0
    tasks = []
    for graph in sorted(remaining):
        name = f"N{n}/exclusion/{graph}.json.gz"
        variants = [mode for mode in ("tight", "planar")
                    if (directory / f"N{n}/exclusion/{graph}.{mode}.json.gz").is_file()]
        mode = None
        if variants:
            require(n >= 6 and len(variants) == 1 and not (directory / name).exists(),
                    "ambiguous exclusion archive")
            mode, = variants
            name = f"N{n}/exclusion/{graph}.{mode}.json.gz"
        names.add(name)
        tasks.append((directory / name, instance, graph, lower, mode, audit_model is not None))
    if executor is None:
        results = ((replay_exclusion(*task[:-1], audit_model), {}, 0) for task in tasks)
    else:
        results = executor.map(replay_exclusion_worker, tasks)
    for result, audit_counts, rss in results:
        require(result["failures"] == 0, f"LJ{n} exclusion replay failed")
        exclusion_counts.update(result)
        if audit_counts:
            audit_model.counts.update(audit_counts)
        worker_peak = max(worker_peak, rss)
    if hashes is not None:
        require(names == {name for name in hashes if name.startswith(f"N{n}/")},
                f"LJ{n} archive coverage differs from manifest")
    with (folder / "localization.json.gz").open("rb") as source:
        tree = read_localization_tree(source)
    planar = tree.get("planar_support", False)
    require(type(planar) is bool and (not planar or n >= 6), "invalid planar support flag")
    root = candidate_root(instance, mask, lower, planar=planar)
    with candidate_support(root, lower, planar=planar) as model_for_box:
        summary = verify_localization_tree(root, potential, tree, force_rows=sdp,
                                           model_for_box=model_for_box, audit_model=audit_model)
    require(summary.rigidity is not None and summary.localized_leaves > 0
            and summary.reference_orbits_ordered == 1, f"LJ{n} has no unique localized orbit")
    critical_lo, critical_hi = stationary_energy(tree["rigidity"], potential)
    local = tree["rigidity"]["krawczyk"]
    require(F(local["energy_upper"]) == critical_hi < upper and critical_lo <= witness.bounds()[1],
            f"LJ{n} stationary energy interval failed")
    proved = rounded_lower(critical_lo)
    require(F(record["L_N_proved"]) == proved, f"LJ{n} lower bound differs from the exact stationary box")
    exact_energy = None
    if n == 7:
        energy = verify_centered_hexagon(root, tree["rigidity"], potential)
        require(critical_lo <= energy <= critical_hi, "exact centered-hexagon energy differs")
        exact_energy = str(energy)
    return proved, names, {
        "n": n, "U_N": str(upper), "L_N_proved": str(proved),
        "r_min": str(separation.r_min), "diameter": str(separation.diameter),
        "short_root_upper": str(separation.short_root_upper), "separation_tier": separation.tier,
        "graphs_raw": len(graphs), "graphs_filtered": len(retained), "deletion_exclusions": len(graphs) - len(retained),
        "non_candidate_excluded": len(remaining), "remaining_non_candidate": 0,
        "exclusion_nodes": exclusion_counts["nodes"],
        "localization_leaves": summary.localized_leaves + summary.excluded_leaves,
        "localized_leaves": summary.localized_leaves, "open_leaves": 0,
        "reference_orbits_ordered": summary.reference_orbits_ordered,
        "graph_localization_proved": True, "uniqueness_proved": True,
        "point_group": "C6v" if n == 7 else None, "E_N_exact": exact_energy,
        "rigidity_R_max": str(summary.rigidity.radius),
        "stationary_energy_lower": str(critical_lo), "stationary_energy_upper": str(critical_hi),
        "replay_wall_seconds": monotonic() - started,
        "peak_rss_kib": max(worker_peak, peak_rss_kib()),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=FILTERED_COUNTS,
                        help="replay a construction prefix without the final manifest or pressure checks")
    parser.add_argument("--workers", type=int, choices=range(1, 5), default=4)
    args = parser.parse_args()
    configure_process(1.1875)
    assert_no_clarabel = install_no_clarabel()

    from ..core.master_verify import check_row_family_soundness, check_separation_identities
    from ..core.potentials import LJSpec

    started = monotonic()
    lower = BASE_LOWER.copy()
    records, covered = {}, set()
    potential = LJSpec()
    audit = None if args.through else BoxAudit()
    hashes = None if args.through else check_manifest(RESULTS)
    row_checks = None if args.through else check_row_family_soundness(potential, 2)
    separation_checks = None if args.through else check_separation_identities(potential, 2)
    pool = (ProcessPoolExecutor(max_workers=args.workers, mp_context=get_context("fork"))
            if args.workers > 1 else nullcontext())
    with pool as executor:
        for n in range(4, (args.through or 7) + 1):
            lower[n], names, report = level_replay(
                RESULTS, n, lower, audit, hashes, executor=executor,
            )
            records[str(n)] = report
            covered.update(names)
            if hashes is not None:
                print(f"LJ{n} replayed {len(names)} certificates in "
                      f"{report['replay_wall_seconds']:.3f}s", file=sys.stderr, flush=True)
    assert_no_clarabel()
    if args.through:
        print(json.dumps(records[str(args.through)], sort_keys=True))
        return
    require(covered == set(hashes), "unreplayed archive in certificate manifest")
    require(sum(row["non_candidate_excluded"] for row in records.values()) == 190,
            "wrong total number of excluded non-candidate graphs")
    require(row_checks["violations"] == separation_checks["violations"] == audit.counts["violations"] == 0,
            "verification reported a soundness violation")
    report = {
        "status": "verified", "clarabel_imported": False, "total_failures": 0,
        "levels": records, "sha256_manifest_count": len(hashes),
        "row_family_soundness": row_checks, "separation_identities": separation_checks,
        "archive_box_audit": dict(audit.counts), "replay_wall_seconds": monotonic() - started,
        "peak_rss_kib": max(row["peak_rss_kib"] for row in records.values()),
        "threads": THREAD_LIMITS, "replay_workers": args.workers,
    }
    write_json(RESULTS / REPORT, report)
    print(json.dumps(report, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
