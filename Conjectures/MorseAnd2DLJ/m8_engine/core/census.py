"""Exact weak-graph enumeration and nonstationary subcluster bounds."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial
from typing import Mapping, NamedTuple

from .schema import BoxModelSpec, assert_no_clarabel


@lru_cache(maxsize=64)
def edges(n: int):
    return tuple(combinations(range(n), 2))


def _relabel(mask, permutation, pairs, index):
    result = 0
    while mask:
        bit = mask & -mask
        i, j = pairs[bit.bit_length() - 1]
        result |= 1 << index[tuple(sorted((permutation[i], permutation[j])))]
        mask ^= bit
    return result


def _degree_groups(n, mask):
    groups = {}
    degree = [0] * n
    for e, (i, j) in enumerate(edges(n)):
        if mask & (1 << e):
            degree[i] += 1
            degree[j] += 1
    for i, value in enumerate(degree):
        groups.setdefault(value, []).append(i)
    return tuple(groups[d] for d in sorted(groups, reverse=True))


def automorphisms(n: int, mask: int):
    """Yield the edge actions of all vertex automorphisms."""
    pairs = edges(n)
    index = {pair: e for e, pair in enumerate(pairs)}
    groups = _degree_groups(n, mask)
    original = sum(groups, [])
    for groups_image in product(*(permutations(group) for group in groups)):
        image = dict(zip(original, sum((list(group) for group in groups_image), [])))
        if _relabel(mask, image, pairs, index) == mask:
            yield tuple(index[tuple(sorted((image[i], image[j])))] for i, j in pairs)


def _refine(partition, adjacency):
    """Refine cells by their neighbor counts to every current cell."""
    while True:
        cell_masks = tuple(sum(1 << v for v in cell) for cell in partition)
        refined = []
        for cell in partition:
            groups = {}
            for v in cell:
                signature = tuple((adjacency[v] & mask).bit_count() for mask in cell_masks)
                groups.setdefault(signature, []).append(v)
            refined.extend(tuple(groups[key]) for key in sorted(groups))
        if len(refined) == len(partition):
            return tuple(refined)
        partition = tuple(refined)


@lru_cache(maxsize=32768)
def canonical(n: int, mask: int) -> tuple[int, int]:
    """Return an equitable-partition canonical mask and its automorphism order."""
    if n < 0 or mask < 0 or mask.bit_length() > len(edges(n)):
        raise ValueError("mask lies outside its graph")
    pairs = edges(n)
    index = {pair: e for e, pair in enumerate(pairs)}
    adjacency = [0] * n
    bits = mask
    while bits:
        bit = bits & -bits
        i, j = pairs[bit.bit_length() - 1]
        adjacency[i] |= 1 << j
        adjacency[j] |= 1 << i
        bits ^= bit
    groups = tuple(tuple(group) for group in _degree_groups(n,mask))
    isolates = groups[-1] if groups and not adjacency[groups[-1][0]] else ()
    if isolates:
        groups = groups[:-1]

    def search(partition):
        partition = _refine(partition,adjacency)
        candidates = [(len(cell),i) for i,cell in enumerate(partition) if len(cell) > 1]
        if not candidates:
            image = {cell[0]:i for i,cell in enumerate(partition)}
            return _relabel(mask,image,pairs,index),1
        _,i = min(candidates)
        cell = partition[i]
        best,count = None,0
        visited = set()
        for v in cell:
            if v in visited:
                continue
            equivalent = {w for w in cell if (adjacency[v]^adjacency[w]) & ~((1 << v)|(1 << w)) == 0}
            visited.update(equivalent)
            rest = tuple(w for w in cell if w != v)
            code,ways = search((*partition[:i],(v,),rest,*partition[i+1:]))
            ways *= len(equivalent)
            if best is None or code < best:
                best,count = code,ways
            elif code == best:
                count += ways
        return best,count

    code,count = search(groups)
    return code,count*factorial(len(isolates))


class Graph(NamedTuple):
    mask: int
    aut_order: int


def verify_census(n: int, max_weak_edges: int, graphs):
    size = len(edges(n))
    if n < 0 or not 0 <= max_weak_edges <= size:
        raise ValueError("invalid census range")
    mass = [0] * (max_weak_edges + 1)
    seen = set()
    for mask, aut_order in graphs:
        canon, actual = canonical(n, mask)
        k = mask.bit_count()
        if k > max_weak_edges or mask != canon or actual != aut_order or mask in seen:
            raise ValueError("invalid or duplicate census representative")
        seen.add(mask)
        mass[k] += factorial(n) // aut_order
    if any(count != comb(size, k) for k, count in enumerate(mass)):
        raise ValueError("orbit-stabilizer identity failed")
    return tuple(mass)


def burnside_census(n: int, max_weak_edges: int) -> tuple[Graph, ...]:
    """Enumerate by adding one edge to each representative at the prior level."""
    size = len(edges(n))
    if n < 0 or not 0 <= max_weak_edges <= size:
        raise ValueError("invalid census range")
    level = {0: factorial(n)}
    result = [Graph(0, factorial(n))]
    for _ in range(max_weak_edges):
        new = {}
        for mask in level:
            for e in range(size):
                if not mask >> e & 1:
                    representative, aut_order = canonical(n, mask | (1 << e))
                    new[representative] = aut_order
        level = new
        result.extend(Graph(mask, count) for mask, count in sorted(level.items()))
    verify_census(n, max_weak_edges, result)
    return tuple(result)


class DeletionExclusion(NamedTuple):
    mask: int
    aut_order: int
    deleted_vertices: tuple[int, ...]
    incident_weak_edges: int
    certified_lower_bound: F


def deletion_bound(n: int, mask: int, tau: F, subcluster_bounds: Mapping[int, F],
                   *, aut_order: int | None = None) -> DeletionExclusion | None:
    """Use only certified global bounds for the induced remaining subcluster."""
    pairs = edges(n)
    if mask < 0 or mask.bit_length() > len(pairs) or not 0 < tau < 1:
        raise ValueError("invalid weak graph or threshold")
    best = None
    for k in range(1, min(3, n - 1) + 1):
        if n - k not in subcluster_bounds:
            continue
        remaining_bound = F(subcluster_bounds[n - k])
        removed_edges = len(pairs) - comb(n - k, 2)
        for vertices in combinations(range(n), k):
            incident = sum(bool(mask >> e & 1) and (i in vertices or j in vertices)
                           for e, (i, j) in enumerate(pairs))
            lower = remaining_bound - removed_edges + (1 - tau) * incident
            if best is None or lower > best.certified_lower_bound:
                if aut_order is None:
                    aut_order = canonical(n, mask)[1]
                best = DeletionExclusion(mask, aut_order, vertices, incident, lower)
    return best


def filter_by_deletion(n, graphs, tau, U, subcluster_bounds):
    survivors, exclusions = [], []
    for graph in graphs:
        record = deletion_bound(n, graph.mask, tau, subcluster_bounds,
                                aut_order=graph.aut_order)
        if record is not None and record.certified_lower_bound > U:
            exclusions.append(record)
        else:
            survivors.append(graph)
    return tuple(survivors), tuple(exclusions)


@dataclass(frozen=True, slots=True)
class SubclusterProblem:
    """Covers a graph/box subproblem; dependencies identify uniform graph bounds."""

    model: BoxModelSpec
    dependencies: tuple[int, ...] = ()


@dataclass(frozen=True, slots=True)
class SubclusterBound:
    problem: SubclusterProblem
    certificate: dict | None
    lower: F | None
    vacuous: bool


def _check_subcluster(problem, known):
    n = problem.model.instance.n
    if problem.model.instance.is_stationary is not False:
        raise ValueError("subcluster bounds require nonstationary models")
    if any(k >= n or k not in known for k in problem.dependencies):
        raise ValueError("subcluster dependency must already be proved at a smaller size")


def _table_record(problem, certificate):
    from .relaxation_sdp import certificate_bound, check_support

    check_support(problem.model)
    if certificate is None:
        return SubclusterBound(problem, None, None, False)
    lower = certificate_bound(problem.model, certificate)
    if certificate["farkas"]:
        if lower <= 0:
            raise ValueError("vacuity requires strict positive Farkas margin")
        return SubclusterBound(problem, certificate, F(0), True)
    # Reserve the zero marker for a certified empty graph.
    return SubclusterBound(problem, certificate, min(lower, -F(1, 2**40)), False)


def _uniform_bound(records):
    if any(row.lower is None for row in records):
        return None
    nonempty = [row.lower for row in records if not row.vacuous]
    return min(nonempty) if nonempty else F(0)


def _size_groups(problems):
    by_size = {}
    for problem in problems:
        by_size.setdefault(problem.model.instance.n, []).append(problem)
    return sorted(by_size.items())


def _check_size_coverage(size, problems, known):
    instance = problems[0].model.instance
    if any(problem.model.instance != instance for problem in problems):
        raise ValueError("subcluster size has inconsistent instance data")
    from .relaxation_sdp import OrderInfeasible, initial_box, make_model, potential_for
    from .separation import _diameter_lower, _radial, star_budget

    potential = potential_for(instance)
    if instance.r_min >= 1 or instance.diameter < 1:
        raise ValueError("subcluster distance bounds must enclose the pair minimum")
    maximum = min(comb(size,2),(instance.U+comb(size,2))//(1-instance.tau))
    if maximum < 0:
        raise ValueError("energy ceiling is below the pairwise lower bound")
    active = []
    for problem in problems:
        _check_subcluster(problem,known)
        model = problem.model
        sources = {k:known[k] for k in problem.dependencies}
        lower = sources.get(size-1,-comb(size-1,2))
        if (_radial(potential,instance.r_min) <= star_budget(size,instance.U,lower) or
                _diameter_lower(size,potential,instance.diameter,sources) <= instance.U):
            raise ValueError("subcluster box lacks nonstationary separation and diameter bounds")
        if model.box != initial_box(instance,model.weak_mask):
            raise ValueError("subcluster table requires complete root boxes")
        try:
            expected = make_model(instance,model.weak_mask,is_stationary=False,order=model.order,
                                  symmetry=bool(model.stabilizer),sdp=bool(model.psd_cones),
                                  order_rlt=any(row.tag=="order_RLT" for row in model.inequalities))
        except OrderInfeasible as exc:
            raise ValueError("subcluster table models must have nonempty root boxes") from exc
        if model != expected:
            raise ValueError("subcluster table model differs from the certified row builder")
        active.append(Graph(model.weak_mask,canonical(size,model.weak_mask)[1]))
    verify_census(size,maximum,active)


def build_subcluster_table(problems, *, seconds=8):
    from .relaxation_sdp import solve

    known, rows = {}, []
    problems = tuple(problems)
    _check_table_family(problems)
    for size, group in _size_groups(problems):
        _check_size_coverage(size, group, known)
        section = []
        for problem in group:
            _check_subcluster(problem, known)
            result = solve(problem.model, seconds=seconds)
            certificate = result.certificate if result.status not in ("MaxTime", "MaxIterations") else None
            section.append(_table_record(problem, certificate))
        rows.extend(section)
        bound = _uniform_bound(section)
        if bound is not None:
            known[size] = min(bound, group[0].model.instance.U)
    return tuple(rows), known


def _check_table_family(problems):
    families = {(p.model.instance.d,p.model.instance.potential_kind,p.model.instance.rho)
                for p in problems}
    if len(families) > 1:
        raise ValueError("subcluster table cannot mix dimension or potential")


def verify_subcluster_table(records):
    assert_no_clarabel()
    known = {}
    records = tuple(records)
    _check_table_family(row.problem for row in records)
    for size, group in _size_groups(row.problem for row in records):
        _check_size_coverage(size, group, known)
        section = [row for row in records if row.problem.model.instance.n == size]
        for row in section:
            _check_subcluster(row.problem, known)
            if _table_record(row.problem, row.certificate) != row:
                raise ValueError("subcluster bound failed exact replay")
        bound = _uniform_bound(section)
        if bound is not None:
            known[size] = min(bound, group[0].model.instance.U)
    assert_no_clarabel()
    return known


def planar_strong_graph_obstruction(n: int, weak_mask: int, r_min: F, strong_upper: F):
    """Return a 2D obstruction when strong edges are shorter than sqrt(2)*r_min."""
    pairs = edges(n)
    if weak_mask < 0 or weak_mask.bit_length() > len(pairs) or not 0 < r_min <= strong_upper:
        raise ValueError("invalid graph or strong-edge radius")
    if strong_upper**2 >= 2*r_min**2:
        return None
    adjacency = [0]*n
    strong_count = len(pairs)-weak_mask.bit_count()
    for e,(i,j) in enumerate(pairs):
        if not weak_mask >> e & 1:
            adjacency[i] |= 1 << j
            adjacency[j] |= 1 << i
    # A convex quadrilateral has an angle >= 90 degrees, opposite one
    # diagonal of length >= sqrt(2)*r_min. Thus strong segments do not cross.
    if n >= 3 and strong_count > 3*n-6:
        return ("planar_edge_count",strong_count)
    for i,neighbors in enumerate(adjacency):
        # Nine neighbors imply a gap <= 40 degrees. In [r_min,sqrt(2)*r_min]
        # the largest squared chord is at a radial corner and is < r_min**2.
        if neighbors.bit_count() > 8:
            return ("planar_degree",i,neighbors.bit_count())
    for vertices in combinations(range(n),4):
        if all(adjacency[i] >> j & 1 for i,j in combinations(vertices,2)):
            # A nonconvex four-clique would have a point with two other
            # vertices subtending >= 120 degrees, or have three collinear.
            return ("planar_four_clique",vertices)
    return None
