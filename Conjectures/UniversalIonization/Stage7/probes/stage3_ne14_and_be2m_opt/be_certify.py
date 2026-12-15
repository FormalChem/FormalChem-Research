"""Rational bounds for the screened base and unlifted symmetry sectors."""

import json
import resource
import time
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, floor
from pathlib import Path

from be_probe import R, Z, N, radial, sector
from probe_screened_bf import inertia, residual_floor, sqrt_bounds

HERE = Path(__file__).resolve().parent
SCALE = 10**15
PI_LO, PI_HI = Q(333, 106), Q(355, 113)


def field_enclosure(a, model, parameters):
    if model == "plummer":
        (q, b), = parameters
        bins = 64
        # Integrate the piecewise linear interpolant against 3t²/a³.
        weights = [0]*(bins+1)
        for j in range(bins):
            weights[j] += Q(6*j*j+4*j+1, 4*bins**3)
            weights[j+1] += Q(6*j*j+8*j+3, 4*bins**3)
        assert sum(weights) == 1
        mesh = [a*j/bins for j in range(bins+1)]
        curvature = 2*q/b**3
        error = curvature*(a/bins)**2/8

        def box(r):
            lo = hi = 0
            for t, mass in zip(mesh, weights):
                minus_lo, minus_hi = sqrt_bounds(b*b+(r-t)**2)
                plus_lo, plus_hi = sqrt_bounds(b*b+(r+t)**2)
                lo += floor(SCALE * 2*q*mass/(plus_hi+minus_hi))
                hi += ceil(SCALE * 2*q*mass/(plus_lo+minus_lo))
            return Q(lo, SCALE)-error, Q(hi, SCALE)+error

        background = (3*PI_LO*q*q/(32*b), 3*PI_HI*q*q/(32*b))
    else:
        radii, masses = parameters
        curvature = Q(2)/a**3*N

        def primitive(t):
            if t < a:
                return t*t*(3/(4*a) - t*t/(8*a**3))
            return t - 3*a/8

        def box(r):
            lo = hi = 0
            for s, mass in zip(radii, masses):
                if r:
                    term = (primitive(r+s)-primitive(abs(r-s)))/(2*r*s)
                else:
                    term = (3/a-s*s/a**3)/2 if s < a else 1/s
                lo += floor(SCALE*mass*term)
                hi += ceil(SCALE*mass*term)
            return Q(lo, SCALE), Q(hi, SCALE)

        terms = [SCALE*p*q/(2*max(r,s)) for p,r in zip(masses,radii) for q,s in zip(masses,radii)]
        background = Q(sum(map(floor, terms)), SCALE), Q(sum(map(ceil, terms)), SCALE)
    return box, curvature, tuple(v+Q(3*N, 5)/a for v in background)


def dyadic_nodes(subdivisions):
    nodes = [Q(0), Q(1, 4096)]
    while nodes[-1] < R:
        start = nodes[-1]
        width = min(2*start, R) - start
        nodes.extend(start + width*j/subdivisions for j in range(1, subdivisions+1))
    return nodes


def pieces(grid, fields, curvature, ell, upper):
    angular = Q(ell*(ell+1), 2)
    result = []
    for left, right, w_left, w_right in zip(grid, grid[1:], fields, fields[1:]):
        h = right - left
        if not left:
            result.append((h, angular/h - Q(Z,2) + w_left[1]*h/3, None))
            continue
        mid = (left+right)/2
        error = curvature*h*h/8
        bounds = []
        for r, w in ((left, w_left), (right, w_right)):
            if upper:
                # Angular chord and tangent to the concave nuclear potential.
                v = angular/r**2 - Z/mid + (r-mid)*Z/mid**2 + w[1] + error
            else:
                # Angular tangent and chord of the nuclear potential.
                v = angular/mid**2 - (r-mid)*2*angular/mid**3 - Z/r + w[0] - error
            bounds.append(v)
        result.append((h, 1/(2*h), bounds))
    return result


def sturm_count(parts, threshold, upper):
    diagonal = [[0, 0] for _ in range(len(parts)+1)]
    h, first, _ = parts[0]
    if upper:
        edge = 1/(2*h) + first - threshold*h/3
    else:
        edge = (Q(1, 2)-Z*h-max(threshold, 0)*h*h/2)/h
        assert edge > 0
    diagonal[1] = [floor(SCALE*edge), ceil(SCALE*edge)]
    off = []
    for i, (h, kinetic, endpoints) in enumerate(parts[1:], 1):
        left, right = (v-threshold for v in endpoints)
        if not upper:
            bound = max(abs(left), abs(right))
            eps = max(Q(1, 2000), bound*h*h)
            assert bound*(1+1/eps)*h*h < Q(9, 2)
            # Cauchy's inequality for cross terms and Dirichlet bubble Poincare.
            left -= eps*bound
            right -= eps*bound
        for j, mass in ((i, h*(3*left+right)/12), (i+1, h*(left+3*right)/12)):
            value = SCALE*(kinetic+mass)
            diagonal[j][0] += floor(value)
            diagonal[j][1] += ceil(value)
        value = SCALE*(h*(left+right)/12-kinetic)
        off.append((floor(value), ceil(value)))
    return inertia(diagonal[1:-1], off[:-1])


def verify_level(parts, j, estimate, upper):
    sign = 1 if upper else -1
    threshold = Q(round(estimate*1000), 1000)
    step = Q(1, 1000)
    for _ in range(12):
        index = sturm_count(parts, threshold, upper)
        if (index > j) == upper:
            break
        threshold += sign*step
        step *= 2
    else:
        raise ArithmeticError((j, estimate, upper))
    other = threshold-sign*step/2
    while abs(threshold-other) > Q(1, 10000):
        mid = (threshold+other)/2
        mid_index = sturm_count(parts, mid, upper)
        if (mid_index > j) == upper:
            threshold, index = mid, mid_index
        else:
            other = mid
    return threshold, index


def close_parameters(row):
    if row["model"] == "plummer":
        return tuple(tuple(Q(str(v)) for v in shell) for shell in row["parameters"])
    radii, masses = row["parameters"]
    radii = [Q(round(x*10**8), 10**8) for x in radii]
    masses = [Q(round(x*10**12), 10**12) for x in masses]
    for start in range(0, len(masses), 12):
        largest = max(range(start, start+12), key=masses.__getitem__)
        masses[largest] += 2-sum(masses[start:start+12])
    assert sum(masses) == N and min(masses) >= 0
    return radii, masses


def certify(row, subdivisions=96):
    model, a = row["model"], Q(str(row["a"]))
    params = close_parameters(row)
    box, curvature, (constant_lo, constant_hi) = field_enclosure(a, model, params)
    grid = dyadic_nodes(subdivisions)
    boxes = [box(r) for r in grid]
    fd, _ = radial(float(a), row["parameters"], model, 6000)
    witnesses = row["finite_difference"][-1]["excluded_sectors"]
    test = [(0, ell, j, m, spin)
            for ell, retained in ((0, 3), (1, 2)) for j in range(retained)
            for m in range(-ell, ell+1) for spin in range(2)]
    test_valence = [orbital for orbital in test if orbital[1:3] != (0, 0)]
    allowed = {"full_sp": {sector(det) for det in combinations(test, N)},
               "paired_core_sp": {sector(det) for det in combinations(test_valence, N-2)}}
    occupations = {}
    for key, witness in witnesses.items():
        valence = [tuple(entry) for entry in witness["valence"]]
        assert len({entry[1:] for entry in valence}) == N-2
        assert all((ell, j) != (0, 0) and 0 <= j < 4 and abs(m) <= ell and s in (0,1)
                   for _,ell,j,m,s in valence)
        assert sector(valence) == tuple(witness["sector"]) and sector(valence) not in allowed[key]
        occupations[key] = [(0,0)]*2 + [(ell,j) for _,ell,j,_,_ in valence]
    levels = {}
    for upper in (False, True):
        requests = sorted({orbital for det in occupations.values() for orbital in det}) if upper else [(0, 0), (0, 1), (0, 2), (1, 0)]
        for ell in sorted({ell for ell, _ in requests}):
            cells = pieces(grid, boxes, curvature, ell, upper)
            for l, j in requests:
                if l != ell:
                    continue
                threshold, index = verify_level(cells, j, fd[ell][j], upper)
                levels[(upper,ell,j)] = (threshold, index)
    # Ordering and angular comparison bound all omitted levels by these floors.
    s_lower = [levels[False,0,j][0] for j in range(3)]
    p_lower = levels[False,1,0][0]
    base = sum(sorted([v for v in s_lower for _ in range(2)] + [p_lower]*N)[:N])-constant_hi
    # V_res is central and spin independent, so V_res times any test state
    # still has its original (M_L, 2 M_S, parity). The missing-sector trial
    # therefore has zero correction for the entire direct inner projection.
    ceilings = {key: sum(levels[True,l,j][0] for l,j in det)-constant_lo
                for key, det in occupations.items()}
    output = dict(label=row["label"], a=str(a), parameters=[[str(v) for v in group] for group in params],
                  subdivisions=subdivisions, constant_bounds=[str(constant_lo), str(constant_hi)],
                  radial_sturm=[dict(ell=l, radial_index=j, side="upper" if upper else "lower",
                                     threshold=str(e), negative_index=index)
                                for (upper,l,j),(e,index) in levels.items()],
                  screened_base_and_direct_BF_lower=str(base),
                  screened_base_and_direct_BF_lower_Ha=float(base),
                  direct_BF_upper={key: dict(rational=str(value), Ha=float(value),
                                            occupation=occupations[key],
                                            sector=witnesses[key]["sector"])
                                   for key,value in ceilings.items()})
    if row["label"] == "prior_plummer":
        floor_all = residual_floor(a, params)
        far_lower = constant_lo - N*box(Q(10))[1] + Q(N*(N-1), 4*R)
        output.update(residual_tail_floor=str(floor_all), residual_tail_floor_Ha=float(floor_all),
                      residual_when_all_radii_at_least_10_lower=str(far_lower),
                      residual_when_all_radii_at_least_10_lower_Ha=float(far_lower))
    return output


def main():
    start = time.monotonic()
    numerical = json.loads((HERE/"be2m_results.json").read_text())
    rows = []
    for row in numerical["backgrounds"]:
        result = certify(row)
        rows.append(result)
        print(result["label"], result["screened_base_and_direct_BF_lower_Ha"], {k:v["Ha"] for k,v in result["direct_BF_upper"].items()},
              flush=True)
        (HERE/"be2m_rational.json").write_text(json.dumps(
            dict(rows=rows, seconds=time.monotonic()-start,
                 peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss), indent=2) + "\n")


if __name__ == "__main__":
    main()
