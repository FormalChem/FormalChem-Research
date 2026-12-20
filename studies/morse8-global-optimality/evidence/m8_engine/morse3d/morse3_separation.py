"""Conditional exact separation for stationary 3D Morse M8(3) below a witness.

Write AB for a closest pair, r=AB, and R for the six remaining points.
Set u=exp(3(1-s)), f=u(u-1), V=(u-1)^2-1 and W=V+sigma*s*f.
Since V'=-6*f, the dilation virial gives E=sum W at stationarity.

On R the radial comparison W(s)>=c*V(kappa*s)-delta costs 15*delta.
Insert in kappa*R either of the two scaled points at fractions theta and
1-theta along AB. Each seven-point energy is >= L7. Average these two
inequalities to bound the background by c*L7-15*delta minus the average
of the twelve newly introduced pair energies times c.

Orient the AB axis from A to B. For a third point, label a<=b its distances
to the endpoints, x=a/r, t=(b-a)/r, z=x+t, h=(1-t*(2*x+t))/2. Its axial
coordinate from the nearer endpoint in this orientation is r*h. The
difference of the projected endpoint forces (in units of 6) is
2*f(r)+sum(h*f(a)/x+(1-h)*f(b)/z)=0. Adding a multiple of this identity
and enclosing one triangle at a time gives the lower bound in triangle().
The expression is symmetric under exchanging the two endpoints. It covers
the six physical triangles even when their individual minimizers differ.

The survey supplies numerical L5,L6,L7 hypotheses, never proofs of them.
prove_separation(tau, subcluster_bounds) and replay(certificate, bounds)
accept external global bounds. The M8 upper bound has a rational witness.
"""

import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from math import comb
import os
from pathlib import Path
from random import Random
import subprocess
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core.schema import NoClarabel, assert_no_clarabel
from core.interval160 import BITS, Interval as I
from core.potentials import MorseSpec
from core.separation import _diameter_lower, _strict_root_bound, exact_diameter, star_budget

POT = MorseSpec(3)
SCHEMA = "morse3-m8-virtual-seven-v1"
SURVEY = HERE.parent / "recon" / "landscape_survey.json"
RESULTS = HERE / "results_m8_sep_probe"
TAUS = (F(1, 10), F(1, 5), F(3, 10))
PARAMS = dict(sigma="3/10", c="51/50", kappa="23/24", delta="1/500",
              theta="3/10", axial_weight="1")
ZERO = I.rational(0)
ONE = I.rational(1)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def survey_inputs():
    rows = {entry["n"]: entry["minimum"] for entry in json.loads(SURVEY.read_text())["morse_3d"]
            if entry["rho"] == 3}
    bounds = {4: F(-6)}
    for k in (5, 6, 7):
        energy = F(rows[k]["energy_extended_precision"])
        bounds[k] = F((10**6 * energy).__floor__(), 10**6) - F(1, 10000)
    return bounds, rows[8]["coordinates_extended_precision"]


def read_bounds(mapping):
    bounds = {int(k): F(v) for k, v in mapping.items()}
    require(all(1 <= k <= 7 and v <= 0 for k, v in bounds.items()), "invalid subcluster bounds")
    return {k: max(F(-comb(k, 2)), bounds.get(k, F(-comb(k, 2)))) for k in range(1, 8)}


def witness_ceiling(points):
    require(len(points) == 8 and all(len(p) == 3 for p in points), "expected eight 3D points")
    points = [tuple(map(F, p)) for p in points]
    upper = F(0)
    for p, q in combinations(points, 2):
        squared = sum((x-y)**2 for x, y in zip(p, q))
        upper += POT.energy_interval(I.rational(squared)).bounds()[1]
    return F((upper * 10**9).__ceil__(), 10**9)


def split_cover(box, estimate, threshold, weights, budget, *, on_split=None):
    """Bisect the closed box deterministically and require a strict lower bound on each leaf."""
    stack = [box]
    leaves = 0
    weakest = None
    while stack:
        cell = stack.pop()
        value = estimate(*cell)
        if value > threshold:
            weakest = value if weakest is None else min(weakest, value)
            leaves += 1
            continue
        axis = max(range(len(cell)), key=lambda i: (cell[i].hi-cell[i].lo)*weights[i])
        interval = cell[axis]
        middle = (interval.lo + interval.hi)//2
        if not interval.lo < middle < interval.hi or leaves + len(stack) >= budget:
            raise ValueError(f"interval cover unresolved at {cell}")
        left = I(interval.lo, middle)
        right = I(middle, interval.hi)
        children = tuple(cell[:axis] + (part,) + cell[axis+1:] for part in (left, right))
        if on_split is not None:
            on_split(cell, axis, middle, children)
        stack.extend(children)
    return {"leaves": leaves, "minimum_leaf_lower": str(F(weakest, 1 << BITS))}


@lru_cache(maxsize=65536)
def grid_u(index):
    return POT._u(I.rational(F(index, 1 << 16)))


def radial_u(s):
    # Outward radius quantization only for cache reuse. exp is decreasing in s.
    shift = BITS-16
    return I(grid_u(-((-s.hi) >> shift)).lo, grid_u(s.lo >> shift).hi)


def vf(s):
    u = radial_u(s)
    return (u-ONE).square()-ONE, u*(u-ONE)


def radial_comparison(rlo, params, *, on_split=None):
    sigma, c, kappa, delta = (F(params[k]) for k in ("sigma", "c", "kappa", "delta"))
    require(sigma >= 0 and c > 0 and kappa > 0 and delta >= 0, "invalid comparison parameters")
    tail = F(5)
    # V(kappa*s)<=0 in the tail. (2+sigma*s)u(s) is decreasing for s>=5.
    require(kappa*tail >= 1 and (2+sigma*tail)*POT._u(I.rational(tail)).bounds()[1] <= delta,
            "inconclusive tail")
    si, ci, ki, di = map(I.rational, (sigma, c, kappa, delta))

    def difference(s):
        v, f = vf(s)
        return (v+si*s*f-ci*vf(ki*s)[0]+di).lo

    cover = split_cover((I.rational(rlo, tail),), difference, 0, (1,), 100000, on_split=on_split)
    return {**cover, "tail_start": str(tail)}


def triangle_cover(rlo, target, diameter, U, L7, params, *, on_split=None):
    si, ci, ki, di, th, weight = (I.rational(F(params[k])) for k in
                                    ("sigma", "c", "kappa", "delta", "theta", "axial_weight"))
    require(0 <= F(params["theta"]) <= 1, "virtual point outside segment")
    bg = ci*I.rational(L7)-15*di
    offset = th*(ONE-th)

    def triangle(r, x, t):
        z = x+t
        diff = t*(2*x+t)
        h = (ONE-diff).half()
        a, b = r*x, r*z
        v0, f0 = vf(r)
        va, fa = vf(a)
        vb, fb = vf(b)
        # Squared distances to convex combinations of A and B, in units of r^2.
        common = x.square()-offset
        near = ki*r*(common+th*diff).sqrt()
        far = ki*r*(common+(ONE-th)*diff).sqrt()
        artificial = (vf(near)[0]+vf(far)[0]).half()
        axial = (h/x)*fa+((ONE-h)/z)*fb
        single = va+vb+si*(a*fa+b*fb)+weight*axial-ci*artificial
        return (bg+v0+(si*r+2*weight)*f0+6*single).lo

    return split_cover((I.rational(rlo, target), I.rational(1, diameter/rlo),
                        I.rational(0, 1)), triangle, I.rational(U).hi, (5, 1, 1), 2000000, on_split=on_split)


def proof_record(tau, bounds, points):
    tau = F(tau)
    require(0 < tau < 1, "invalid tau")
    U = witness_ceiling(points)
    short = POT.short_root_bracket(-tau).bounds()[1]
    target = F((short*10000).__floor__()+1, 10000)
    level = star_budget(8, U, bounds[7])
    rlo = _strict_root_bound(POT, level, 10000)
    require(0 < rlo < 1 and POT._radial_energy(I.rational(rlo)).bounds()[0] > level,
            "star energy does not prove the initial radius")
    D = exact_diameter(8, POT, U, bounds[7], bounds[6])
    require(D is not None and _diameter_lower(8, POT, D, bounds) > U, "diameter not certified")
    params = PARAMS.copy()
    radial = radial_comparison(rlo, params)
    if rlo < target:
        triangles = triangle_cover(rlo, target, D, U, bounds[7], params)
    else:
        triangles = {"leaves": 0, "reason": "initial star bound suffices"}
    return {"schema": SCHEMA, "dimension": 3, "n": 8, "rho": "3", "tau": str(tau),
            "scope": "stationary configurations with energy <= energy_upper",
            "hypothesis": "global subcluster energy lower bounds in R^3 at rho=3",
            "subcluster_bounds": {str(k): str(v) for k, v in bounds.items()},
            "witness": points, "energy_upper": str(U), "initial_star_radius": str(rlo),
            "diameter": str(D), "r_min": str(max(target, rlo)), "short_root_upper": str(short),
            "parameters": params, "radial_comparison": radial, "triangle_cover": triangles}


def prove_separation(tau, subcluster_bounds):
    """Build a certificate conditional on the given global subcluster energy floors."""
    _, points = survey_inputs()
    return proof_record(tau, read_bounds(subcluster_bounds), points)


def replay(certificate, subcluster_bounds):
    """Check the supplied radii and parameters directly, without running the prover's searches."""
    assert_no_clarabel()
    row = certificate
    require((row["schema"], row["dimension"], row["n"], row["rho"]) == (SCHEMA, 3, 8, "3"),
            "unsupported instance")
    require(row["scope"] == "stationary configurations with energy <= energy_upper" and
            row["hypothesis"] == "global subcluster energy lower bounds in R^3 at rho=3",
            "theorem scope mismatch")
    bounds = read_bounds(subcluster_bounds)
    require(row["subcluster_bounds"] == {str(k): str(v) for k, v in bounds.items()},
            "external lower bounds do not match this certificate")
    U = F(row["energy_upper"])
    require(witness_ceiling(row["witness"]) == U, "witness upper bound mismatch")
    rlo, target, D, short, tau = (F(row[key]) for key in
        ("initial_star_radius", "r_min", "diameter", "short_root_upper", "tau"))
    require(0 < tau < 1 and 0 < rlo <= target < 1 and D >= 1, "invalid radii or threshold")
    require(short == POT.short_root_bracket(-tau).bounds()[1] and short < target,
            "target does not strictly exceed the short root")
    require(POT._radial_energy(I.rational(rlo)).bounds()[0] > star_budget(8, U, bounds[7]),
            "invalid initial radius")
    require(_diameter_lower(8, POT, D, bounds) > U, "invalid diameter")
    params = row["parameters"]
    require(radial_comparison(rlo, params) == row["radial_comparison"], "radial cover mismatch")
    triangles = (triangle_cover(rlo, target, D, U, bounds[7], params) if target > rlo
                 else {"leaves": 0, "reason": "initial star bound suffices"})
    require(triangles == row["triangle_cover"], "triangle cover mismatch")
    assert_no_clarabel()
    return row


def pressure_test(cert, count=2048):
    """Compare distance formulas with Cartesian forces on physical, off-equilibrium triangles."""
    rng = Random(81303)
    sigma, c, kappa, delta, theta, weight = (F(cert["parameters"][key]) for key in
        ("sigma", "c", "kappa", "delta", "theta", "axial_weight"))
    lo, hi, D = map(F, (cert["initial_star_radius"], cert["r_min"], cert["diameter"]))
    e = (F(3, 5), F(4, 5), F(0))
    p = (F(4, 7), F(-3, 8), F(5, 9))

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y, strict=True))

    def difference(x, y):
        return tuple(a-b for a, b in zip(x, y, strict=True))

    def check_equal(lhs, rhs):
        residual = lhs-rhs
        require(residual.lo <= 0 <= residual.hi, "physical identity mismatch")

    def exact_pair(s):
        u = POT._u(s)
        return (u-ONE).square()-ONE, u*(u-ONE)

    def check_comparison(s, v, f):
        scaled = exact_pair(kappa*s)[0]
        require((v+sigma*s*f-c*scaled+delta).lo >= 0, "physical radial comparison failed")

    tested = 0
    while tested < count:
        r = lo+(hi-lo)*F(rng.randrange(4097), 4096)
        axial = r*F(rng.randrange(-8192, 2049), 4096)
        transverse = F(rng.randrange(-4096, 4097), 2048)
        height = F(rng.randrange(1, 4097), 2048)
        q = tuple(a+r*d for a, d in zip(p, e))
        x = (p[0]+axial*e[0]-transverse*e[1],
             p[1]+axial*e[1]+transverse*e[0], p[2]+height)
        points = (p, q, x)
        squared = []
        for i, j in combinations(range(3), 2):
            d = difference(points[i], points[j])
            squared.append(dot(d, d))
        if min(squared) < r*r or max(squared) > D*D:
            continue
        forces = [[ZERO]*3 for _ in points]
        radii, energies, force_factors = [], [], []
        for (i, j), s2 in zip(combinations(range(3), 2), squared, strict=True):
            s = I.rational(s2).sqrt()
            v, f = exact_pair(s)
            check_comparison(s, v, f)
            radii.append(s)
            energies.append(v)
            force_factors.append(f)
            for axis, component in enumerate(difference(points[i], points[j])):
                pair_force = component*f/s
                forces[i][axis] += pair_force
                forces[j][axis] -= pair_force

        central, a, b = radii
        f0, fa, fb = force_factors
        h = (a.square()+central.square()-b.square())/(2*central.square())
        check_equal(dot(radii, force_factors), sum(dot(pos, g) for pos, g in zip(points, forces)))
        axial_force = 2*f0+central*(h*fa/a+(ONE-h)*fb/b)
        check_equal(axial_force, dot(difference(forces[1], forces[0]), e))
        t = (b-a)/central
        diff = t*(2*a/central+t)
        check_equal(h, (ONE-diff).half())
        virtual_energy = ZERO
        for fraction in (theta, 1-theta):
            anchor = tuple(pi+fraction*(qi-pi) for pi, qi in zip(p, q))
            disp = difference(x, anchor)
            distance = kappa*I.rational(dot(disp, disp)).sqrt()
            model = kappa*central*((a/central).square()
                                   - fraction*(1-fraction)+fraction*diff).sqrt()
            check_equal(distance, model)
            virtual_energy += exact_pair(distance)[0]

        physical_bound = (c*F(cert["subcluster_bounds"]["7"])-15*delta
                          + energies[0]+sigma*central*f0+2*weight*f0
                          + 6*(energies[1]+energies[2]+sigma*(a*fa+b*fb)
                               + weight*(axial_force-2*f0)-c*virtual_energy.half()))
        if cert["triangle_cover"]["leaves"]:
            require(physical_bound.bounds()[0] > F(cert["energy_upper"]), "triangle bound failed")
        tested += 1

    for i in range(65):
        s = I.rational(5+F(i, 4))
        check_comparison(s, *exact_pair(s))
    return {"physical_triangles": tested, "radial_comparisons": 3*tested+65,
            "virial_identities": tested, "axial_force_identities": tested,
            "virtual_distances": 2*tested, "violations": 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--replay", type=Path, metavar="CERTIFICATE")
    parser.add_argument("--bounds", type=Path, help="JSON object of externally supplied global bounds")
    parser.add_argument("--output-dir", type=Path, default=RESULTS)
    args = parser.parse_args()
    sys.meta_path.insert(0, NoClarabel())
    assert_no_clarabel()
    if args.bounds:
        bounds = json.loads(args.bounds.read_text(), parse_float=F)
        source = "caller-supplied global lower bounds"
    else:
        bounds = survey_inputs()[0]
        source = "survey-based hypotheses for L5,L6,L7; L4=-6 from pair floors"
    if args.replay:
        started = monotonic()
        cert = replay(json.loads(args.replay.read_text()), bounds)
        proof_seconds = monotonic()-started
        pressure = pressure_test(cert)
        assert_no_clarabel()
        print(json.dumps({"certificate": args.replay.name, "tau": cert["tau"],
                          "r_min": cert["r_min"], "diameter": cert["diameter"],
                          "short_root_upper": cert["short_root_upper"], "bounds_origin": source,
                          "proof_replay_seconds": round(proof_seconds, 6),
                          "replay_with_pressure_seconds": round(monotonic()-started, 6),
                          "pressure": pressure, "clarabel_imported": False,
                          "violations": 0, "failures": 0}))
        return

    args.output_dir.mkdir(parents=True, exist_ok=True)
    reports = []
    thread_env = {key: "1" for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
                                       "MKL_NUM_THREADS", "RAYON_NUM_THREADS")}
    for tau in TAUS:
        cert = prove_separation(tau, bounds)
        path = args.output_dir / f"m8_rho3_tau_{int(100*tau):02d}.json"
        path.write_text(json.dumps(cert, indent=2)+"\n")
        command = [sys.executable, "-B", str(Path(__file__).resolve()), "--replay", str(path)]
        if args.bounds:
            command += ["--bounds", str(args.bounds)]
        started = monotonic()
        child = subprocess.run(command, stdout=subprocess.PIPE, text=True, check=True,
                               env=os.environ | thread_env)
        report = json.loads(child.stdout)
        report["subprocess_wall_seconds"] = round(monotonic()-started, 6)
        reports.append(report)
        print(json.dumps(report), flush=True)
    log = {"parameters": PARAMS, "independent_python_processes": len(reports),
           "bounds_origin": source, "replays": reports,
           "clarabel_imported": False, "violations": 0, "failures": 0}
    (args.output_dir / "replay_log.json").write_text(json.dumps(log, indent=2)+"\n")


if __name__ == "__main__":
    main()
