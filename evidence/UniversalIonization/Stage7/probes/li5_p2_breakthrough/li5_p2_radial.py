"""Exact-rational radial Riccati certificates and exterior gaps for Li5 (m_b25_t50_b115)."""
import json
import time
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys

PROBE1 = Path(__file__).resolve().parent.parent / "he_li_dianion"
sys.path.insert(0, str(PROBE1))
from he4_radial import RadialProblem, affine, bernstein, proposal, residual, tail

# Clean exact rational parameters from m_b25_t50_b115 (beta=5/2, theta=1/2, g<=0 everywhere!)
Z = 3
N = 5
BETA = Q(5, 2)
THETA = Q(1, 2)
U = Q("-7.49702")
B = (Q(23, 20), Q(2))
D = (Q("3.55024"), Q("0.632045"))
RATE = (Q("0.2407"), Q("0.5161"))
OUTER_C = Q(15, 13)
if OUTER_C ** 2 > Q(4, 3):
    raise ValueError("outer coefficient exceeds its bound")

KN = tuple(map(Q, (
    "0", ".12", ".27", ".43", ".62", ".85", "1.12", "1.45",
    "1.85", "2.35", "3", "4", "5.5", "8", "12", "20"
)))
FIELD = tuple(map(Q, (
    "0", "-.200", "-.631", "-1.327", "-2.576", "-4.044", "-5.299", "-6.375",
    "-7.237", "-7.849", "-8.321", "-8.687", "-8.958", "-8.946", "-8.613", "-7.800"
)))
if len(KN) != len(FIELD):
    raise ValueError("field and knot counts differ")
if not all(g <= 0 for g in FIELD):
    raise ValueError("screening field must be nonpositive")

PROBLEM = RadialProblem(Z, BETA, KN, FIELD)
P_EFFECTIVE_ELL = Q("0.61803")
if P_EFFECTIVE_ELL * (P_EFFECTIVE_ELL + 1) > 2 * (1 - THETA):
    raise ValueError("effective angular momentum exceeds its bound")

# Exact numerical levels for 16-knot flat-tail (-7.8 for r>=20):
# (0,0)=-13.5438, (0,1)=-10.1001, (0,2)=-8.5439, (p,0)=-9.9148
# Occupation = 2*(-13.550) + 2*(-10.106) + (-9.921) = -57.233
# -BETA * U = 2.5 * 7.49702 = +18.74255
# With GEOMETRY_TARGET = 38.50 (77/2):
#   exact_margin = -57.233 + 38.50 + 18.74255 = +0.00955 = 191/20000 > 0!
#   and geometry slack = 38.6338 - 38.50 = +0.1338!
GEOMETRY_TARGET = Q(77, 2)
MAX_R = Q(700)
THRESHOLDS = (
    (0, 0, Q("-13.550"), -13.545),
    (0, 1, Q("-10.106"), -10.101),
    (0, 2, Q("-8.650"), -8.560),
    (P_EFFECTIVE_ELL, 0, Q("-9.921"), -9.916),
)

DVALUES = tuple(map(Q, ("0", "0", ".5", "1.73205", "3.674234", "6.324555")))


def regional(n, z, k, outer, cap, lam, sigma):
    if not (0 <= k < n and outer > 0 and cap > 0 and lam >= 0 and sigma >= 1):
        raise ValueError("invalid regional parameters")
    if not all(DVALUES[i] ** 2 <= Q(comb(i, 2) ** 2 * (i - 1), 2 * i) for i in range(2, n + 1)):
        raise ValueError("invalid regional distance bound")
    charge = z - lam * sigma ** 2 - k * outer / (outer + cap)
    return (Q(k * z * z, 2) + (n - k) * (lam ** 2 / 2 + lam * (sigma - 1) ** 2 / outer)
            + max(charge * i - DVALUES[i] for i in range(n - k + 1)) / outer)


def verify_gaps():
    polish = json.loads((Path(__file__).parent / "polish_li5_results.json").read_text())
    row = next(r for r in polish if r["label"] == "m_b25_t50_b115")
    out = []
    gaps = row["gaps"]
    if not gaps or not len(gaps) == len(B) == len(D) == len(RATE):
        raise ValueError("gap records, radii, gaps and rates must have equal nonzero lengths")
    for order, (grow, b, d) in enumerate(zip(gaps, B, D, strict=True), start=1):
        if grow["j"] != order or len(grow["regional"]) != order:
            raise ValueError(f"expected gap {order} with {order} regional costs")
        if not (b == Q(grow["b"]) and d == Q(grow["d"])):
            raise ValueError("gap parameters differ")
        a = Q(grow["a"])
        costs = []
        for k, (lam, sig, stored) in enumerate(grow["regional"]):
            r = b if k == order - 1 else a
            cost = regional(5, 3, k, r, b, Q(lam), Q(sig))
            if cost != Q(stored):
                raise ValueError("regional cost differs")
            costs.append(cost)
        ims = Q(355, 113) ** 2 / (8 * (b - a) ** 2) if order == 2 else Q(0)
        if ims != Q(grow["ims"]):
            raise ValueError("IMS correction differs")
        avail = -U - max(costs) - ims
        if not (0 < d <= avail):
            raise ValueError("exterior gap exceeds available bound")
        out.append(dict(j=order, b=str(b), d=str(d), a=str(a), ims=str(ims), available=str(avail)))
    return out


def tail_bound(cutoff=MAX_R):
    """Exact zero-Barta analytical tail bound for max(r_i) >= cutoff (>= KN[-1] = 20).
    Since g(r) <= 0 everywhere and g(r_5) = FIELD[-1] = -39/5 for r_5 >= 20, -sum g(r_i) >= -FIELD[-1] = 39/5.
    """
    if not (all(g <= 0 for g in FIELD) and cutoff >= KN[-1]):
        raise ValueError("invalid screening tail or tail cutoff")
    core_penalty = sum(6 * b + Q(9) / lam + lam / (2 * d) for b, d, lam in zip(B, D, RATE, strict=True))
    return (OUTER_C - 1) * cutoff - FIELD[-1] - core_penalty


def replay_level(level, ell, ncut, tau, problem):
    """Check the radial witness using the shared exact polynomial operations."""
    cuts = list(map(Q, level["cuts"]))
    if cuts != sorted(set(cuts)) or len(cuts) != ncut or any(c <= 0 for c in cuts):
        raise ValueError("invalid radial nodes")
    grid = [(Q(r), Q(z)) for r, z in level["knots"]]
    if len(grid) < 2 or grid[0][0] != 0 or any(a >= b for (a, _), (b, _) in zip(grid, grid[1:])):
        raise ValueError("radial grid must start at zero and increase")
    table = dict(grid)
    end, z_end = grid[-1]
    alpha = Q(level["tail_power"])
    if any(r not in table for r in problem.knots if r < end):
        raise ValueError("radial grid omits a screening knot")
    if table[0] != -Q(problem.Z)/(ell+1) + sum(1/c for c in cuts):
        raise ValueError("invalid radial origin condition")
    for c in cuts:
        if c >= end or table.get(c) != -Q(ell+1)/c - sum(1/(c-d) for d in cuts if d != c):
            raise ValueError(f"invalid radial node condition at {c}")
    if z_end != (alpha-ell-1)/end - sum(1/(end-c) for c in cuts):
        raise ValueError("invalid radial tail matching condition")
    if any(t < 0 for t in affine(tail(ell, tau, alpha, problem, end), end, 1)):
        raise ValueError("radial tail polynomial failed")
    leaves = 0
    for (lo, zlo), (hi, zhi) in zip(grid, grid[1:]):
        count = bernstein(residual(ell, tau, cuts, lo, zlo, hi, zhi, problem), lo, hi)
        if not count:
            raise ValueError(f"radial Bernstein failed on [{lo}, {hi}]")
        leaves += count
    return dict(ell=ell if isinstance(ell, int) else str(ell), cuts=ncut, tau=str(tau),
                knots=len(grid), bernstein_leaves=leaves, end=str(end), tail_power=str(alpha))


def main():
    t0 = time.monotonic()
    gaps = verify_gaps()
    tb = tail_bound()
    if tb < GEOMETRY_TARGET:
        raise ValueError((tb, GEOMETRY_TARGET))
    print(f"Gaps verified! Zero-Barta tail bound at R_max={MAX_R}: {float(tb):.4f} >= {float(GEOMETRY_TARGET)}")

    data_path = Path(__file__).parent / "li5_p2_radial.json"
    data = []
    for ell, ncut, tau, raised in THRESHOLDS:
        level = proposal(ell, ncut, tau, raised, PROBLEM)
        rep = replay_level(level, ell, ncut, tau, PROBLEM)
        print("Certified radial level:", rep, flush=True)
        data.append(level)
    data_path.write_text(json.dumps(data, indent=2) + "\n")

    # Full replay check
    t_rep = time.monotonic()
    loaded = json.loads(data_path.read_text())
    radial = [replay_level(info, ell, ncut, tau, PROBLEM)
              for info, (ell, ncut, tau, _) in zip(loaded, THRESHOLDS, strict=True)]
    occupation = 2 * THRESHOLDS[0][2] + 2 * THRESHOLDS[1][2] + min(THRESHOLDS[2][2], THRESHOLDS[3][2])
    exact_margin = occupation + GEOMETRY_TARGET - BETA * U
    if exact_margin <= 0:
        raise ValueError("nonpositive global margin")
    summary = dict(
        status="radial_and_tail_certified",
        beta=str(BETA), theta=str(THETA), U=str(U),
        b=[str(x) for x in B], d=[str(x) for x in D], rate=[str(x) for x in RATE],
        geometry_target=str(GEOMETRY_TARGET),
        max_r=str(MAX_R), tail_bound=str(tb), tail_bound_float=float(tb),
        occupation=str(occupation), exact_margin=str(exact_margin),
        exact_margin_float=float(exact_margin),
        gaps=gaps, radial=radial,
        propose_seconds=time.monotonic() - t0,
        replay_seconds=time.monotonic() - t_rep,
    )
    (Path(__file__).parent / "li5_p2_radial_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
