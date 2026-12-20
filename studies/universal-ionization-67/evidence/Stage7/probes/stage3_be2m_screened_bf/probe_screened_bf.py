"""Screened Dirichlet ball comparison with rational Sturm and Gram bounds."""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, comb, factorial, floor, isqrt, pi
from pathlib import Path
import json
import resource
import sys
import time

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "be_dianion_breakthrough"))
from radial import count, finite_difference, inertia
from slater import energy, neutral

R = 12
Z = 4
N = 6
PI_UPPER = Q(355, 113)
ROOT_SCALE = 10**12
STURM_SCALE = 10**18


def sqrt_bounds(value):
    scaled = value * ROOT_SCALE**2
    lower = isqrt(scaled.numerator // scaled.denominator)
    return Q(lower, ROOT_SCALE), Q(lower + 1, ROOT_SCALE)


X, GL_WEIGHT = leggauss(24)
SELF_NODES, SELF_WEIGHTS = leggauss(40)


def field(r, a, shells):
    t = (X + 1) * a / 2
    r = np.asarray(r)[..., None]
    weights = 3 * (X + 1)**2 * GL_WEIGHT / 8
    result = np.zeros(r.shape[:-1])
    for q, b in shells:
        result += (2 / (np.hypot(b, r + t) + np.hypot(b, r - t))) @ (q * weights)
    return result


def self_numeric(shells):
    # r=b*tan(theta) for each density. The mass element is 3 sin²(theta) cos(theta).
    theta = pi / 4 * (SELF_NODES + 1)
    mass = pi / 4 * SELF_WEIGHTS * 3 * np.sin(theta)**2 * np.cos(theta)
    return sum(q * p * np.sum(mass / np.hypot(c, b * np.tan(theta)))
               for q, b in shells for p, c in shells) / 2


def solve_field(a, shells, size, max_ell=1, levels=4, vectors=False):
    h = R / (size + 1)
    r = h * np.arange(1, size + 1)
    common = 1 / h**2 - Z / r + field(r, a, shells)
    off = np.full(size - 1, -1 / (2 * h**2))
    return [eigh_tridiagonal(common + ell * (ell + 1) / (2 * r**2), off,
                            select="i", select_range=(0, levels - 1),
                            eigvals_only=not vectors) for ell in range(max_ell + 1)]


def fill(levels, n):
    choices = sorted((value, ell, j)
                     for ell, channel in enumerate(levels)
                     for j, value in enumerate(channel)
                     for _ in range(2 * (2 * ell + 1)))
    rows = choices[:n]
    return sum(row[0] for row in rows), rows


def optimize_background(particles=N):
    def decode(x):
        a, q, b = x
        return a, ((q, b),)

    def objective(x):
        a, shells = decode(x)
        one, _ = fill(solve_field(a, shells, 560, levels=3), particles)
        return -(one - self_numeric(shells) - 3 * particles / (5 * a))

    ranges = ((0.08, 32), (0.01, 16), (0.08, 48))
    starts = ((1.2,4,1),(2.5,6,3),(5,8,4)) if particles==N else ((1.0,3.0,0.8),(2.0,4.0,2.0))
    trials = [minimize(objective, start, bounds=ranges, method="Powell",
                       options={"maxiter": 45, "xtol": 2e-4, "ftol": 2e-7})
              for start in starts]
    best = min(trials, key=lambda result: result.fun)
    rational = tuple(Q(round(x * 1000), 1000) for x in best.x)
    return decode(rational), [{"parameters": result.x.tolist(), "base_estimate_Ha": -result.fun,
                               "evaluations": result.nfev, "converged": bool(result.success)}
                              for result in trials]


@lru_cache(None)
def screening_floor(r, a, shells, bins=48):
    # Conditional angular average is 2/[hypot(b,r+t)+hypot(b,r-t)].
    # Its denominator is an even convex function of t. Right endpoints give
    # lower sums with exact radial probability masses (j³-(j-1)³)/bins³.
    total = 0
    for q, b in shells:
        for j in range(1, bins + 1):
            t = a * j / bins
            _, plus = sqrt_bounds(b*b + (r + t)**2)
            _, minus = sqrt_bounds(b*b + (r - t)**2)
            entry = STURM_SCALE * 2 * q * (j**3 - (j-1)**3) / (bins**3 * (plus + minus))
            total += floor(entry)
    return Q(total, STURM_SCALE)


def sturm_pieces(a, shells, ell, subdivisions):
    nodes = [Q(0), Q(1, 4096)]
    while nodes[-1] < R:
        left = nodes[-1]
        width = min(2 * left, R) - left
        nodes.extend(left + width * j / subdivisions for j in range(1, subdivisions + 1))
    pieces = []
    for left, right in zip(nodes, nodes[1:]):
        h = right - left
        # A radial decreasing potential convolved with a ball stays radial decreasing.
        v = (Q(ell * (ell + 1), 2) / right**2 - Z / left
             + screening_floor(right, a, shells)) if left else None
        pieces.append((h, 1 / (2 * h), v))
    return pieces


def count_below(pieces, threshold):
    diagonal = [[0, 0] for _ in range(len(pieces) + 1)]
    off = []
    for idx, (h, kinetic, lower) in enumerate(pieces):
        if lower is None:
            edge = Q(1, 2) - Z * h - max(threshold, 0) * h**2 / 2
            if edge <= 0:
                raise ArithmeticError("first-cell kinetic reserve")
            entry = STURM_SCALE * edge / h
            diagonal[1] = [floor(entry), ceil(entry)]
            continue
        lower -= threshold
        if lower > 0 and lower * h**2 >= Q(1, 2):
            lower = Q(0)
        epsilon = max(Q(1, 2000), abs(lower) * h**2)
        if abs(lower) * (1 + 1 / epsilon) * h**2 >= Q(9, 2):
            raise ArithmeticError("bubble kinetic reserve")
        mass = (lower - epsilon * abs(lower)) * h / 6
        entry = STURM_SCALE * (kinetic + 2 * mass)
        for node in (idx, idx + 1):
            diagonal[node][0] += floor(entry)
            diagonal[node][1] += ceil(entry)
        entry = STURM_SCALE * (mass - kinetic)
        off.append((floor(entry), ceil(entry)))
    return inertia(diagonal[1:-1], off[:-1])


def certify_levels(a, shells, estimates, subdivisions):
    entries = []
    for ell, channel in enumerate(estimates):
        pieces = sturm_pieces(a, shells, ell, subdivisions)
        certified = []
        for j, estimate in enumerate(channel):
            threshold = Q(floor(1000 * estimate), 1000)
            step = Q(1, 1000)
            while count_below(pieces, threshold) > j:
                threshold -= step
                step *= 2
            low, high = threshold, threshold + step
            while high - low > Q(1, 1000):
                mid = (low + high) / 2
                if count_below(pieces, mid) <= j:
                    low = mid
                else:
                    high = mid
            certified.append(low)
        entries.append(certified)
    return entries


def ball_overlap_kernel(distance, a):
    u = np.asarray(distance) / a
    result = np.empty_like(u)
    inside = u < 2
    x = u[inside]
    result[inside] = (6/5 - x*x/2 + 3*x**3/16 - x**5/160) / a
    result[~inside] = 1 / np.asarray(distance)[~inside]
    return result


def verify_smearing(a, shells, constant, samples=1024):
    rng = np.random.default_rng(20261213)
    configurations = {
        "overlapping": rng.normal(size=(samples, N, 3)) * a / 3,
        "nonoverlapping": (np.arange(N)[None, :, None] * [3 * a, 0, 0]
                           + rng.uniform(-a/5, a/5, (samples, N, 3))),
        "close_pair": rng.normal(size=(samples, N, 3)) * a,
    }
    configurations["close_pair"][:, 1] = (configurations["close_pair"][:, 0] +
                                            a * np.logspace(-12, -4, samples)[:, None] *
                                            np.array([1., 0., 0.]))
    i, j = np.triu_indices(N, 1)
    rows = []
    for kind, points in configurations.items():
        dist = np.linalg.norm(points[:, i] - points[:, j], axis=-1)
        coulomb = 1 / dist
        pair = ball_overlap_kernel(dist, a)
        smear = field(np.linalg.norm(points, axis=-1), a, shells).sum(axis=1)
        diagonal = constant + 3 * N / (5 * a)
        direct = coulomb.sum(axis=1) - smear + diagonal
        square = pair.sum(axis=1) - smear + diagonal
        defect = (coulomb - pair).sum(axis=1)
        split = square + defect
        rel = np.max(abs(direct - split) / np.maximum(1, abs(direct)))
        if min(direct) < 0 or min(square) < 0 or min(defect) < -2e-13 or rel > 2e-14:
            raise ArithmeticError(kind)
        rows.append(dict(kind=kind, samples=samples, minimum_residual=float(min(direct)),
                         minimum_half_D_square=float(min(square)), minimum_pair_defect=float(min(defect)),
                         minimum_distance_over_a=float(dist.min()/a),
                         max_absolute_identity_error_Ha=float(max(abs(direct-split))),
                         max_scaled_identity_error=float(rel)))
    return rows


def mass_bounds(t, shells):
    low, high = Q(0), Q(0)
    for q, b in shells:
        x = t*t + b*b
        lower, upper = sqrt_bounds(x)
        low += q * t**3 / (x * upper)
        high += q * t**3 / (x * lower)
    return low, high


def residual_floor(a, shells):
    # Angular averaging reduces D. For t >= R+a all six uniform balls
    # contribute their entire mass to the radial charge.
    start = Q(R) + a
    nodes = sorted({start * 2**k * (1 + Q(j, 16))
                    for k in range(8) for j in range(17)})
    integral = Q(0)
    for left, right in zip(nodes, nodes[1:]):
        mass_lo, _ = mass_bounds(left, shells)
        _, mass_hi = mass_bounds(right, shells)
        charge = max(Q(0), N - mass_hi, mass_lo - N)
        integral += Q(floor(STURM_SCALE * charge**2 * (1 / left - 1 / right)), STURM_SCALE)
    mass_lo, _ = mass_bounds(nodes[-1], shells)
    tail_charge = max(Q(0), N - sum(q for q, _ in shells), mass_lo - N)
    result = (integral + tail_charge**2 / nodes[-1]) / 2
    if result <= 0:
        raise ArithmeticError("strict residual lower bound")
    return result


def beta_integral(power_r, power_complement, support):
    return (Q(factorial(power_r)*factorial(power_complement),
              factorial(power_r+power_complement+1))*support**(power_r+1))


def core_localization(a, shells, residual):
    # u=r(1-r/L)^p, extended by zero. Closed polynomial integrals.
    def trial_energy(support, p):
        norm = beta_integral(2,2*p,support)
        kinetic = (beta_integral(0,2*p,support)
                   - 2*p/support*beta_integral(1,2*p-1,support)
                   + (p/support)**2*beta_integral(2,2*p-2,support))/2
        attraction = Z*beta_integral(1,2*p,support)
        return (kinetic-attraction)/norm

    q,b = shells[0]
    n = 96
    w_zero_upper = sum(Q(ceil(STURM_SCALE*q*(j**3-(j-1)**3)
                         /(n**3*sqrt_bounds(b*b+(a*(j-1)/n)**2)[0])),STURM_SCALE)
                       for j in range(1,n+1))
    eps = min(trial_energy(Q(L),p)
              for L,p in ((6,20),(8,28),(10,36),(12,44)))+w_zero_upper
    w_end = screening_floor(Q(R),a,shells)
    candidates = []
    for r0 in (Q(j,100) for j in range(40,91,5)):
        # V_eff'=(Z-Q_smeared(r))/r² changes sign at most once, + to -.
        # The minimum of V_eff on [r0,R] is at an endpoint.
        barrier = min(-Z/r0+screening_floor(r0,a,shells),-Q(Z,R)+w_end)-eps
        if barrier<=0:
            continue
        kappa,_ = sqrt_bounds(2*barrier)
        for local in (Q(j,100) for j in range(60,160,5)):
            if not r0<local<a:
                continue
            x = 2*kappa*(local-r0)
            tail_upper = 1/sum(x**j/factorial(j) for j in range(10))
            probability = max(Q(0),1-2*tail_upper)
            u = 2*local/a
            extra = (2-u)**4*(u*u+8*u+10)/(160*u*a)
            inverse = (1-probability)/residual+probability/(residual+extra)
            candidates.append((1/inverse,r0,local,kappa,probability,tail_upper,extra))
    lower,r0,local,kappa,probability,tail_upper,extra = max(candidates)
    return lower,dict(screened_1s_energy_upper=str(eps),
                      barrier_start=str(r0), event_radius=str(local), decay_rate_lower=str(kappa),
                      core_radial_tail_probability_upper=str(tail_upper),
                      probability_at_least_two_inside_lower=str(probability),
                      event_pair_defect_lower=str(extra),
                      proof="Positive Dirichlet 1s radial function has u(r+d)<=exp(-kappa*d)*u(r) for r>=barrier_start by the ODE comparison. For each occupied core spin orbital its normalized interior truncation has occupancy >=1-tail. Both interior mode occupations are commuting projections; the joint probability is >=1-2*tail.")


def projected_bound(ordered, levels, constant, residual, a, shells):
    # Phi=V_res^-1 g for each determinant g in P. G=P V_res^-1 P,
    # and V_res Phi G^-1 Phi* V_res=P G^-1 P. P reduces H_scr.
    correction, localization = core_localization(a,shells,residual)
    first_excluded = min(levels[0][3],levels[1][1],levels[2][0])
    orbital_escape = sum(row[0] for row in ordered[:N-1])+first_excluded-constant
    noncore = [levels[0][1],*levels[0][2:]]
    noncore_sum,_ = fill([noncore,levels[1],levels[2]],N-1)
    core_hole = min(levels[0][0]+noncore_sum,
                    fill([noncore,levels[1],levels[2]],N)[0])-constant
    q_floor = min(orbital_escape,core_hole)
    p_floor = sum(row[0] for row in ordered)-constant+correction
    # The free s thresholds (sine basis) and the p trial r²(1-r/R)
    # give all retained one-body energies <= 1+q/b.
    q,b = shells[0]
    kinetic_upper = 2*N*(17+q/b)
    _, kinetic_root = sqrt_bounds(kinetic_upper)
    # Translated Hardy gives ||g/r_ij|| <= 2 sqrt(T_upper).
    gram_lower = 1/(2*comb(N,2)*kinetic_root+constant)
    return min(p_floor,q_floor),dict(
        rank=comb(10,N-2), spin_orbitals="doubly occupied 1s, four electrons in 2s/3s/2p, all magnetic and spin states",
        phi="V_res^-1 times exact normalized screened determinants",
        gram="P V_res^-1 P. Jensen plus translated Hardy bounds it below, and the monopole plus conditional core-pair defect bounds it above.",
        gram_spectral_lower=str(gram_lower),gram_spectral_upper=str(1/correction),
        residual_uniform_lower=str(residual),projection_gain_on_P_lower=str(correction),
        projected_block_floor=str(p_floor),infinite_complement_floor=str(q_floor),
        complement_with_core_hole_floor=str(core_hole),complement_with_excluded_orbital_floor=str(orbital_escape),
        first_excluded_orbital_floor=str(first_excluded),core_localization=localization)


def exterior_spectral(m,k,start,end,per_particle_ims):
    proposals = []
    for scale in (Q(start),Q(2*start)):
        for tangent in (Q(1,2),Q(m,4),Q(m,2),Q(3*m,4)):
            setting = (k,Q(end),per_particle_ims,scale,tangent)
            estimates = [finite_difference(Z,None,ell,start=float(start),n=1300,
                                           levels=(m+1)//2 if ell==0 else 1,screening=setting)
                         for ell in (0,1)]
            estimate,_ = fill(estimates,m)
            proposals.append((estimate-float(tangent*tangent/(2*scale)),setting,estimates))
    _,setting,estimates = max(proposals,key=lambda item:item[0])
    floors = []
    for ell,channel in enumerate(estimates):
        levels = []
        for j,e in enumerate(channel):
            threshold = Q(min(floor(e*10000)-2,-79),10000)
            step = Q(2,10000)
            while count(Z,None,ell,threshold,lower=True,start=Q(start),
                        subdivisions=256,screening=setting)>j:
                threshold -= step
                step *= 2
            levels.append(threshold)
        floors.append(levels)
    # Include conservative placeholders at the first p threshold for higher angular waves.
    compare = [*floors,[floors[1][0]]]
    orbital_floor,_ = fill(compare,m)
    _,_,_,scale,tangent = setting
    return orbital_floor-tangent*tangent/(2*scale),floors,setting


def sector_budget(ball, base_bounds, trial, improved_trial):
    inner = [*base_bounds[:6],ball]
    # theta=(pi/2) times the 0-to-1 ramp on [6.5,11.5] convolved with a
    # normalized smooth positive bump supported in [-0.5,0.5].
    outer_start = Q(6)
    per_particle_ims = PI_UPPER**2/200
    penalty = N*per_particle_ims
    rows = []
    for m in range(N+1):
        k = N-m
        outside = -sum(max(Q(0),(Z-Q(j,2))/outer_start-k/(outer_start+R))
                       for j in range(m))
        before = inner[k]+outside
        coarse = before-penalty
        after = coarse
        spectral_evidence = None
        if m:
            spectral,floors,setting = exterior_spectral(m,k,outer_start,R,per_particle_ims)
            candidate = inner[k]+spectral-k*per_particle_ims
            spectral_evidence = dict(exterior_floor_with_IMS=str(spectral),
                                     sector_floor_with_merged_IMS=str(candidate),
                                     screened_sturm_floors=[[str(v) for v in row] for row in floors],
                                     screening=[str(v) for v in setting])
            after = max(after,candidate)
        rows.append(dict(m=m,k=k,confined_lower=str(inner[k]),exterior_pointwise_lower=str(outside),
                         sector_pointwise_lower_before_IMS=str(before),IMS_penalty_upper=str(penalty),
                         IMS_inner_penalty_upper=str(k*per_particle_ims),
                         sector_pointwise_lower_after_IMS=str(coarse),
                         spectral_comparison=spectral_evidence,
                         sector_lower_after_IMS=str(after),sector_lower_after_IMS_Ha=float(after),
                         physical_comparison="E(4,5)",comparison_energy_certified_upper=str(trial),
                         margin_vs_neutral_trial=str(after-trial),margin_vs_neutral_trial_Ha=float(after-trial),
                         margin_vs_improved_trial_Ha=float(after-improved_trial),
                         margin_vs_literature_reference_Ha=float(after-Q("-14.667356")),
                         status="passed" if after>trial else "failed",
                         missing=["pay the displayed deficit to a proved upper on E(4,5), or prove a larger localized-sector floor",
                                  "strict threshold exclusion near the exterior dissociation channel"]
                         if after<=trial else []))
    return rows


def main():
    start = time.monotonic()
    (a, shells), optimization = optimize_background()
    a_num, shells_num = float(a), tuple((float(q), float(b)) for q,b in shells)
    constant_n = self_numeric(shells_num)
    q,b = shells[0]
    fixed = 3*PI_UPPER*q*q/(32*b)
    cost = fixed + Q(3 * N, 5) / a
    sample_rows = verify_smearing(a_num, shells_num, constant_n)
    estimates = solve_field(a_num, shells_num, 6000, max_ell=2)
    numeric_sum, numeric_fill = fill(estimates, N)
    numeric_energy = numeric_sum - constant_n - 3 * N / (5 * a_num)
    print("Be 6-electron screened base [FD]", numeric_energy, "a", a, "shells", shells, flush=True)
    levels = certify_levels(a, shells, estimates, 160)
    bare, ordered = fill(levels, N)
    base = bare - cost
    residual = residual_floor(a, shells)
    ball, gram = projected_bound(ordered, levels, cost, residual, a, shells)
    inherited = json.loads((ROOT.parent / "newtool_feshbach_be2m/continuum.json").read_text())
    reference = [next(Q(row["twice_spin_bounds"][str(k%2)]) for row in inherited
                      if row["R"] == R and row["N"] == k and not row["core_hole_complement"])
                 for k in (4,5,6)]
    paired = json.loads((ROOT.parent / "newtool_feshbach_be2m/pair_ims.json").read_text())["pair"]
    pair_floor = Q(next(row["lower"] for row in paired if row["eta"]=="1"))
    (a3,shells3),optimization3 = optimize_background(3)
    estimates3 = solve_field(float(a3),tuple((float(q),float(b)) for q,b in shells3),5000)
    levels3 = certify_levels(a3,shells3,estimates3,96)
    q3,b3 = shells3[0]
    k3_floor = fill(levels3,3)[0]-3*PI_UPPER*q3*q3/(32*b3)-Q(9,5)/a3
    core_bounds = [Q(0),Q(-8),pair_floor,k3_floor,*reference]
    core_bounds[6] = max(core_bounds[6], ball)
    trial = neutral(4)
    improved_trial = energy(4,Q("3.7"),Q("0.96"),Q(1))
    ims = sector_budget(core_bounds[6],core_bounds,trial,improved_trial)
    refs = {"stage2_bare_core_BF_lower_rounded": Q("-18.564"),
            "stage2_bare_core_BF_ceiling": Q(-1613,90), "neutral_Slater_upper": trial,
            "neutral_Slater_improved_upper":improved_trial,
            "neutral_literature_reference_rounded":Q("-14.667356")}
    values = {"screened_base_certified": base, "screened_BF_certified": ball,
              "best_available_R12_ball_lower": core_bounds[6]}
    data = dict(status="failed" if any(row["status"]=="failed" for row in ims) else "passed",
                R=R, N=N, Z=Z, boundary="Dirichlet",
                background_density="sum 3*q*b²/[4*pi*(r²+b²)^(5/2)]",
                background_shells=[[str(x) for x in row] for row in shells], a=str(a),
                varied_parameters="a, q, b in a single smooth Plummer shell",
                optimizer=optimization, D_background_self_half_upper=str(fixed),
                ball_self_total=str(Q(3*N,5)/a),
                identity={"samples":sample_rows,
                          "exact":"V_res = D(sum chi_i-rho,sum chi_i-rho)/2 + sum_{i<j}(1/r_ij-D(chi_i,chi_j))",
                          "ball_pair_inside":"(6/5-u^2/2+3*u^3/16-u^5/160)/a, u=d/a <= 2",
                          "ball_pair_outside":"1/d"},
                finite_difference_estimate_Ha=numeric_energy,
                finite_difference_levels_Ha=[row.tolist() for row in estimates],
                finite_difference_spin_fill=numeric_fill,
                continuum_sturm_level_floors=[[str(x) for x in row] for row in levels],
                continuum_spin_fill=[[str(e),ell,j] for e,ell,j in ordered],
                angular_tail="h_l >= h_2 for l>=2; h_l >= h_1 for l>=1. The 1s/2s/3s/2p subspace contains twelve spin orbitals.",
                gram=gram, energy_bounds={key:{"rational":str(value),"Ha":float(value)}
                                          for key,value in values.items()},
                references={key:{"rational":str(value),"Ha":float(value)} for key,value in refs.items()},
                deltas_Ha={key:{label:float(value-reference) for label,reference in refs.items()}
                           for key,value in values.items()},
                inherited_ball_lower_by_k={str(k):str(reference[k-4]) for k in (4,5,6)},
                IMS={"outer_start":6,"inner_end":R,"ramp":[6.5,11.5],
                     "partition":"chi_in=cos(theta), chi_out=sin(theta); theta=(pi/2)*(linear ramp convolved with normalized exp(-1/(1-4*t²)) on |t|<1/2)",
                     "exact_error":"-sum_i theta'(r_i)^2/2; theta'(r)=(pi/10)*integral_{r-11.5}^{r-6.5} bump(t)dt",
                     "exact_sup_penalty":"3*pi^2/100",
                     "exterior_comparison":"ordered outer radii, 1/r_ij >= 1/(2 max(r_i,r_j)), 1/r_cross >= 1/(r_outer+12); exterior kinetic discarded",
                     "HVZ":"E(4,6)<=E(4,5)<=E(4,4)<=U_Be; E(4,5) is the six-electron threshold",
                     "core_floors_source":"k=1 hydrogenic; k=2 newtool_feshbach_be2m/pair_ims.json; k=3 rational screened Sturm; k=4,5 newtool_feshbach_be2m/continuum.json; k=6 maximum of screened BF and inherited continuum",
                     "three_electron_background":[str(a3),str(q3),str(b3)],
                     "three_electron_optimizer":optimization3,
                     "three_electron_sturm_floors":[[str(v) for v in row] for row in levels3],
                     "sectors":ims},
                seconds=time.monotonic()-start,
                peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    (ROOT/"results.json").write_text(json.dumps(data, indent=2, allow_nan=False)+"\n")
    print("Be certified base/BF/best", *(float(x) for x in (base,ball,core_bounds[6])), flush=True)
    print("Be IMS margins", [(s["m"],s["margin_vs_neutral_trial_Ha"]) for s in ims], flush=True)
    print("Be seconds/RSS KiB", data["seconds"],data["peak_RSS_KiB"], flush=True)


if __name__ == "__main__":
    main()
