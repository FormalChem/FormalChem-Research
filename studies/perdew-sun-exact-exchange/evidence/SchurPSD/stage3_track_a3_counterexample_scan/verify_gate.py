"""WP-A3 mandatory triple-check verification gate.

For the best candidate at each N this script

  (i)   rebuilds the state **from its recorded parameters** and asserts that the
        rebuilt X/I reproduces the recorded `part2_results.json` ratio to 1e-6
        (fail-closed: a mismatch raises and the gate stops);
  (ii)  checks Hermiticity, orthonormality ||C^T S C - I|| and the occupation
        bounds from the *generalized* spectrum of (S P S, S), i.e. the
        eigenvalues of S^(1/2) P S^(1/2), together with tr(P S) = tr(gamma);
  (iii) recomputes X with an independent route (real-spherical-harmonic
        multipole about a common origin, a3engines.general_exchange, Lmax=6) —
        attempted only for compact configurations (max centre radius <= 4 and
        <= 13 primitives);
  (iv)  recomputes I = int rho^{4/3} with three evaluations: two per-centre
        partition rules (same exponent 8, differing in node counts) plus a
        geometry-aware third scheme (cylindrical about axis for collinear
        chains, single-origin spherical for non-collinear states);
  (v)   applies the exact Perdew--Sun cube test
        32*pi*1000^3*r^3 vs 81*1174^3.

A counterexample candidate is frozen into counterexample_candidate.json only if
ALL gate checks pass (target-set completeness, rebuild, Hermiticity/orthonormality/
occupation/trace consistency, third-quadrature validity and spread, independent X
accuracy) AND the dimensionally consistent conservative lower bound
    r_lower = r * (1 - delta_X) / (1 + delta_I) - delta_rebuild
exceeds C_PS. Note: this is a numerical cross-check screen, not a rigorous
interval-arithmetic certificate.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from decimal import Decimal, getcontext
from pathlib import Path

import numpy as np

import a3core as core
import a3engines as eng

OUT = Path(__file__).resolve().parent
PI = math.pi
TARGET_NS = (1, 2, 3, 4, 5, 6, 8, 10, 12, 16)
REBUILD_TOL = 1e-6
HERM_TOL = 1e-12
ORTH_TOL = 1e-10
OCC_TOL = 1e-10
TRACE_TOL = 1e-6
I_SPREAD_TOL = 1e-3
X_IND_REL_TOL = 1e-2


def _reject_dup_keys(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate JSON key {k!r}")
        obj[k] = v
    return obj


def load_json_strict(path: Path):
    return json.loads(
        path.read_text(),
        object_pairs_hook=_reject_dup_keys,
        parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"forbidden JSON constant {c!r}")),
    )


def is_canonical_uint_key(key) -> bool:
    return isinstance(key, str) and key.isascii() and key.isdigit() and (key == "0" or not key.startswith("0"))


def conservative_ratio_lower(
    ratio: float,
    delta_x_rel: float | None,
    delta_i_rel: float,
    delta_rebuild_abs: float,
) -> float | None:
    """Dimensionally consistent conservative numerical lower bound on X/I.

    Given relative discrepancies delta_x_rel = |X_ind - X_cf| / X_cf and
    delta_i_rel = max(I)/min(I) - 1 plus absolute rebuild deviation
    delta_rebuild_abs = |r_rebuilt - r_recorded|, returns
        r * (1 - delta_x_rel) / (1 + delta_i_rel) - delta_rebuild_abs
    (or None if delta_x_rel is unavailable or >= 1). This is a numerical
    cross-check screen, not a rigorous interval-arithmetic bound.
    """
    if delta_x_rel is None or delta_x_rel >= 1.0 or delta_i_rel < 0.0:
        return None
    return float(ratio * (1.0 - delta_x_rel) / (1.0 + delta_i_rel) - delta_rebuild_abs)


def compute_exact_decimal_cube_residual() -> float:
    """Self-check of 32*pi*1000^3*C_PS^3 - 81*1174^3 in 90-digit Decimal arithmetic."""
    getcontext().prec = 90
    pi_d = Decimal(core.PI_REF)
    c_dirac_d = (Decimal(3) / Decimal(4)) * (Decimal(6) / pi_d) ** (Decimal(1) / Decimal(3))
    c_ps_d = (Decimal(core.PS_NUM) / Decimal(core.PS_DEN)) * c_dirac_d
    lhs = c_ps_d**3 * Decimal(32) * pi_d * Decimal(core.PS_DEN) ** 3
    rhs = Decimal(81) * Decimal(core.PS_NUM) ** 3
    return float((lhs - rhs) / rhs)


# --------------------------------------------------------------------------
# rebuild a Part 2 state from its recorded (family, params)
# --------------------------------------------------------------------------
def rebuild(rec):
    import run_part2 as P2
    fam = rec["family"]
    params = rec["params"]
    n_sites = int(rec.get("n_sites") or (int(params.split("sites=")[1].split(",")[0]) if "sites=" in params else int(rec["N"])))
    N = int(rec["N"]) if rec.get("N") is not None else n_sites
    phases = None
    occ = None
    if fam.startswith("ring_frac"):
        R = float(params.split("R=")[1].split(",")[0])
        lam = float(params.split("lam=")[1])
        centres = P2.ring(n_sites, R)
        alphas = [1.0 / R**2] * n_sites
        occ = [1.0] * (n_sites - 1) + [lam]
    elif fam.startswith("ring_2exp"):
        R = float(params.split("R=")[1].split(",")[0])
        centres, alphas = [], []
        for c in P2.ring(n_sites, R):
            for a in (0.45, 1.6):
                centres.append(c)
                alphas.append(a)
        occ = [1.0] * (2 * n_sites)
    elif fam.startswith("ring_vortex"):
        R = float(params.split("R=")[1].split(",")[0])
        centres = P2.ring(N, R)
        alphas = [1.0 / R**2] * N
        phases = [2 * PI * i / N for i in range(N)]
    elif fam.startswith("ring"):
        R = float(params.split("R=")[1].split(",")[0])
        centres = P2.ring(N, R)
        alphas = [1.0 / R**2] * N
    elif fam.startswith("poly_"):
        kind = fam.split("_", 1)[1]
        s = float(params.split("s=")[1])
        centres = P2.polyhedron(kind, s)
        alphas = [1.0] * N                      # scan used alpha = 1 for polyhedra
    elif fam.startswith("core_shell"):
        s = float(params.split("s=")[1])
        centres = P2.core_shell(N, s)
        alphas = [1.0] * N                      # scan used alpha = 1 for core+shell
    elif fam.startswith("cylinder"):
        R = float(params.split("R=")[1].split(",")[0])
        H = float(params.split("H=")[1].rstrip(")"))
        centres = P2.cylinder(N, R, H)
        alphas = [1.0] * N
    elif fam.startswith("chain"):
        d = float(params.split("d=")[1].rstrip(")"))
        centres = P2.chain(N, d) if N > 1 else [(0.0, 0.0, 0.0)]
        alphas = [1.0] * max(N, 1)
    elif fam.startswith("single_centre"):
        n = 1 if fam == "single_centre_1g" else int(params.split()[0])
        centres = [(0.0, 0.0, 0.0)] * n
        alphas = list(P2.ALPHAS[:n])
        occ = [1.0] * n
    else:
        raise ValueError(f"no rebuild rule for family {fam!r}")
    return P2.State(centres, alphas, occ, phases)


# --------------------------------------------------------------------------
# independent routes
# --------------------------------------------------------------------------
def independent_exchange(st):
    """X by the real-SH multipole engine (independent algorithm, Lmax=6)."""
    Lmax = 6
    Ymat, idx = eng.real_sh_basis(Lmax, 12, 24)
    xg, wx = np.polynomial.legendre.leggauss(12)
    n_orb = st.orb_coeff.shape[1]
    orbitals = [(lambda pts, k=k: st.orbital_values(pts)[:, k]) for k in range(n_orb)]
    rmax = float(np.max(np.linalg.norm(st.centres, axis=1))) + 6.0
    r, w, pid, edges = eng.panel_grid(rmax, 26, 10)
    return eng.general_exchange(orbitals, st.occ, r, w, pid, edges, Lmax, Ymat, idx,
                                12, 24, wx, n_tri=10)


def three_moments(st):
    """Three I = int rho^{4/3} evaluations.

    (a) production per-centre partition rule with exponent 8, order (56,14,24);
    (b) same per-centre partition construction with exponent 8, finer node
        counts (72,18,30);
    (c) a geometry-aware third scheme: cylindrical about the axis for collinear
        (chain) states, single-origin spherical for non-collinear states.

    Returns (I_ref, I_alt, I_third, third_scheme, third_valid).
    """
    rmax = float(np.max(np.linalg.norm(st.centres, axis=1))) + 6.0

    def rho_xyz(pts):
        V = st.orbital_values(pts)
        return np.sum(st.occ[None, :] * np.abs(V) ** 2, axis=1)

    I_ref = float(st.moment(order=(56, 14, 24)))
    I_alt = float(st.moment(order=(72, 18, 30)))

    collinear = (np.max(np.abs(st.centres[:, :2])) < 1e-12) and len(st.centres) > 1
    if collinear:
        def rho_cyl(rr, z, ph):
            pts = np.stack([rr * np.cos(ph), rr * np.sin(ph), np.full_like(ph, z)], axis=-1)
            return rho_xyz(pts)
        zmin, zmax = float(np.min(st.centres[:, 2])) - 4.0, float(np.max(st.centres[:, 2])) + 4.0
        nz = int(min(700, max(180, 40 * (zmax - zmin))))
        I3 = _moment_cylindrical_shifted(rho_cyl, 4.0, zmin, zmax, n_r=140, n_z=nz, n_phi=64)
        return I_ref, I_alt, float(I3), "cylindrical_about_axis", True

    def rho_sph(rr, u, ph):
        sx = np.sqrt(np.clip(1 - u**2, 0, None))
        pts = np.stack(np.broadcast_arrays(rr * sx[:, None] * np.cos(ph)[None, :],
                                           rr * sx[:, None] * np.sin(ph)[None, :],
                                           rr * u[:, None]), axis=-1).reshape(-1, 3)
        return rho_xyz(pts).reshape(len(u), len(ph))

    I3 = eng.moment_spherical(rho_sph, rmax, n_r=170, n_theta=80, n_phi=160)
    valid = rmax <= 8.0
    return I_ref, I_alt, float(I3), "spherical_origin", bool(valid)


def _moment_cylindrical_shifted(rho_cyl, r_max, z_min, z_max, n_r=140, n_z=400, n_phi=64):
    """int rho^{4/3} in cylindrical coordinates on [0,r_max] x [z_min,z_max]."""
    rr, wr = core.radial_rule(n_r, r_max, power=1.0)
    xg, wz = np.polynomial.legendre.leggauss(n_z)
    zz = 0.5 * (z_max - z_min) * xg + 0.5 * (z_max + z_min)
    wz = 0.5 * (z_max - z_min) * wz
    phi = 2 * PI * (np.arange(n_phi) + 0.5) / n_phi
    tot = 0.0
    for rk, wk in zip(rr, wr):
        for zk, wzk in zip(zz, wz):
            vals = np.clip(rho_cyl(rk, zk, phi), 0.0, None)
            tot += wk * wzk * rk * np.sum(vals ** (4.0 / 3.0))
    return tot * (2 * PI / n_phi)


def main(argv=None):
    parser = argparse.ArgumentParser(description="WP-A3 triple-check verification gate")
    parser.add_argument("--input", type=Path, default=OUT / "part2_results.json")
    parser.add_argument("--output", type=Path, default=OUT / "verify_gate_G.json")
    parser.add_argument("--log", type=Path, default=OUT / "verify_gate.log")
    args = parser.parse_args(argv)

    t0 = time.monotonic()
    lines = []

    def log(msg):
        print(msg, flush=True)
        lines.append(msg)

    exact_dec_rel = compute_exact_decimal_cube_residual()
    log("=== WP-A3 verification gate (Stage 3C hardened) ===")
    log(f"C_1 = {core.C_1_PLAN:.15f}   C_PS = {core.C_PS:.15f}")
    log(f"cube_test(C_PS) = {core.cube_test(core.C_PS):.3e}   "
        f"cube_test(C_PS*(1+1e-9)) = {core.cube_test(core.C_PS*(1+1e-9)):.3e}   "
        f"selfcheck_90d_rel = {exact_dec_rel:.3e}")

    report, flagged, raw_unverified, failures = [], [], [], []
    missing_targets = []
    try:
        p2 = load_json_strict(args.input)
    except Exception as exc:
        failures.append(dict(N=None, family=None, error=f"invalid input JSON: {exc}"))
        missing_targets = list(TARGET_NS)
        log(f"  FAIL: invalid input JSON ({exc})")
        p2 = {}

    best_by_N = p2.get("best_by_N") if isinstance(p2, dict) else None
    if not failures and (not isinstance(best_by_N, dict) or not best_by_N):
        failures.append(dict(N=None, family=None, error="best_by_N is empty or missing"))
        missing_targets = list(TARGET_NS)
        log("  FAIL: best_by_N is empty or missing")
    elif not failures:
        parsed_keys = {}
        for k, v in best_by_N.items():
            if not is_canonical_uint_key(k):
                failures.append(dict(N=None, family=None, error=f"non-canonical best_by_N key {k!r}"))
                log(f"  FAIL: non-canonical best_by_N key {k!r}")
                continue
            ki = int(k)
            if ki in parsed_keys:
                failures.append(dict(N=ki, family=None, error=f"duplicate integer best_by_N key {ki}"))
                log(f"  FAIL: duplicate integer best_by_N key {ki}")
                continue
            parsed_keys[ki] = (k, v)
        missing_targets = [n for n in TARGET_NS if n not in parsed_keys]
        extra_keys = sorted(set(parsed_keys) - set(TARGET_NS))
        if missing_targets:
            failures.append(dict(N=None, family=None,
                                 error=f"missing required target N(s) in best_by_N: {missing_targets}"))
            log(f"  FAIL: missing required target N(s) in best_by_N: {missing_targets}")
        if extra_keys:
            failures.append(dict(N=None, family=None,
                                 error=f"unexpected extra key(s) in best_by_N: {extra_keys}"))
            log(f"  FAIL: unexpected extra key(s) in best_by_N: {extra_keys}")

        for N_int in sorted(parsed_keys):
            N_str, rec = parsed_keys[N_int]
            if not isinstance(rec, dict):
                failures.append(dict(N=N_int, family=None, error="record is not a JSON object"))
                log(f"  N={N_int}: FAIL record is not a JSON object")
                continue
            rec_N = rec.get("N")
            if type(rec_N) is not int or rec_N != N_int:
                failures.append(dict(N=N_int, family=rec.get("family"),
                                     error=f"bucket key N={N_int} != exact int record['N']={rec_N!r} (type={type(rec_N).__name__})"))
                log(f"  N={N_int}: FAIL bucket key != exact int record['N'] ({rec_N!r})")
                continue
            rec_N_phys = rec.get("N_phys")
            if (not isinstance(rec_N_phys, (int, float)) or isinstance(rec_N_phys, bool)
                    or abs(float(rec_N_phys) - N_int) > TRACE_TOL):
                failures.append(dict(N=N_int, family=rec.get("family"),
                                     error=f"record['N_phys']={rec_N_phys!r} mismatches N={N_int}"))
                log(f"  N={N_int}: FAIL record['N_phys']={rec_N_phys!r} != {N_int}")
                continue
            try:
                st = rebuild(rec)
            except Exception as exc:
                failures.append(dict(N=N_int, family=rec.get("family"), error=f"rebuild: {exc}"))
                log(f"  N={N_int}: REBUILD FAILED ({exc})")
                continue
            chk = st.checks()
            if abs(chk["trace_PS"] - N_int) > TRACE_TOL:
                failures.append(dict(N=N_int, family=rec.get("family"),
                                     error=f"rebuilt tr(PS)={chk['trace_PS']:.6f} mismatches N={N_int}"))
                log(f"  N={N_int}: FAIL rebuilt tr(PS)={chk['trace_PS']:.6f} != {N_int}")
                continue
            X_cf = st.exchange()
            I1, I2, I3, scheme, third_valid = three_moments(st)
            spread = max(I1, I2, I3) / min(I1, I2, I3) - 1.0
            ratio = X_cf / I1          # production partition rule = reference
            dev = abs(ratio - rec["ratio"])
            log(f"  N={N_int:2d} {rec['family']:16s} {rec['params']:20s}: rebuilt={ratio:.12f} "
                f"recorded={rec['ratio']:.12f} dev={dev:.1e} | I spread={spread:.1e} (3rd={third_valid}) | "
                f"eig=[{chk['min_eig']:.6f},{chk['max_eig']:.6f}] tr(PS)={chk['trace_PS']:.6f}")
            if dev > REBUILD_TOL:
                failures.append(dict(N=N_int, family=rec["family"], error=f"rebuild mismatch {dev:.2e}"))
                continue
            compact = float(np.max(np.linalg.norm(st.centres, axis=1))) <= 4.0 and st.g.n <= 13
            if compact:
                X_ind = float(independent_exchange(st))
                rel = float(abs(X_ind - X_cf) / X_cf)
            else:
                X_ind, rel = None, None
            occ_ok = bool(
                chk["hermiticity"] <= HERM_TOL
                and chk["orthonormality"] <= ORTH_TOL
                and chk["min_eig"] >= -OCC_TOL
                and chk["max_eig"] <= 1.0 + OCC_TOL
                and abs(chk["trace_PS"] - N_int) <= TRACE_TOL
            )
            quad_ok = bool(third_valid and spread <= I_SPREAD_TOL)
            ind_x_ok = bool(compact and rel is not None and rel <= X_IND_REL_TOL)
            r_lower = conservative_ratio_lower(ratio, rel, spread, dev)
            exceeds_raw = bool(core.exceeds_ps(ratio))
            exceeds_bar = bool(r_lower is not None and core.exceeds_ps(r_lower))
            qualified = bool(occ_ok and quad_ok and ind_x_ok and exceeds_bar)
            entry = dict(N=N_int, N_phys=float(chk["trace_PS"]),
                         n_sites=int(rec.get("n_sites", N_int)),
                         n_basis=int(st.g.n),
                         family=rec["family"], params=rec["params"],
                         X_closed=float(X_cf), X_independent=X_ind,
                         X_rel_diff=rel,
                         independent_route_used=bool(compact),
                         I_partition_ref=float(I1), I_partition_alt=float(I2),
                         I_third=float(I3), third_scheme=scheme, third_quadrature_valid=third_valid,
                         I_spread=float(spread), ratio=float(ratio), ratio_recorded=float(rec["ratio"]),
                         rebuild_deviation=float(dev),
                         conservative_ratio_lower=r_lower,
                         conservative_lower_formula="r * (1 - delta_X) / (1 + delta_I) - delta_rebuild (numerical cross-check screen, not interval arithmetic)",
                         cube_test=float(core.cube_test(ratio)),
                         exceeds_C1=bool(ratio > core.C_1_PLAN),
                         exceeds_CPS=exceeds_raw,
                         gate_checks=dict(rebuild_ok=True, occ_ok=occ_ok,
                                          quadrature_ok=quad_ok, independent_X_ok=ind_x_ok,
                                          exceeds_CPS_raw=exceeds_raw,
                                          exceeds_CPS_conservative_lower=exceeds_bar,
                                          qualified_counterexample_candidate=qualified),
                         checks=chk)
            report.append(entry)
            if qualified:
                flagged.append(entry)
            elif exceeds_raw:
                raw_unverified.append(entry)

    p1 = json.loads((OUT / "part1_results.json").read_text())
    target_set_complete = bool(
        not missing_targets
        and not failures
        and set(TARGET_NS).issubset({e["N"] for e in report})
    )
    summary = dict(gate="triple_check",
                   partial=False,
                   target_Ns=list(TARGET_NS),
                   missing_targets=missing_targets,
                   target_set_complete=target_set_complete,
                   cube_test=dict(at_C_PS=core.cube_test(core.C_PS),
                                  at_C_PS_plus_1e9=core.cube_test(core.C_PS * (1 + 1e-9)),
                                  exact_decimal_residual_relative_90d=exact_dec_rel,
                                  cube_test_precision_digits=60,
                                  self_check_precision_digits=90,
                                  input_precision_note=(
                                      "Per-state cube_test uses 60-digit Decimal arithmetic to eliminate "
                                      "rounding in the cubic comparison 32*pi*1000^3*r^3 - 81*1174^3 only "
                                      "(the algebraic identity self-check exact_decimal_residual_relative_90d "
                                      "is evaluated at 90-digit precision); upstream r = X/I is a binary64 "
                                      "quadrature quantity subject to numerical cross-check error bars, not "
                                      "a rigorous interval-arithmetic enclosure.")),
                   part2_report=report, rebuild_failures=failures,
                   part1=dict(C1=p1["C1"], droplet=p1["droplet"],
                              max_overlap=p1["max_overlap"], max_fractional=p1["max_fractional"],
                              exceeds_C1=p1["exceeds_C1"], exceeds_CPS=p1["exceeds_CPS"]),
                   flagged_counterexamples=flagged,
                   unverified_raw_exceedances=raw_unverified,
                   thresholds=dict(rebuild_tol=REBUILD_TOL, herm_tol=HERM_TOL, orth_tol=ORTH_TOL,
                                   occ_tol=OCC_TOL, trace_tol=TRACE_TOL,
                                   I_spread_tol=I_SPREAD_TOL, X_ind_rel_tol=X_IND_REL_TOL),
                   rebuild_tolerance=REBUILD_TOL,
                   note=("independent X route (Lmax=6) used only for compact configurations "
                         "(max centre radius <= 4 and <= 13 primitives); missing values are JSON null. "
                         "The two partition I rules share exponent 8 and differ only in node counts "
                         "(56,14,24) vs (72,18,30); the third rule is cylindrical (collinear) or "
                         "single-origin spherical (valid when rmax <= 8). The conservative lower bound "
                         "r*(1-delta_X)/(1+delta_I)-delta_rebuild is a numerical cross-check screen, "
                         "not a rigorous interval certificate."),
                   seconds=time.monotonic() - t0)
    args.output.write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")
    args.log.write_text("\n".join(lines) + "\n")

    if failures:
        log(f"GATE FAILED CLOSED: {len(failures)} failure(s) -> exiting non-zero")
        args.log.write_text("\n".join(lines) + "\n")
        sys.exit(1)
    if flagged:
        if args.output == OUT / "verify_gate_G.json":
            (OUT / "counterexample_candidate.json").write_text(
                json.dumps(dict(status="CANDIDATE_REQUIRES_VERIFICATION", entries=flagged), indent=2,
                           allow_nan=False) + "\n")
        log(f"FROZEN counterexample candidate(s) (requires exact/Lean verification): {len(flagged)}")
    elif raw_unverified:
        log(f"UNVERIFIED raw exceedance(s) failed full gate checks: {len(raw_unverified)}")
    else:
        log("no candidate exceeds C_PS; counterexample_candidate.json not written")
    log(f"elapsed {time.monotonic()-t0:.1f} s")
    args.log.write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
