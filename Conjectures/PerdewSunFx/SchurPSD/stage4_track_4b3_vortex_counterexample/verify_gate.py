"""WP-4B-3 independent verification gate (complex + large-N + Lane--Emden).

For every scanned state (and especially any raw C_PS exceedance) the gate
rebuilds the state from its saved orbital parameters and applies independent
cross-checks before any verdict is emitted:

  (1) Full reconstruction: S, P rebuilt from the recorded orbital coefficients
      and occupations; verify P = C diag(n) C^dagger, Hermiticity P = P^dagger
      and S = S^dagger, S positive definite, generalised occupations
      0 <= lambda_i <= 1 from (S^{1/2} P S^{1/2}), the exact physical trace
      N_phys = tr(P S) against sum(occ) and the saved trace (TRACE_TOL; saved
      trace_PS MUST be present and finite), integer N for projections, and the
      rebuilt exchange against the saved value (REBUILD_TOL; saved X MUST be
      present and finite).
  (2) Independent exchange X: analytic Cartesian-Gaussian ERI vs a genuinely
      different route -- closed-form erf (pure s), axisymmetric Fourier (coaxial
      chains) or Fourier-space Coulomb quadrature (general p/d/f).
  (3) Independent denominator I: two estimates that must agree within tolerance
      -- the exact axisymmetric reduction at two orders (coaxial chains) or two
      independent Becke fuzzy-Voronoi partitions (general states).
  (4) Gauge-invariant REAL-SPACE ring invariant on the actual reconstructed
      kernel, re-verified directly at the SAVED spatial witnesses in 60-digit
      Decimal across ALL genuinely complex states in the scan.

Strict tri-state verdict with raw exceedances ALWAYS preserved:
  GATE_FAILED  if any input/schema/coverage/reconstruction/trace/precision gate
               fails (raw_exceedances_scan/rebuilt still populated);
  CANDIDATE_REQUIRES_VERIFICATION  else if any raw scan OR rebuilt exceedance;
  UNDECIDED    otherwise.
A raw scan exceedance is NEVER overwritten by its rebuilt value, NEVER dropped
on malformed sibling rows, and NEVER downgraded to UNDECIDED.

All JSON is strict RFC 8259 (no NaN/Infinity, no duplicate keys, no personal
paths).
"""
from __future__ import annotations

import argparse
import json
import math
import re
import time
from pathlib import Path

import numpy as np

import b3core as core
import b3fourier as fo
import b3states as st

OUT = Path(__file__).resolve().parent

HERM_TOL = 1e-10
ORTH_TOL = 1e-8
OCC_TOL = 1e-8
TRACE_TOL = 1e-6                 # |tr(PS) - sum(occ)| and |tr(PS) - saved trace|
REBUILD_TOL = 1e-6               # rebuilt exchange vs saved exchange (same engine)
RATIO_SCAN_TOL = 5e-3            # rebuilt ratio vs COARSE scan ratio (different I grid)
RING_GATE = 1e-6                 # gauge-invariant complexity threshold
RING_HP_TOL = 1e-9               # float vs 60-digit Decimal real-space ring agreement
I_SPREAD_TOL = 1e-5              # two independent I estimates
X_REL_TOL = 1e-5                 # analytic ERI vs independent route

BECKE_A = dict(order=(48, 22, 44), power=8.0)
BECKE_B = dict(order=(72, 30, 60), power=13.0)
AXIAL_FOURIER_ORDERS = ((90, 60), (120, 90))
AXIAL_FOURIER_KMAX = 24.0

TARGET_N = {4, 8, 12, 16, 20, 24, 32}
F3_REQUIRED_LR = {2.0, 1.5, 1.2}
F3_CONV_LR = {1.5, 1.2}


def _is_finite_num(v) -> bool:
    if not isinstance(v, (int, float)) or isinstance(v, bool):
        return False
    try:
        return math.isfinite(float(v))
    except OverflowError:
        return False


def _is_valid_witness(w) -> bool:
    if not isinstance(w, list) or len(w) != 3:
        return False
    for pt in w:
        if not isinstance(pt, list) or len(pt) != 3:
            return False
        if not all(_is_finite_num(c) for c in pt):
            return False
    return True


def _sites_of(basis):
    uniq = []
    for row in basis.A:
        if not any(np.allclose(row, u) for u in uniq):
            uniq.append(row)
    return np.array(uniq)


def _lmax(rec) -> int:
    if not isinstance(rec, dict):
        return -1
    inner = rec.get("record")
    if not isinstance(inner, dict):
        return -1
    powers = inner.get("powers")
    if not isinstance(powers, list) or not powers:
        return -1
    try:
        arr = np.asarray(powers)
        if arr.ndim != 2 or arr.shape[0] == 0:
            return -1
        return int(arr.sum(axis=1).max())
    except Exception:  # noqa: BLE001
        return -1


def _pos_overflow_int(v) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v > 0 and not _is_finite_num(v)


def _pos_overflow_int_str(v) -> bool:
    if not isinstance(v, str):
        return False
    s = v.strip()
    if not s or not s.isascii() or not s.isdigit() or s.startswith("0"):
        return False
    if len(s) > 309:
        return True
    try:
        return not math.isfinite(float(s))
    except OverflowError:
        return True


def _normalize_raw_scalar(v):
    if _is_finite_num(v):
        return float(v)
    if _pos_overflow_int(v):
        try:
            return str(v)
        except ValueError:
            return "<overflow_int>"
    if _pos_overflow_int_str(v):
        return v.strip()
    if isinstance(v, str) and v.startswith("<nonfinite_float:") and v.endswith(">"):
        return v
    return None


def _scan_raw_exceed(r) -> bool:
    """A raw scan exceedance: raw ratio >= C_PS, X/I >= C_PS, OR cube_test > 0 (verbatim)."""
    if not isinstance(r, dict):
        return False
    ratio = r.get("ratio")
    cube = r.get("cube_test")
    ratio_hit = bool(
        (_is_finite_num(ratio) and (float(ratio) >= core.C_PS or core.exceeds_ps(float(ratio))))
        or _pos_overflow_int(ratio)
        or _pos_overflow_int_str(ratio)
    )
    cube_hit = bool(
        (_is_finite_num(cube) and float(cube) > 0.0)
        or _pos_overflow_int(cube)
        or _pos_overflow_int_str(cube)
    )
    calc_hit = False
    x_val, i_val = r.get("X"), r.get("I")
    if _is_finite_num(x_val) and _is_finite_num(i_val) and float(i_val) > 0.0:
        calc_r = float(x_val) / float(i_val)
        calc_hit = bool(math.isfinite(calc_r) and (calc_r >= core.C_PS or core.exceeds_ps(calc_r)))
    return ratio_hit or cube_hit or calc_hit or bool(r.get("exceeds_CPS_raw") is True)


def _json_safe(obj):
    if isinstance(obj, float):
        return obj if math.isfinite(obj) else f"<nonfinite_float:{obj}>"
    if isinstance(obj, list):
        return [_json_safe(x) for x in obj]
    if isinstance(obj, dict):
        return {k: _json_safe(v) for k, v in obj.items()}
    return obj


def _compact(r) -> dict:
    if not isinstance(r, dict):
        return dict(family=None, label=None, params=None, ratio=None, cube_test=None,
                    exceeds_CPS_raw=True, malformed_record=True)
    return dict(
        family=_json_safe(r.get("family")),
        label=_json_safe(r.get("label")),
        params=_json_safe(r.get("params")),
        ratio=_normalize_raw_scalar(r.get("ratio")),
        cube_test=_normalize_raw_scalar(r.get("cube_test")),
        exceeds_CPS_raw=bool(r.get("exceeds_CPS_raw") is True),
    )


def _sanitize_exc(exc: Exception) -> str:
    if isinstance(exc, OSError):
        return f"OSError(errno={exc.errno}): {exc.strerror}"
    return re.sub(r"/(?:home|mnt|Users)/[^\n]+", "<path>", str(exc))


def extract_raw_scan_exceedances(scan) -> list[dict]:
    """Extract ALL readable raw exceedances from both rows and top-level
    raw_exceedances BEFORE any schema/coverage filtering, never raising."""
    if not isinstance(scan, dict):
        return []
    out = []
    seen = set()

    def _add(item, force=False):
        if not isinstance(item, dict):
            return
        if not force and not _scan_raw_exceed(item):
            return
        comp = _compact(item)
        key = json.dumps(comp, sort_keys=True, default=str)
        if key not in seen:
            seen.add(key)
            out.append(comp)

    rows = scan.get("rows")
    if isinstance(rows, list):
        for r in rows:
            _add(r, force=False)
    top_raw = scan.get("raw_exceedances")
    if isinstance(top_raw, list):
        for r in top_raw:
            _add(r, force=True)
    return out


def _row_has_basic_schema(r) -> list[str]:
    errs = []
    if not isinstance(r, dict):
        return ["row is not an object"]
    for k in ("family", "label", "params"):
        if not isinstance(r.get(k), str) or not r.get(k):
            errs.append(f"missing/invalid {k}")
    if not _is_finite_num(r.get("ratio")) or float(r["ratio"]) < 0.0:
        errs.append("missing/invalid ratio")
    if not _is_finite_num(r.get("trace_PS")):
        errs.append("missing/non-finite trace_PS")
    if not _is_finite_num(r.get("X")) or float(r["X"]) < 0.0:
        errs.append("missing/invalid X")
    if not _is_finite_num(r.get("I")) or float(r["I"]) <= 0.0:
        errs.append("missing/non-positive I")
    elif _is_finite_num(r.get("X")) and _is_finite_num(r.get("ratio")):
        calc_r = float(r["X"]) / float(r["I"])
        if not math.isfinite(calc_r) or abs(calc_r - float(r["ratio"])) > 1e-9 * max(abs(calc_r), 1.0):
            errs.append("ratio inconsistent with X/I")
    if "ring_invariant" in r and not _is_finite_num(r.get("ring_invariant")):
        errs.append("non-finite ring_invariant")
    inner = r.get("record")
    if not isinstance(inner, dict):
        errs.append("missing/invalid record")
    else:
        for rk in ("centres", "exponents", "powers", "occ"):
            if rk not in inner or not isinstance(inner.get(rk), list) or len(inner[rk]) == 0:
                errs.append(f"record missing/empty {rk}")
    return errs


def validate_scan(scan) -> list[str]:
    """Input/schema/coverage validation -> list of global GATE_FAILED issues."""
    issues = []
    if not isinstance(scan, dict):
        return ["scan root is not a JSON object"]
    rows = scan.get("rows")
    if not isinstance(rows, list) or not rows:
        issues.append("scan has no rows")
        return issues
    if type(scan.get("n_states")) is not int or scan.get("n_states") != len(rows):
        issues.append(f"n_states {scan.get('n_states')} != len(rows) {len(rows)}")

    keys = []
    fams = set()
    f2n = set()
    f3lr = set()
    for idx, r in enumerate(rows):
        row_errs = _row_has_basic_schema(r)
        if row_errs:
            issues.append(f"row[{idx}] malformed: {'; '.join(row_errs)}")
            continue
        keys.append((r["family"], r["label"], r["params"]))
        fams.add(r["family"])
        if r["family"] == "F2":
            try:
                f2n.add(int(str(r["params"]).split("N=")[1].split(",")[0]))
            except (IndexError, ValueError):
                pass
        if r["family"] == "F3":
            try:
                f3lr.add(round(float(str(r["params"]).split("=")[-1]), 6))
            except ValueError:
                pass

    if len(set(keys)) != len(keys):
        issues.append("duplicate (family,label,params) state keys in scan")
    for f in ("F1", "F2", "F3"):
        if f not in fams:
            issues.append(f"family {f} absent")
    missing_n = TARGET_N - f2n
    if missing_n:
        issues.append(f"F2 missing target N {sorted(missing_n)}")
    missing_lr = {x for x in F3_REQUIRED_LR if round(x, 6) not in f3lr}
    if missing_lr:
        issues.append(f"F3 missing required L/R {sorted(missing_lr)}")
    if "raw_exceedances" in scan:
        top_raw = scan["raw_exceedances"]
        if not isinstance(top_raw, list):
            issues.append("top-level raw_exceedances is not a list")
        else:
            for idx, item in enumerate(top_raw):
                if not isinstance(item, dict):
                    issues.append(f"raw_exceedances[{idx}] is not an object")
                    continue
                for k in ("family", "label", "params"):
                    if not isinstance(item.get(k), str) or not item.get(k):
                        issues.append(f"raw_exceedances[{idx}] missing/invalid {k}")
    return issues


def audit_all_complex_witnesses(rows) -> tuple[dict, list[str]]:
    """Lightweight 60-digit Decimal verification of SAVED spatial witnesses
    across ALL rows claiming ring_invariant > RING_GATE (all 121 states)."""
    issues = []
    checked = 0
    passed = 0
    max_rel_dev = 0.0
    failures = []
    for idx, r in enumerate(rows):
        if not isinstance(r, dict):
            continue
        ri = r.get("ring_invariant")
        claimed = (_is_finite_num(ri) and float(ri) > RING_GATE) or r.get("ring_class") == "genuinely_complex"
        if not claimed:
            continue
        checked += 1
        key = f"{r.get('family')} {r.get('label')} {r.get('params')}"
        wit = r.get("ring_witness")
        inner = r.get("record")
        if not _is_finite_num(ri) or not _is_valid_witness(wit) or not isinstance(inner, dict):
            msg = f"complex row[{idx}] ({key}) missing/invalid saved witness or record"
            issues.append(msg)
            failures.append(msg)
            continue
        try:
            hp_val = core.realspace_ring_hp(inner, wit)
        except Exception as exc:  # noqa: BLE001
            msg = f"complex row[{idx}] ({key}) 60-digit Decimal witness eval failed: {exc}"
            issues.append(msg)
            failures.append(msg)
            continue
        rel_dev = abs(hp_val - float(ri)) / max(abs(float(ri)), 1e-30)
        if hp_val <= RING_GATE or rel_dev > RING_HP_TOL:
            msg = (f"complex row[{idx}] ({key}) saved witness failed 60-digit Decimal check "
                   f"(saved={float(ri):.9g}, hp={hp_val:.9g}, rel_dev={rel_dev:.2e})")
            issues.append(msg)
            failures.append(msg)
        else:
            passed += 1
            if rel_dev > max_rel_dev:
                max_rel_dev = rel_dev
    summary = dict(
        n_checked=checked,
        n_passed=passed,
        n_failed=len(failures),
        max_rel_dev=float(max_rel_dev),
        failures=failures,
    )
    return summary, issues


def build_todo(rows, top):
    """Verified gate set: top ratios + ALL raw exceedances + all F3 + top complex
    + ALL l=3 (f) + top l=2 (d) + shell states + all N>=16 coaxial chains."""
    valid_rows = [r for r in rows if isinstance(r, dict) and isinstance(r.get("family"), str)
                  and isinstance(r.get("label"), str) and isinstance(r.get("params"), str)]
    finite = [r for r in valid_rows if _is_finite_num(r.get("ratio"))]
    top_r = sorted(finite, key=lambda r: -float(r["ratio"]))[:top]
    forced = [r for r in valid_rows if _scan_raw_exceed(r)]
    f3 = [r for r in valid_rows if r["family"] == "F3"]
    complexers = sorted([r for r in valid_rows if _is_finite_num(r.get("ring_invariant"))
                         and float(r["ring_invariant"]) > RING_GATE],
                        key=lambda r: -float(r["ring_invariant"]))[:8]
    f_states = [r for r in valid_rows if _lmax(r) >= 3]
    d_states = sorted([r for r in finite if _lmax(r) == 2], key=lambda r: -float(r["ratio"]))[:5]
    shells = [r for r in valid_rows if r["label"] == "vortex_shell_rank3"]

    def chain_n(r):
        try:
            return int(str(r["params"]).split("N=")[1].split(",")[0])
        except (IndexError, ValueError):
            return 0
    chains = [r for r in valid_rows if "chain" in r["params"] and chain_n(r) >= 16]
    seen, todo = set(), []
    for r in top_r + forced + f3 + complexers + f_states + d_states + shells + chains:
        key = (r["family"], r["label"], r["params"])
        if key not in seen:
            seen.add(key)
            todo.append(r)
    return todo, dict(n_top=len(top_r), n_forced=len(forced), n_f3=len(f3),
                      n_complex=len(complexers), n_f=len(f_states), n_d=len(d_states),
                      n_shell=len(shells), n_chain=len(chains))


def independent_X(basis, P, info):
    """Independent exchange cross-check value, self-convergence, route label."""
    if basis.is_pure_s():
        return float(basis.exchange_erf(P)), 0.0, "erf_closed_form"
    if info is not None:
        xs = [fo.fourier_exchange_axial(basis, P, info["axis"], order=o,
                                        k_max=AXIAL_FOURIER_KMAX) for o in AXIAL_FOURIER_ORDERS]
        return xs[-1], abs(xs[-1] - xs[0]) / max(abs(xs[-1]), 1e-30), "fourier_axial"
    kmax = 13.0 + 3.0 * basis.Lmax
    if basis.n <= 16:
        orders = [(40 + 6 * basis.Lmax, 30, 60), (56 + 8 * basis.Lmax, 40, 80)]
    elif basis.n <= 28:
        orders = [(30, 18, 36), (40, 24, 48)]
    else:
        orders = [(24, 14, 28), (30, 18, 36)]
    vals = [fo.fourier_exchange(basis, P, order=o, k_max=kmax) for o in orders]
    return vals[-1], abs(vals[-1] - vals[0]) / max(abs(vals[-1]), 1e-30), "fourier"


def independent_I(basis, P, state, info, rho_fn):
    """Two independent I estimates, their relative spread, and the route label."""
    if info is not None:
        Ia, Ib, route = core.axial_moment_pair(basis, P, info, rho_fn=rho_fn)
    else:
        sites = _sites_of(basis)
        Ia = core.beck_moment(basis, None, BECKE_A["order"], sites, power=BECKE_A["power"], rho_fn=rho_fn)
        Ib = core.beck_moment(basis, None, BECKE_B["order"], sites, power=BECKE_B["power"], rho_fn=rho_fn)
        route = "becke_x2"
    spread = abs(Ia - Ib) / max(min(abs(Ia), abs(Ib)), 1e-30)
    return float(Ia), float(Ib), float(spread), route


def laneemden_convergence(basis, rho_fn, sites):
    """Separate radial and angular Becke convergence (fixed partition power 8)."""
    base = dict(power=8.0)

    def I(order):
        return core.beck_moment(basis, None, order, sites, power=base["power"], rho_fn=rho_fn)
    r_lo = I((36, 22, 44))
    r_hi = I((64, 22, 44))
    a_lo = I((48, 18, 36))
    a_hi = I((48, 30, 60))
    return dict(partition_power=base["power"],
                radial_orders=[36, 64], radial_rel_diff=float(abs(r_lo / r_hi - 1.0)),
                angular_orders=[[18, 36], [30, 60]], angular_rel_diff=float(abs(a_lo / a_hi - 1.0)),
                I_radial_lo=float(r_lo), I_radial_hi=float(r_hi),
                I_angular_lo=float(a_lo), I_angular_hi=float(a_hi))


def verify_one(rec, log):
    state = st.State.from_record(rec["record"])
    basis = state.basis
    S = basis.S
    P = state.P()
    n = basis.n
    info = core.axial_chain_info(basis)

    validity_issues = []
    precision_issues = []

    # (1) reconstruction and physical checks
    herm_P = float(np.max(np.abs(P - P.conj().T)))
    herm_S = float(np.max(np.abs(S - S.T)))
    evS = np.linalg.eigvalsh(S)
    if evS.min() <= 0:
        validity_issues.append(f"overlap not positive definite (min eig {evS.min():.3e})")
    chk = state.checks()
    N_phys = chk["trace_PS"]
    sum_occ = float(np.sum(state.occ))
    if chk["orthonormality"] > ORTH_TOL:
        validity_issues.append(f"orbitals not S-orthonormal ({chk['orthonormality']:.2e})")
    if herm_P > HERM_TOL:
        validity_issues.append(f"P not Hermitian ({herm_P:.2e})")
    if herm_S > HERM_TOL:
        validity_issues.append(f"S not symmetric ({herm_S:.2e})")
    if chk["min_occ"] < -OCC_TOL or chk["max_occ"] > 1.0 + OCC_TOL:
        validity_issues.append(f"occupations out of [0,1] ([{chk['min_occ']:.3e},{chk['max_occ']:.3e}])")

    # (1b) physical trace: tr(PS) vs sum(occ) and vs the saved trace (MANDATORY finite);
    # integer N for projections (all occ in {0,1}).
    saved_trace = rec.get("trace_PS")
    is_projection = bool(np.all((np.abs(state.occ) < OCC_TOL) | (np.abs(state.occ - 1.0) < OCC_TOL)))
    if abs(N_phys - sum_occ) > TRACE_TOL:
        validity_issues.append(f"tr(PS) {N_phys:.9f} != sum(occ) {sum_occ:.9f} ({abs(N_phys-sum_occ):.2e})")
    if not _is_finite_num(saved_trace):
        validity_issues.append("missing or non-finite saved trace_PS")
    elif abs(N_phys - float(saved_trace)) > TRACE_TOL:
        validity_issues.append(
            f"tr(PS) {N_phys:.9f} != saved trace {float(saved_trace):.9f} ({abs(N_phys-float(saved_trace)):.2e})"
        )
    if is_projection and abs(N_phys - round(N_phys)) > TRACE_TOL:
        validity_issues.append(f"projection trace {N_phys:.9f} not integer ({abs(N_phys-round(N_phys)):.2e})")

    # (2) exchange: rebuilt vs saved (MANDATORY finite; same engine, deterministic),
    # then the genuinely independent route.
    X_cf = basis.exchange(P)
    saved_X = rec.get("X")
    if not _is_finite_num(saved_X):
        validity_issues.append("missing or non-finite saved X")
        rebuild_X_dev = None
    else:
        rebuild_X_dev = abs(X_cf - float(saved_X)) / max(abs(float(saved_X)), 1e-30)
        if rebuild_X_dev > REBUILD_TOL:
            validity_issues.append(f"rebuilt X deviates from saved ({rebuild_X_dev:.2e})")
    X_ind, x_conv, x_route = independent_X(basis, P, info)
    x_rel = abs(X_ind - X_cf) / max(abs(X_cf), 1e-30)
    if x_rel > X_REL_TOL:
        precision_issues.append(f"analytic/{x_route} X spread ({x_rel:.2e}, self-conv {x_conv:.2e})")

    # (3) independent denominator I
    rho_fn = lambda pts: basis.density_orbital(state.orb_coeff, state.occ, pts)
    I_a, I_b, I_spread, I_route = independent_I(basis, P, state, info, rho_fn)
    if I_spread > I_SPREAD_TOL:
        precision_issues.append(f"I {I_route} spread ({I_spread:.2e})")
    ratio = X_cf / I_b

    # rebuild consistency vs the COARSE scan ratio (different I grid -> looser)
    saved_I = rec.get("I")
    if not _is_finite_num(saved_I) or float(saved_I) <= 0.0:
        validity_issues.append("missing or non-positive saved I")
    saved_ratio = rec.get("ratio")
    if not _is_finite_num(saved_ratio):
        validity_issues.append("missing or non-finite saved ratio")
        dev = None
    else:
        if _is_finite_num(saved_X) and _is_finite_num(saved_I) and float(saved_I) > 0.0:
            saved_calc = float(saved_X) / float(saved_I)
            if not math.isfinite(saved_calc) or abs(saved_calc - float(saved_ratio)) > 1e-9 * max(abs(saved_calc), 1.0):
                validity_issues.append(
                    f"saved ratio {float(saved_ratio):.9g} inconsistent with saved X/I {saved_calc:.9g}"
                )
        dev = abs(ratio - float(saved_ratio)) / max(abs(float(saved_ratio)), 1e-30)
        if dev > RATIO_SCAN_TOL:
            validity_issues.append(f"rebuilt ratio deviates from scan ({dev:.2e})")

    scan_exceeds = _scan_raw_exceed(rec)
    cube = float(core.cube_test(ratio)) if np.isfinite(ratio) else None
    rebuilt_exceeds = bool(
        np.isfinite(ratio) and (float(ratio) >= core.C_PS or core.exceeds_ps(float(ratio))
                                or (cube is not None and cube > 0.0))
    )

    # (4) gauge-invariant REAL-SPACE ring: verify SAVED spatial witnesses directly
    # in 60-digit Decimal (never re-search to mask a bad/tampered saved witness).
    saved_ri = rec.get("ring_invariant")
    saved_wit = rec.get("ring_witness")
    saved_claims_complex = (
        (_is_finite_num(saved_ri) and float(saved_ri) > RING_GATE)
        or rec.get("ring_class") == "genuinely_complex"
    )
    ring_hp = None
    ring_hp_dev = None
    if saved_claims_complex:
        if not _is_finite_num(saved_ri) or not _is_valid_witness(saved_wit):
            validity_issues.append("genuinely_complex state missing/invalid saved ring_witness or ring_invariant")
            rs_val = float(saved_ri) if _is_finite_num(saved_ri) else 0.0
            rs_wit = None
        else:
            rs_val = float(saved_ri)
            rs_wit = saved_wit
            ring_hp = core.realspace_ring_hp(rec["record"], saved_wit)
            ring_hp_dev = abs(ring_hp - rs_val) / max(abs(rs_val), 1e-30)
            if ring_hp <= RING_GATE or ring_hp_dev > RING_HP_TOL:
                validity_issues.append(
                    f"saved real-space ring witness failed 60-digit Decimal check "
                    f"(saved={rs_val:.9g}, hp={ring_hp:.9g}, rel_dev={ring_hp_dev:.2e})"
                )
        genuinely_complex = bool(ring_hp is not None and ring_hp > RING_GATE)
    else:
        rs_val, rs_wit_fresh, _ = state.max_realspace_ring()
        rs_wit = [[float(c) for c in p] for p in rs_wit_fresh] if rs_wit_fresh is not None else None
        if rs_val > RING_GATE:
            validity_issues.append(
                f"scan marked state non-complex but reconstructed kernel has ring={rs_val:.2e} > {RING_GATE}"
            )
            genuinely_complex = True
        else:
            genuinely_complex = False

    le_conv = None
    if rec["family"] == "F3":
        try:
            lr = round(float(str(rec["params"]).split("=")[-1]), 6)
        except ValueError:
            lr = None
        if lr in {round(x, 6) for x in F3_CONV_LR}:
            le_conv = laneemden_convergence(basis, rho_fn, _sites_of(basis))

    issues = validity_issues + precision_issues
    entry = dict(
        family=rec["family"], label=rec["label"], params=rec["params"],
        n_prim=n, n_orb=int(state.orb_coeff.shape[1]), is_projection=is_projection,
        N_phys=N_phys, sum_occ=sum_occ,
        saved_trace=float(saved_trace) if _is_finite_num(saved_trace) else None,
        X_analytic=float(X_cf),
        X_saved=float(saved_X) if _is_finite_num(saved_X) else None,
        rebuild_X_rel_dev=float(rebuild_X_dev) if rebuild_X_dev is not None else None,
        X_independent=float(X_ind), X_independent_route=x_route,
        X_rel_diff=float(x_rel), X_independent_self_conv=float(x_conv),
        I_a=float(I_a), I_b=float(I_b), I_spread=float(I_spread), I_route=I_route,
        ratio=float(ratio),
        ratio_scan=float(saved_ratio) if _is_finite_num(saved_ratio) else None,
        ratio_scan_rel_dev=float(dev) if dev is not None else None,
        cube_test=cube,
        ring_invariant=float(rs_val),
        ring_class=("genuinely_complex" if genuinely_complex else "no_nonzero_ring_on_probe_grid"),
        ring_witness=rs_wit if genuinely_complex else None,
        ring_invariant_hp_decimal=ring_hp, ring_hp_rel_dev=ring_hp_dev,
        genuinely_complex=genuinely_complex,
        occupations=[chk["min_occ"], chk["max_occ"]],
        hermiticity_P=herm_P, overlap_min_eig=float(evS.min()),
        orthonormality=chk["orthonormality"],
        exceeds_C1=bool(ratio > core.C_1_REF),
        scan_exceeds_CPS_raw=scan_exceeds,
        rebuilt_exceeds_CPS=rebuilt_exceeds,
        laneemden_convergence=le_conv,
        validity_issues=validity_issues,
        precision_issues=precision_issues,
        gate_issues=issues,
    )
    status = "ok" if not issues else ("INVALID" if validity_issues else "prec")
    log(f"  {rec['family']} {rec['label']:20s} {rec['params']:26s} "
        f"ratio={ratio:.9f} X(rel {x_rel:.1e}) I[{I_route}](spread {I_spread:.1e}) "
        f"ring={rs_val:.2e} [{status}]"
        + ("  ***SCAN-RAW-EXCEED***" if scan_exceeds else "")
        + ("  ***REBUILT-EXCEED***" if rebuilt_exceeds else ""))
    return entry


def assemble_verdict(global_issues, report, raw_scan):
    """Strict precedence. raw_scan is ALWAYS every readable raw exceedance
    from the scan (rows + top-level raw_exceedances); raw_rebuilt is every
    verified rebuilt exceedance. Neither is ever suppressed."""
    raw_rebuilt = [dict(family=e["family"], label=e["label"], params=e["params"],
                        ratio=e["ratio"], cube_test=e.get("cube_test"))
                   for e in report if e.get("rebuilt_exceeds_CPS")]
    bad = [e for e in report if e.get("validity_issues") or e.get("precision_issues")]
    if global_issues or bad:
        verdict = "GATE_FAILED"
    elif raw_scan or raw_rebuilt:
        verdict = "CANDIDATE_REQUIRES_VERIFICATION"
    else:
        verdict = "UNDECIDED"
    return verdict, raw_scan, raw_rebuilt, bad


VERDICT_POLICY = (
    "Strict precedence. (1) Any input/schema/coverage/reconstruction/trace/precision "
    "gate failure emits GATE_FAILED; raw_exceedances_scan AND raw_exceedances_rebuilt are "
    "still populated. (2) Otherwise, if raw_exceedances_scan OR raw_exceedances_rebuilt is "
    "non-empty, the verdict is CANDIDATE_REQUIRES_VERIFICATION (pending exact/interval or "
    "Lean certification). (3) Otherwise UNDECIDED. raw_exceedances_scan is EVERY readable "
    "scan exceedance (raw ratio >= C_PS, cube_test > 0, exceeds_CPS_raw, or top-level "
    "raw_exceedances), recorded verbatim before filtering and never overwritten by its "
    "rebuilt value nor downgraded to UNDECIDED. Validity failures (reconstruction, Hermiticity, "
    "S positive-definiteness, occupations outside [0,1], trace, rebuilt-exchange, saved "
    "real-space ring witness 60-digit Decimal check) and precision failures (independent-X or "
    "two-estimate-I spread beyond tolerance) both block the gate; there is no 'conservative "
    "upper bound' claim.")


def _tolerances_dict() -> dict:
    return dict(hermiticity=HERM_TOL, orthonormality=ORTH_TOL, occupation=OCC_TOL,
                trace=TRACE_TOL, rebuild_X=REBUILD_TOL, ratio_scan=RATIO_SCAN_TOL,
                I_spread=I_SPREAD_TOL, X_rel=X_REL_TOL, ring_gate=RING_GATE,
                ring_hp_decimal=RING_HP_TOL)


def _failed_gate_json(out, global_issues, raw_scan=None, extra=None):
    raw_scan_list = list(raw_scan) if raw_scan else []
    summary = dict(work_package="WP-4B-3", gate="complex_largeN_laneemden_independent",
                   C_PS=core.C_PS, C_1=core.C_1_REF,
                   tolerances=_tolerances_dict(),
                   verdict="GATE_FAILED", verdict_policy=VERDICT_POLICY,
                   global_issues=list(global_issues), n_verified=0,
                   n_invalid=0, n_precision_failures=0,
                   n_raw_exceedances_scan=len(raw_scan_list),
                   n_raw_exceedances_rebuilt=0,
                   raw_exceedances_scan=raw_scan_list, raw_exceedances_rebuilt=[],
                   invalid_states=[], precision_failures=[], report=[])
    if extra:
        summary.update(extra)
    core.dump_json_strict(summary, out)
    print(f"verdict=GATE_FAILED  global_issues={global_issues}  "
          f"raw_exceedances_scan={len(raw_scan_list)}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scan", default=str(OUT / "scan_results.json"))
    ap.add_argument("--out", default=str(OUT / "verify_gate.json"))
    ap.add_argument("--top", type=int, default=30, help="verify this many top-ratio states")
    args = ap.parse_args()

    # strict JSON load: a malformed scan (bad JSON / duplicate keys / NaN) is a
    # clean GATE_FAILED, never an uncaught exception.
    try:
        scan = core.load_json_strict(args.scan)
    except (ValueError, OSError) as exc:
        _failed_gate_json(args.out, [f"scan JSON load failed: {_sanitize_exc(exc)}"])
        return

    # Extract ALL readable raw exceedances FIRST, before any validation or filtering.
    raw_scan = extract_raw_scan_exceedances(scan)
    global_issues = validate_scan(scan)
    rows = scan.get("rows") if isinstance(scan, dict) and isinstance(scan.get("rows"), list) else []
    if not rows:
        _failed_gate_json(args.out, global_issues or ["scan has no rows"],
                          raw_scan=raw_scan, extra=dict(n_scanned=0))
        return

    todo, breakdown = build_todo(rows, args.top)
    logs = []

    def log(m):
        print(m, flush=True)
        logs.append(m)

    # Lightweight 60-digit Decimal check on ALL saved complex witnesses across the full scan.
    hp_audit, hp_issues = audit_all_complex_witnesses(rows)
    global_issues.extend(hp_issues)
    log(f"audited saved 60-digit Decimal witnesses across all {hp_audit['n_checked']} complex rows: "
        f"passed={hp_audit['n_passed']}, failed={hp_audit['n_failed']}, max_rel_dev={hp_audit['max_rel_dev']:.2e}")

    log(f"verifying {len(todo)} states ({breakdown})")
    t0 = time.time()
    report = []
    for r in todo:
        try:
            report.append(verify_one(r, log))
        except Exception as exc:  # noqa: BLE001
            report.append(dict(family=r.get("family"), label=r.get("label"), params=r.get("params"),
                               validity_issues=[f"exception: {_sanitize_exc(exc)}"], precision_issues=[],
                               gate_issues=[f"exception: {_sanitize_exc(exc)}"],
                               ratio=None,
                               ratio_scan=float(r["ratio"]) if _is_finite_num(r.get("ratio")) else None,
                               scan_exceeds_CPS_raw=_scan_raw_exceed(r), rebuilt_exceeds_CPS=False))
            log(f"  {r.get('family')} {r.get('label')}: EXCEPTION {_sanitize_exc(exc)}")

    verdict, raw_scan_out, raw_rebuilt, bad = assemble_verdict(global_issues, report, raw_scan)
    invalid = [e for e in report if e.get("validity_issues")]
    precision = [e for e in report if e.get("precision_issues") and not e.get("validity_issues")]
    max_entry = max((e for e in report if _is_finite_num(e.get("ratio"))),
                    key=lambda e: float(e["ratio"]), default=None)

    summary = dict(
        work_package="WP-4B-3",
        gate="complex_largeN_laneemden_independent",
        C_PS=core.C_PS, C_1=core.C_1_REF,
        n_scanned=len(rows), n_verified=len(report),
        coverage=breakdown, global_issues=global_issues,
        all_complex_hp_audit=hp_audit,
        elapsed_s=time.time() - t0,
        tolerances=_tolerances_dict(),
        becke_partitions=dict(a=BECKE_A, b=BECKE_B),
        axial_fourier=dict(orders=[list(o) for o in AXIAL_FOURIER_ORDERS], k_max=AXIAL_FOURIER_KMAX),
        verdict=verdict, verdict_policy=VERDICT_POLICY,
        n_invalid=len(invalid), n_precision_failures=len(precision),
        n_raw_exceedances_scan=len(raw_scan_out), n_raw_exceedances_rebuilt=len(raw_rebuilt),
        n_genuinely_complex_verified=sum(1 for e in report if e.get("genuinely_complex")),
        max_verified_ratio=float(max_entry["ratio"]) if max_entry else None,
        max_verified_label=(f"{max_entry['family']} {max_entry['label']} {max_entry['params']}")
        if max_entry else None,
        raw_exceedances_scan=raw_scan_out,
        raw_exceedances_rebuilt=raw_rebuilt,
        invalid_states=invalid,
        precision_failures=precision,
        report=report,
    )
    core.dump_json_strict(summary, args.out)
    log(f"\nverdict={verdict}  max verified ratio={summary['max_verified_ratio']}  "
        f"({len(raw_scan_out)} raw scan exceedances, {len(raw_rebuilt)} raw rebuilt exceedances, "
        f"{len(invalid)} invalid, {len(precision)} precision failures) in {summary['elapsed_s']:.1f}s")


if __name__ == "__main__":
    main()
