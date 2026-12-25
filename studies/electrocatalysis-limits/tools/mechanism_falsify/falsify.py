"""CLI and core diagnostics for macroscopic-curve mechanism falsification.

Usage (from the repository root)::

    PYTHONPATH=studies/mechanism-falsification/tools python3 -B -m mechanism_falsify.falsify \
        --input data.csv --meta meta.json --out report.json

Alternatively run from ``studies/mechanism-falsification/tools``::

    python3 -B -m mechanism_falsify.falsify --input data.csv --meta meta.json --out report.json

CSV columns
-----------
Required: ``E_V`` and ``j_mA_cm2`` (or ``j_A_cm2``).
Optional: ``j_err`` (mA/cm^2, or ``j_err_mA_cm2``), ``c_M`` (reactant
concentration in M, enables C1 reaction-order analysis), ``FE`` or two product
columns ``FE_1``/``FE_2`` (or ``FE_A``/``FE_B``) for selectivity.

Metadata JSON keys (all optional)
---------------------------------
``T_K`` (default 298.15), ``R_u`` (ohm cm^2), ``j_L`` (mA/cm^2, scalar / list /
dict for multi-species), ``stoich_bounds`` (``{"r_min":..,"r_max":..}`` or
``{"steps":[{"n":..,"nu":..,"alpha":..},..]}``), ``ir_corrected`` (bool),
``reference_c_M``, ``assumptions`` (see ``DEFAULT_ASSUMPTIONS``),
``dataset_id``, ``source``, ``data_type``.

Verdicts per mechanism family are ``falsified``, ``consistent`` or ``unknown``
(plus ``requires_interaction_at_least`` for the attractive-Frumkin family).
A family is falsified only when every premise gate of the corresponding
theorem is ``satisfied`` and the one-sided 95% lower confidence bound of the
diagnostic statistic crosses the theorem threshold.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Any

import numpy as np

from . import __version__
from .estimator import (  # noqa: F401
    CURV_ATOL,
    DerivativeEstimate,
    estimate_derivatives,
    simultaneous_band,
    smooth_ln_j_at_data,
    tafel_f,
)
from .frumkin_inversion import inversion_report
from .theorems import THEOREMS, check_premises, theorem_manifest_hash

DEFAULT_ASSUMPTIONS: dict[str, Any] = {
    # A1/A2/A3 ideal unicyclic + first-order Nernst mass transport family
    "branch": None,
    "unicyclic": True,
    "products_buffered": True,
    "first_order_boundary_layer": True,
    "reaction_order_p_positive": True,
    "no_frumkin": True,
    "n_i_nonnegative": True,
    "stoich_nonnegative": True,
    "u_positive": None,
    # B1/B2/B3 Frumkin QE FrumkinParams single cycle
    "frumkin_QE_model": True,
    "frumkin_repulsive": True,
    "frumkin_g_gt_minus4": True,
    "gamma_in_0_1": True,
    "Gamma_in_1_4": True,
    "stable_branch": True,
    # C1 all-electrochemical unicyclic cycle
    "all_steps_electrochemical": True,
    "alpha_in_0_1": True,
    "nu_nonnegative": True,
    # C2 parallel-branch selectivity
    "linear_network": True,
    "unit_electron_number": None,
}

M7_WARNING = (
    "R_u not provided; uncorrected ohmic drop only strengthens negative curvature. "
    "Observed positive curvature remains conservative falsification evidence, but "
    "observed negative curvature cannot rule out true positive curvature."
)


# ---------------------------------------------------------------------------
# I/O helpers
# ---------------------------------------------------------------------------

def _to_float(x: Any) -> float | None:
    if x is None:
        return None
    if isinstance(x, str):
        s = x.strip()
        if s == "" or s.lower() in {"nan", "na", "n/a", "none", "null"}:
            return None
        try:
            v = float(s)
        except ValueError:
            return None
        return v if math.isfinite(v) else None
    try:
        v = float(x)
    except (TypeError, ValueError):
        return None
    return v if math.isfinite(v) else None


def load_csv(path: str | Path) -> dict:
    """Parse an experimental CSV into arrays plus parse warnings."""
    path = Path(path)
    warnings: list[str] = []
    with open(path, "r", encoding="utf-8-sig", newline="") as fh:
        reader = csv.DictReader(fh)
        if reader.fieldnames is None:
            raise ValueError(f"{path}: empty CSV")
        fields = [f.strip() for f in reader.fieldnames]
        reader.fieldnames = fields
        if "E_V" not in fields:
            raise ValueError(f"{path}: required column 'E_V' missing (found {fields})")
        if "j_mA_cm2" in fields:
            j_col, j_scale = "j_mA_cm2", 1.0
        elif "j_A_cm2" in fields:
            j_col, j_scale = "j_A_cm2", 1000.0
        else:
            raise ValueError(f"{path}: required column 'j_mA_cm2' (or 'j_A_cm2') missing")
        err_col = next((c for c in ("j_err", "j_err_mA_cm2", "sigma_j", "j_sigma")
                        if c in fields), None)
        c_col = "c_M" if "c_M" in fields else None
        # explicit two-product column pairs (dual-product selectivity only)
        fe_pair = None
        for pair in (("FE_A", "FE_B"), ("FE_1", "FE_2"), ("FE1", "FE2"),
                     ("j_A", "j_B"), ("j_1", "j_2")):
            if pair[0] in fields and pair[1] in fields:
                fe_pair = pair
                break
        if fe_pair is not None:
            fe_cols = [fe_pair[0], fe_pair[1]]
            fe_single = False
        elif "FE" in fields:
            fe_cols = []
            fe_single = True
        else:
            fe_cols = []
            fe_single = False

        E, j, j_err, c, fe = [], [], [], [], []
        dropped = 0
        for row in reader:
            e = _to_float(row.get("E_V"))
            jv = _to_float(row.get(j_col))
            if e is None or jv is None:
                dropped += 1
                continue
            E.append(e)
            j.append(jv * j_scale)
            if err_col is not None:
                ve = _to_float(row.get(err_col))
                j_err.append(ve if ve is not None else math.nan)
            if c_col is not None:
                vc = _to_float(row.get(c_col))
                c.append(vc if vc is not None else math.nan)
            fe.append([_to_float(row.get(col)) for col in fe_cols] if fe_cols else
                      [_to_float(row.get("FE")) if fe_single else None])
    if dropped:
        warnings.append(f"dropped {dropped} row(s) with missing/invalid E_V or current")
    if not E:
        raise ValueError(f"{path}: no valid data rows")
    data = {
        "E_V": np.array(E, dtype=float),
        "j_mA_cm2": np.array(j, dtype=float),
        "j_err_mA_cm2": np.array(j_err, dtype=float) if err_col is not None else None,
        "c_M": np.array(c, dtype=float) if c_col is not None else None,
        "FE_columns": fe_cols if fe_cols else (["FE"] if fe_single else []),
        "FE": np.array(fe, dtype=float) if (fe_cols or fe_single) else None,
        "warnings": warnings,
        "j_column": j_col,
        "j_scale_to_mA_cm2": j_scale,
    }
    if data["j_err_mA_cm2"] is not None and np.any(np.isnan(data["j_err_mA_cm2"])):
        warnings.append("some j_err values missing; non-finite error bars replaced by NaN-aware handling")
    return data


def save_csv(path: str | Path, data: dict) -> None:
    """Write a standard CSV for the diagnostic CLI (E_V, j_mA_cm2, optional columns)."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    optional = []
    if data.get("j_err_mA_cm2") is not None:
        optional.append("j_err")
    if data.get("c_M") is not None:
        optional.append("c_M")
    fe_cols = data.get("FE_columns") or []
    optional.extend(fe_cols)
    header = ["E_V", "j_mA_cm2"] + optional
    E = np.asarray(data["E_V"], dtype=float)
    j = np.asarray(data["j_mA_cm2"], dtype=float)
    j_err = data.get("j_err_mA_cm2")
    c = data.get("c_M")
    fe = data.get("FE")
    with open(path, "w", encoding="utf-8", newline="") as fh:
        writer = csv.writer(fh)
        writer.writerow(header)
        for i in range(E.size):
            row = [f"{E[i]:.10g}", f"{j[i]:.10g}"]
            if "j_err" in optional:
                row.append("" if j_err is None or not np.isfinite(j_err[i]) else f"{j_err[i]:.10g}")
            if "c_M" in optional:
                row.append("" if c is None or not np.isfinite(c[i]) else f"{c[i]:.10g}")
            for k in range(len(fe_cols)):
                val = fe[i][k] if fe is not None else None
                row.append("" if val is None or not np.isfinite(val) else f"{val:.10g}")
            writer.writerow(row)


def _numbers(value: Any) -> list[float]:
    out: list[float] = []
    if value is None:
        return out
    if isinstance(value, (int, float)) and not isinstance(value, bool):
        if math.isfinite(float(value)):
            out.append(float(value))
    elif isinstance(value, str):
        nums = [p.strip() for p in value.replace(";", ",").split(",") if p.strip()]
        for p in nums:
            v = _to_float(p)
            if v is not None:
                out.append(v)
    elif isinstance(value, dict):
        for v in value.values():
            out.extend(_numbers(v))
    elif isinstance(value, (list, tuple, np.ndarray)):
        for v in value:
            out.extend(_numbers(v))
    return out


def _listify(value: Any) -> list[float]:
    if isinstance(value, (list, tuple, np.ndarray)):
        return [float(v) for v in value]
    return [float(value)]


def _parse_nu_value(raw: Any) -> tuple[list[float] | None, str]:
    """Return ``(values, issue)`` with issue in {'', 'missing', 'nonfinite'}."""
    if raw is None:
        return None, "missing"
    vals = raw if isinstance(raw, (list, tuple)) else [raw]
    out: list[float] = []
    for v in vals:
        fv = _to_float(v)
        if fv is None:
            return None, "nonfinite"
        out.append(fv)
    return out, ""


def parse_stoich_bounds(meta: dict) -> dict | None:
    """Parse and strictly validate ``stoich_bounds`` metadata for C1.

    Every step must satisfy ``n > 0``, ``0 < alpha <= 1`` and ``nu >= 0``.
    Missing / non-finite fields map to ``unknown`` premise states; finite
    out-of-range values map to ``violated``.  Manually supplied ``r_min`` /
    ``r_max`` must satisfy ``0 <= r_min <= r_max``.  Returns a dict with
    ``r_min``/``r_max`` (``None`` when not computable),
    ``premise_overrides`` and ``stoich_bounds_valid``.
    """
    sb = meta.get("stoich_bounds")
    if sb is None:
        return None
    if isinstance(sb, dict) and "steps" in sb:
        steps = sb["steps"]
        if not isinstance(steps, list) or not steps:
            return {
                "r_min": None, "r_max": None, "zero_n_steps": False,
                "invalid_steps": ["steps must be a non-empty list"],
                "premise_overrides": {"stoich_bounds_valid": None},
                "stoich_bounds_valid": None, "valid": False, "source": "steps",
            }
        n_vals: list[float] = []
        alpha_vals: list[float] = []
        nu_lists: list[list[float]] = []
        issues: list[str] = []
        zero_n = False
        n_ok = alpha_ok = nu_ok = True
        state_electrochem: bool | None = True
        state_alpha: bool | None = True
        state_nu: bool | None = True
        for idx, st in enumerate(steps):
            if not isinstance(st, dict):
                issues.append(f"step {idx}: not an object")
                n_ok = alpha_ok = nu_ok = False
                if state_electrochem is not False:
                    state_electrochem = None
                if state_alpha is not False:
                    state_alpha = None
                if state_nu is not False:
                    state_nu = None
                continue
            # --- n ---
            raw_n = st.get("n")
            n = _to_float(raw_n)
            if raw_n is None:
                issues.append(f"step {idx}: missing n")
                n_ok = False
                if state_electrochem is not False:
                    state_electrochem = None
            elif n is None:
                issues.append(f"step {idx}: non-finite n")
                n_ok = False
                if state_electrochem is not False:
                    state_electrochem = None
            elif n <= 0.0:
                issues.append(f"step {idx}: n <= 0")
                zero_n = True
                n_ok = False
                state_electrochem = False
            # --- alpha ---
            raw_a = st.get("alpha")
            alpha = _to_float(raw_a)
            if raw_a is None:
                issues.append(f"step {idx}: missing alpha")
                alpha_ok = False
                if state_alpha is not False:
                    state_alpha = None
            elif alpha is None:
                issues.append(f"step {idx}: non-finite alpha")
                alpha_ok = False
                if state_alpha is not False:
                    state_alpha = None
            elif not (0.0 < alpha <= 1.0):
                issues.append(f"step {idx}: alpha outside (0, 1]")
                alpha_ok = False
                state_alpha = False
            # --- nu ---
            raw_nu = st.get("nu")
            nu_vals, nu_issue = _parse_nu_value(raw_nu)
            if nu_issue:
                issues.append(f"step {idx}: {nu_issue} nu")
                nu_ok = False
                if state_nu is not False:
                    state_nu = None
            else:
                assert nu_vals is not None
                if any(v < 0.0 for v in nu_vals):
                    issues.append(f"step {idx}: nu < 0")
                    nu_ok = False
                    state_nu = False
            n_vals.append(n if n is not None else math.nan)
            alpha_vals.append(alpha if alpha is not None else math.nan)
            nu_lists.append(nu_vals if nu_vals is not None else [])
        overrides: dict[str, Any] = {}
        if state_electrochem is not True:
            overrides["all_steps_electrochemical"] = state_electrochem
        if state_alpha is not True:
            overrides["alpha_in_0_1"] = state_alpha
        if state_nu is not True:
            overrides["nu_nonnegative"] = state_nu
        if not (n_ok and alpha_ok and nu_ok):
            sb_valid = (
                False if any(st is False for st in
                             (state_electrochem, state_alpha, state_nu))
                else None
            )
            overrides["stoich_bounds_valid"] = sb_valid
            return {
                "r_min": None, "r_max": None, "zero_n_steps": zero_n,
                "invalid_steps": issues, "premise_overrides": overrides,
                "stoich_bounds_valid": sb_valid, "valid": False, "source": "steps",
            }
        q = max(len(v) for v in nu_lists)
        r_min, r_max = [], []
        for k in range(q):
            ratios_min, ratios_max = [], []
            for n, alpha, nu in zip(n_vals, alpha_vals, nu_lists):
                nu_k = nu[k] if k < len(nu) else 0.0
                ratios_min.append(nu_k / n)
                ratios_max.append(nu_k / (alpha * n))
            r_min.append(float(min(ratios_min)))
            r_max.append(float(max(ratios_max)))
        bounds_ok = all(
            math.isfinite(lo) and math.isfinite(hi) and 0.0 <= lo <= hi
            for lo, hi in zip(r_min, r_max)
        )
        if not bounds_ok:
            overrides["stoich_bounds_valid"] = False
        return {
            "r_min": r_min, "r_max": r_max, "zero_n_steps": zero_n,
            "invalid_steps": issues, "premise_overrides": overrides,
            "stoich_bounds_valid": True if bounds_ok else False,
            "valid": bool(bounds_ok), "source": "steps",
        }
    if isinstance(sb, dict):
        if "r_max" not in sb or sb.get("r_max") is None:
            return None
        r_min_raw = sb.get("r_min", 0.0)
        if r_min_raw is None:
            r_min_raw = 0.0
        try:
            r_min_l = _listify(r_min_raw)
            r_max_l = _listify(sb.get("r_max"))
        except (TypeError, ValueError):
            return {
                "r_min": None, "r_max": None, "zero_n_steps": False,
                "invalid_steps": ["non-numeric r_min/r_max"],
                "premise_overrides": {"stoich_bounds_valid": None},
                "stoich_bounds_valid": None, "valid": False, "source": "r_min/r_max",
            }
        if any(not math.isfinite(v) for v in r_min_l + r_max_l):
            return {
                "r_min": None, "r_max": None, "zero_n_steps": False,
                "invalid_steps": ["non-finite r_min/r_max"],
                "premise_overrides": {"stoich_bounds_valid": None},
                "stoich_bounds_valid": None, "valid": False, "source": "r_min/r_max",
            }
        if len(r_min_l) != len(r_max_l):
            if len(r_min_l) == 1:
                r_min_l = r_min_l * len(r_max_l)
            elif len(r_max_l) == 1:
                r_max_l = r_max_l * len(r_min_l)
            else:
                return {
                    "r_min": None, "r_max": None, "zero_n_steps": False,
                    "invalid_steps": ["r_min/r_max length mismatch"],
                    "premise_overrides": {"stoich_bounds_valid": None},
                    "stoich_bounds_valid": None, "valid": False, "source": "r_min/r_max",
                }
        bad = [(lo, hi) for lo, hi in zip(r_min_l, r_max_l)
               if not (0.0 <= lo <= hi)]
        if bad:
            return {
                "r_min": None, "r_max": None, "zero_n_steps": False,
                "invalid_steps": [f"bounds violate 0 <= r_min <= r_max: {bad}"],
                "premise_overrides": {"stoich_bounds_valid": False},
                "stoich_bounds_valid": False, "valid": False, "source": "r_min/r_max",
            }
        return {
            "r_min": r_min_l, "r_max": r_max_l, "zero_n_steps": False,
            "invalid_steps": [], "premise_overrides": {},
            "stoich_bounds_valid": True, "valid": True, "source": "r_min/r_max",
        }
    if isinstance(sb, (list, tuple)) and len(sb) == 2:
        return parse_stoich_bounds({"stoich_bounds": {"r_min": sb[0], "r_max": sb[1]}})
    return None


def _validate_selectivity_bounds(meta: dict) -> tuple[bool | None, dict | None, str | None]:
    """Validate ``selectivity_alpha_bounds`` = {'A': [lo, hi], 'B': [lo, hi]}."""
    raw = meta.get("selectivity_alpha_bounds")
    if raw is None:
        return None, None, "selectivity_alpha_bounds not provided"
    if not isinstance(raw, dict) or "A" not in raw or "B" not in raw:
        return False, None, "selectivity_alpha_bounds must be a dict with 'A' and 'B' pairs"
    parsed: dict[str, list[float]] = {}
    for key in ("A", "B"):
        pair = raw[key]
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            return False, None, f"selectivity_alpha_bounds['{key}'] must be a [lo, hi] pair"
        lo = _to_float(pair[0])
        hi = _to_float(pair[1])
        if lo is None or hi is None:
            return False, None, f"selectivity_alpha_bounds['{key}'] must contain finite numbers"
        if lo > hi:
            return False, None, f"selectivity_alpha_bounds['{key}'] must satisfy lo <= hi"
        parsed[key] = [lo, hi]
    return True, parsed, None


# ---------------------------------------------------------------------------
# Multi-concentration reaction order estimation
# ---------------------------------------------------------------------------

def _interp_matrix(x_old: np.ndarray, y_old: np.ndarray, x_new: np.ndarray) -> np.ndarray:
    if y_old.ndim == 1:
        return np.interp(x_new, x_old, y_old)
    out = np.empty((x_new.size, y_old.shape[1]))
    for b in range(y_old.shape[1]):
        out[:, b] = np.interp(x_new, x_old, y_old[:, b])
    return out


def _estimate_reaction_orders(
    E: np.ndarray,
    j: np.ndarray,
    j_err: np.ndarray | None,
    c: np.ndarray,
    T_K: float,
    meta: dict,
    n_boot: int,
    seed: int,
    method: str,
    trim_fraction: float,
    n_grid: int,
    confidence: float,
) -> dict | None:
    """Estimate p_k(E) = d ln j / d ln c at the reference concentration."""
    if c is None:
        return None
    valid = np.isfinite(c) & (c > 0.0)
    if not np.any(valid):
        return None
    c_vals = c[valid]
    # group equal concentrations (relative tolerance 1e-9)
    order = np.argsort(c_vals)
    grouped: list[tuple[float, np.ndarray]] = []
    start = 0
    sorted_c = c_vals[order]
    for idx in range(1, len(sorted_c) + 1):
        if idx == len(sorted_c) or abs(sorted_c[idx] - sorted_c[start]) > 1e-9 * max(1.0, abs(sorted_c[start])):
            members = order[start:idx]
            grouped.append((float(np.mean(sorted_c[start:idx])), members))
            start = idx
    if len(grouped) < 2:
        return None
    c_levels = [g[0] for g in grouped]
    ref_c = _to_float(meta.get("reference_c_M"))
    if ref_c is None or ref_c <= 0.0:
        ref_c = float(np.median(c_levels))
    ref_idx = int(np.argmin([abs(math.log(cl) - math.log(ref_c)) for cl in c_levels]))

    ests: list[DerivativeEstimate] = []
    idx_all = np.where(valid)[0]
    for gi, (cl, members) in enumerate(grouped):
        # members index into c_vals (which corresponds to idx_all)
        row_idx = idx_all[members]
        E_g = E[row_idx]
        j_g = j[row_idx]
        err_g = None
        if j_err is not None:
            err_g = np.where(np.isfinite(j_err[row_idx]), j_err[row_idx], np.nan)
            if np.any(np.isnan(err_g)):
                err_g = None
        est_g = estimate_derivatives(
            E_g, j_g, err_g, T_K=T_K, method=method, n_boot=n_boot,
            seed=seed + 7919 * (gi + 1), trim_fraction=trim_fraction,
            n_grid=n_grid, confidence=confidence,
        )
        ests.append(est_g)

    # common evaluation grid across groups
    e_min = max(float(est.E[0]) for est in ests)
    e_max = min(float(est.E[-1]) for est in ests)
    if not (e_max > e_min):
        return None
    Eg = np.linspace(e_min, e_max, n_grid)
    Y_pt = np.empty((len(ests), n_grid))
    has_boot = all(est.ln_j_boot is not None for est in ests)
    Y_bt = np.empty((len(ests), n_grid, n_boot)) if has_boot and n_boot > 0 else None
    for k, est in enumerate(ests):
        Y_pt[k] = np.interp(Eg, est.E, est.ln_j_fit)
        if Y_bt is not None:
            Y_bt[k] = _interp_matrix(est.E, est.ln_j_boot, Eg)

    x = np.log(np.array(c_levels))
    dx = x - math.log(ref_c)
    if len(grouped) >= 3:
        Phi = np.column_stack([np.ones_like(dx), dx, dx ** 2])
    else:
        Phi = np.column_stack([np.ones_like(dx), dx])
    pinv = np.linalg.pinv(Phi)  # (deg+1, k)
    coef_pt = pinv @ Y_pt  # (deg+1, n_grid)
    p_pt = coef_pt[1]
    if Y_bt is not None:
        coef_bt = np.einsum("dr,rgb->dgb", pinv, Y_bt)
        p_bt = coef_bt[1]  # (n_grid, n_boot)
        lower_q = 100.0 * (1.0 - confidence)
        upper_q = 100.0 * confidence
        p_lo = np.percentile(p_bt, lower_q, axis=1)
        p_hi = np.percentile(p_bt, upper_q, axis=1)
    else:
        p_lo = p_pt.copy()
        p_hi = p_pt.copy()

    return {
        "E_V": Eg,
        "p_k": p_pt,
        "lower": p_lo,
        "upper": p_hi,
        "p_boot": p_bt if Y_bt is not None else None,
        "c_levels_M": c_levels,
        "reference_c_M": ref_c,
        "reference_group_index": ref_idx,
        "estimators": ests,
        "groups_count": len(grouped),
    }


# ---------------------------------------------------------------------------
# Core analysis
# ---------------------------------------------------------------------------

def _branch_inference(E: np.ndarray, ln_j: np.ndarray, requested: str | None) -> str | None:
    if requested in {"anodic", "cathodic"}:
        return requested
    if E.size < 2:
        return None
    slope = float(np.polyfit(E, ln_j, 1)[0])
    return "anodic" if slope > 0 else "cathodic"


def _sanitize(obj: Any) -> Any:
    if isinstance(obj, dict):
        return {str(k): _sanitize(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_sanitize(v) for v in obj]
    if isinstance(obj, np.ndarray):
        return [_sanitize(v) for v in obj.tolist()]
    if isinstance(obj, (np.floating,)):
        v = float(obj)
        return v if math.isfinite(v) else None
    if isinstance(obj, (np.integer,)):
        return int(obj)
    if isinstance(obj, (np.bool_,)):
        return bool(obj)
    if isinstance(obj, float) and not math.isfinite(obj):
        return None
    return obj


def analyze(
    E: np.ndarray,
    j_mA_cm2: np.ndarray,
    j_err_mA_cm2: np.ndarray | None = None,
    c_M: np.ndarray | None = None,
    FE: np.ndarray | None = None,
    FE_columns: list[str] | None = None,
    meta: dict | None = None,
    n_boot: int = 500,
    seed: int = 20261222,
    method: str = "local_poly",
    n_grid: int = 120,
    confidence: float = 0.95,
    trim_fraction: float = 0.1,
    data_hash: str | None = None,
    extra_warnings: list[str] | None = None,
) -> dict:
    """Run the full falsification diagnostic and return the JSON-ready report."""
    meta = dict(meta or {})
    warnings: list[str] = list(extra_warnings or [])
    E = np.asarray(E, dtype=float)
    j = np.asarray(j_mA_cm2, dtype=float)
    j_err = np.asarray(j_err_mA_cm2, dtype=float) if j_err_mA_cm2 is not None else None
    c_arr = np.asarray(c_M, dtype=float) if c_M is not None else None
    if E.size != j.size:
        raise ValueError("E and j must have equal length")
    raw_T = meta.get("T_K", 298.15)
    if raw_T is None:
        T_K = 298.15
    else:
        T_K_val = _to_float(raw_T)
        if T_K_val is None:
            raise ValueError("T_K must be a finite positive number")
        T_K = T_K_val
    if T_K <= 0.0:
        raise ValueError("T_K must be positive")
    f = tafel_f(T_K)
    raw_Ru = meta.get("R_u", meta.get("R_u_ohm_cm2"))
    R_u = _to_float(raw_Ru)
    R_u_invalid = False
    if raw_Ru is not None and R_u is None:
        R_u_invalid = True
        warnings.append(
            "R_u provided but non-finite/non-numeric; Ohmic_Conservative premise is unknown."
        )
    elif R_u is not None and R_u < 0.0:
        R_u_invalid = True
        warnings.append(
            "R_u < 0 is physically invalid; Ohmic_Conservative premise is violated."
        )
    jL_raw = meta.get("j_L", meta.get("j_L_mA_cm2"))
    jL_numbers = _numbers(jL_raw)
    jL_min = min(jL_numbers) if jL_numbers else None
    ir_corrected_flag = bool(meta.get("ir_corrected", False))

    assumptions = dict(DEFAULT_ASSUMPTIONS)
    assumptions.update(meta.get("assumptions") or {})
    sb = parse_stoich_bounds(meta)
    if sb is not None:
        for key, val in (sb.get("premise_overrides") or {}).items():
            if val is not True:
                assumptions[key] = val
        if sb.get("zero_n_steps"):
            warnings.append(
                "stoich_bounds.steps contains a zero-electron step (n <= 0); "
                "the C1 premise gate is violated (verdict unknown for that family)."
            )
        if sb.get("invalid_steps"):
            warnings.append(
                "stoich_bounds validation issues: " + "; ".join(sb["invalid_steps"])
            )

    # --- data validity -----------------------------------------------------
    finite_mask = np.isfinite(E) & np.isfinite(j)
    if not np.all(finite_mask):
        warnings.append(f"dropped {int(np.sum(~finite_mask))} non-finite row(s)")
        E = E[finite_mask]
        j = j[finite_mask]
        if j_err is not None:
            j_err = j_err[finite_mask]
        if c_arr is not None:
            c_arr = c_arr[finite_mask]
        if FE is not None:
            FE = FE[finite_mask]
    data_valid = bool(j.size >= 8 and np.all(j > 0.0))
    if not np.all(j > 0.0):
        warnings.append(
            "non-positive current values found; the diagnostic handles positive anodic-branch "
            "currents only. All theorem-gated verdicts are reported as unknown."
        )
    if j.size < 8:
        warnings.append("fewer than 8 valid points: insufficient for curvature estimation.")

    # --- iR handling (M7 conservative protocol) ----------------------------
    # By default the analysis uses the measured potential E_meas directly.
    # M7: for R_u >= 0, g >= 0 and 1 + R_u j g > 0, positive measured
    # curvature implies positive true curvature (conservative falsification),
    # while negative measured curvature cannot exclude a hidden positive one.
    # Subtracting R_u*j_meas directly injects current noise into the potential
    # axis (errors-in-variables); it is only done when explicitly requested
    # via meta["apply_ir_correction"] = true.
    ir_applied = False
    ir_method = "none_measured_E_conservative"
    apply_corr = bool(meta.get("apply_ir_correction", False))
    if R_u is not None and R_u > 0.0 and not ir_corrected_flag and apply_corr and data_valid:
        E_work = E - R_u * (j / 1000.0)
        ir_applied = True
        ir_method = "direct_E_minus_Ru_j"
        warnings.append(
            "apply_ir_correction=true: computed E_corr = E_meas - R_u*j; j measurement "
            "noise propagates into the potential axis."
        )
    else:
        E_work = E.copy()
    if ir_corrected_flag:
        ir_method = "input_already_corrected"
    elif R_u is None or R_u_invalid:
        if not R_u_invalid:
            warnings.append(M7_WARNING)
    elif R_u > 0.0 and not ir_applied and data_valid:
        warnings.append(
            "R_u provided but E is treated as measured (uncorrected) potential per M7: "
            "uncorrected ohmic drop only strengthens negative curvature, so observed "
            "positive curvature remains conservative falsification evidence, while "
            "observed negative curvature cannot rule out true positive curvature. "
            "Set ir_corrected=true if the input is already iR-corrected, or "
            "apply_ir_correction=true to subtract R_u*j explicitly."
        )

    # --- derivatives -------------------------------------------------------
    main_est: DerivativeEstimate | None = None
    reaction_orders: dict | None = None
    selectivity_slope: dict | None = None
    if data_valid:
        if j_err is not None and np.any(np.isnan(j_err)):
            j_err = None
            warnings.append("j_err contains missing values; falling back to residual bootstrap.")
        if c_arr is not None and np.any(np.isnan(c_arr)):
            warnings.append("some rows have missing c_M; those rows are excluded from reaction-order analysis.")
        # multi-concentration analysis
        if c_arr is not None:
            ro = _estimate_reaction_orders(
                E_work, j, j_err, c_arr, T_K, meta, n_boot, seed, method,
                trim_fraction, n_grid, confidence,
            )
        else:
            ro = None
        if ro is not None:
            ref_idx = ro["reference_group_index"]
            main_est = ro["estimators"][ref_idx]
            Eg = ro["E_V"]
            alpha_pt = np.interp(Eg, main_est.E, main_est.alpha_app)
            alpha_lo = np.interp(Eg, main_est.E, main_est.alpha_lower)
            alpha_hi = np.interp(Eg, main_est.E, main_est.alpha_upper)
            reaction_orders = {
                "E_V": Eg.tolist(),
                "p_k": ro["p_k"].tolist(),
                "lower": ro["lower"].tolist(),
                "upper": ro["upper"].tolist(),
                "c_levels_M": ro["c_levels_M"],
                "reference_c_M": ro["reference_c_M"],
                "p_k_range": [float(np.min(ro["p_k"])), float(np.max(ro["p_k"]))],
                "definition": "p_k = d ln j / d ln c at the reference concentration (quadratic in ln c when >= 3 levels)",
                "_alpha_pt": alpha_pt,
                "_alpha_lo": alpha_lo,
                "_alpha_hi": alpha_hi,
                "_p_boot": ro.get("p_boot"),
            }
        else:
            main_est = estimate_derivatives(
                E_work, j, j_err, T_K=T_K, method=method, n_boot=n_boot,
                seed=seed, trim_fraction=trim_fraction, n_grid=n_grid,
                confidence=confidence,
            )
        # selectivity: strictly requires two product columns (FE_A/FE_B or j_A/j_B)
        if FE is not None and FE_columns and len(FE_columns) >= 2:
            fe_arr = np.asarray(FE, dtype=float)
            if fe_arr.ndim == 2 and fe_arr.shape[1] >= 2:
                ratio = fe_arr[:, 0] / fe_arr[:, 1]
                good = np.isfinite(ratio) & (ratio > 0) & np.isfinite(E_work) & np.all(np.isfinite(fe_arr[:, :2]), axis=1)
                if np.sum(good) >= 8:
                    est_sel = estimate_derivatives(
                        E_work[good], ratio[good], None, T_K=T_K, method=method,
                        n_boot=min(n_boot, 300), seed=seed + 31,
                        trim_fraction=trim_fraction, n_grid=n_grid,
                        confidence=confidence,
                    )
                    slope_pt = est_sel.alpha_app * f
                    slope_lo = est_sel.alpha_lower * f
                    slope_hi = est_sel.alpha_upper * f
                    selectivity_slope = {
                        "definition": f"d ln({FE_columns[0]}/{FE_columns[1]})/dE",
                        "E_V": est_sel.E.tolist(),
                        "value": slope_pt.tolist(),
                        "lower": slope_lo.tolist(),
                        "upper": slope_hi.tolist(),
                        "max_abs": float(np.max(np.abs(slope_pt))),
                    }
        elif FE is not None and FE_columns:
            warnings.append(
                "single FE column present: d ln(FE)/dE is not the two-product selectivity "
                "ratio d ln(J_A/J_B)/dE; C2 is not tested (verdict unknown)."
            )

    # --- premise context ---------------------------------------------------
    ln_j = np.log(j) if data_valid else None
    branch = _branch_inference(E_work, ln_j, assumptions.get("branch")) if data_valid else None
    if data_valid and branch != "anodic":
        warnings.append(
            f"inferred branch is {branch!r}; theorem gates requiring u > 0 on the positive "
            "anodic branch are left unknown."
        )
    inferred_u = bool(data_valid and branch == "anodic")
    u_positive = assumptions.get("u_positive")
    if u_positive is None:
        u_positive = inferred_u if inferred_u else None
    j_below_jL = None
    if jL_min is not None and j.size > 0:
        j_below_jL = bool(np.max(j) < jL_min)
    elif data_valid:
        j_below_jL = None

    # concentration / stoich
    c_all_positive = True
    conc_present = False
    if c_arr is not None:
        c_finite = c_arr[np.isfinite(c_arr)]
        if c_finite.size:
            c_all_positive = bool(np.all(c_finite > 0.0))
            conc_present = len(np.unique(np.round(np.log(c_finite), 9))) >= 3
    stoich_bounds_provided = bool(sb is not None)
    stoich_bounds_valid = sb.get("stoich_bounds_valid") if sb is not None else None
    alpha_bounds_valid, alpha_bounds_parsed, alpha_bounds_reason = _validate_selectivity_bounds(meta)
    branch_anodic = bool(branch == "anodic") if data_valid else None

    # ohmic gate values
    g_nonnegative = None
    denominator_positive = None
    if main_est is not None:
        g_nonnegative = bool(np.all(main_est.alpha_app >= 0.0))
        if R_u is not None and R_u >= 0.0 and not R_u_invalid:
            j_at_grid = np.interp(main_est.E, E_work, j) / 1000.0  # A/cm^2
            g_grid = main_est.alpha_app * f  # d ln j / d E_work
            if ir_applied or ir_corrected_flag:
                denom = 1.0 + R_u * j_at_grid * g_grid
            else:
                # measured-E relation: 1 + R_u j g_true = 1 / (1 - R_u j g_E)
                denom = 1.0 - R_u * j_at_grid * g_grid
            denominator_positive = bool(np.all(denom > 0.0))
        elif R_u is None:
            denominator_positive = None

    context: dict[str, Any] = {
        "unicyclic": assumptions.get("unicyclic"),
        "u_positive": u_positive,
        "products_buffered": assumptions.get("products_buffered"),
        "no_frumkin": assumptions.get("no_frumkin"),
        "n_i_nonnegative": assumptions.get("n_i_nonnegative"),
        "stoich_nonnegative": assumptions.get("stoich_nonnegative"),
        "j_below_jL": j_below_jL,
        "first_order_boundary_layer": assumptions.get("first_order_boundary_layer"),
        "reaction_order_p_positive": assumptions.get("reaction_order_p_positive"),
        "j_positive": bool(data_valid and np.all(j > 0.0)) if j.size else False,
        "R_u_nonnegative": (None if R_u is None else bool(R_u >= 0.0)),
        "g_nonnegative": g_nonnegative,
        "denominator_positive": denominator_positive,
        "branch_anodic": branch_anodic,
        "frumkin_QE_model": assumptions.get("frumkin_QE_model"),
        "frumkin_repulsive": assumptions.get("frumkin_repulsive"),
        "frumkin_g_gt_minus4": assumptions.get("frumkin_g_gt_minus4"),
        "gamma_in_0_1": assumptions.get("gamma_in_0_1"),
        "Gamma_in_1_4": assumptions.get("Gamma_in_1_4"),
        "stable_branch": assumptions.get("stable_branch"),
        "c_positive": c_all_positive,
        "curvature_lower_ci_used": True,
        "all_steps_electrochemical": assumptions.get("all_steps_electrochemical"),
        "alpha_in_0_1": assumptions.get("alpha_in_0_1"),
        "nu_nonnegative": assumptions.get("nu_nonnegative"),
        "stoich_bounds_provided": stoich_bounds_provided,
        "stoich_bounds_valid": stoich_bounds_valid,
        "concentration_series_present": bool(conc_present and c_all_positive),
        "linear_network": assumptions.get("linear_network"),
        "unit_electron_number": assumptions.get("unit_electron_number"),
        "alpha_bounds_provided": alpha_bounds_valid,
        "selectivity_data_present": bool(
            selectivity_slope is not None and alpha_bounds_valid is True
        ),
    }
    ohmic_gate = check_premises("Ohmic_Conservative", context)
    context["ohmic_conservative"] = ohmic_gate["status"]
    gates = {tid: check_premises(tid, context) for tid in THEOREMS}

    # --- diagnostics payload ----------------------------------------------
    diagnostics: dict[str, Any] = {
        "alpha_app": None,
        "alpha_app_prime": None,
        "reaction_orders": None,
        "frumkin_inversion": None,
        "selectivity_slope": None,
    }
    M_hat = M_low = M_high = None
    E_at_max = E_at_max_low = None
    if main_est is not None:
        diagnostics["alpha_app"] = {
            "E_V": main_est.E.tolist(),
            "value": main_est.alpha_app.tolist(),
            "lower": main_est.alpha_lower.tolist(),
            "upper": main_est.alpha_upper.tolist(),
        }
        diagnostics["alpha_app_prime"] = {
            "E_V": main_est.E.tolist(),
            "value": main_est.curvature.tolist(),
            "lower": main_est.curvature_lower.tolist(),
            "upper": main_est.curvature_upper.tolist(),
            "max_point": main_est.M_hat,
            "ci_low": main_est.M_low,
            "ci_high": main_est.M_high,
            "E_at_max": main_est.E_at_max,
            "E_at_max_low": main_est.E_at_max_low,
            "max_lower_ci": main_est.M_low,
            "M_boot_q05": main_est.M_boot_q05,
            "M_boot_q95": main_est.M_boot_q95,
            "bandwidth_normalized": main_est.bandwidth,
            "method": main_est.method,
            "sigma_lnj_median": main_est.sigma_lnj_median,
            "n_boot": main_est.n_boot,
            "seed": main_est.seed,
            "simultaneous_band": True,
            "q_sup_t": main_est.q_sim,
            "curv_atol_V_inv": CURV_ATOL,
            "M_low_simultaneous_raw": main_est.M_low_raw,
            "definition": (
                "simultaneous sup-t 95% bootstrap band: curv_low_sim(E) = "
                "curv(E) - q_0.95 * sigma(E), q_0.95 from the bootstrap sup statistic "
                "max_E (curv_b - curv)/sigma; M_low = max(0, max_E curv_low_sim - curv_atol) "
                "with curv_atol = 1e-4 V^-1 is the conservative decision statistic"
            ),
        }
        M_hat = main_est.M_hat
        M_low = main_est.M_low
        M_high = main_est.M_high
        E_at_max = main_est.E_at_max
        E_at_max_low = main_est.E_at_max_low
        if main_est.M_hat > CURV_ATOL and main_est.M_low <= 0.0:
            warnings.append(
                f"positive point-estimate curvature ({main_est.M_hat:.4g} V^-1) is not "
                f"significant at the simultaneous 95% level (lower bound {main_est.M_low:.4g} V^-1); "
                "no falsification is claimed."
            )

    if reaction_orders is not None:
        public_ro = {k: v for k, v in reaction_orders.items() if not k.startswith("_")}
        diagnostics["reaction_orders"] = public_ro
    if selectivity_slope is not None:
        diagnostics["selectivity_slope"] = selectivity_slope

    inv = None
    if main_est is not None:
        M_hat_eff = main_est.M_hat if main_est.M_hat > CURV_ATOL else 0.0
        inv = inversion_report(M_hat_eff, main_est.M_low, f)
        diagnostics["frumkin_inversion"] = inv

    # --- mechanism-family verdicts ----------------------------------------
    families: dict[str, dict] = {}
    falsified: list[dict] = []
    not_falsified: list[str] = []
    unknown_list: list[str] = []
    interaction_requirements: list[dict] = []

    # (1) Ideal unicyclic + first-order mass transport (A1/A2/A3)
    fam_id = "ideal_unicyclic_plus_first_order_mass_transport"
    g3 = gates["A3_MultiReactant"]
    g1 = gates["A1_KL"]
    g2 = gates["A2_ConstOrder"]
    if not data_valid or main_est is None:
        status = "unknown"
        evidence = "data invalid or insufficient for curvature estimation"
        prem_status = "unknown"
    elif g3["status"] != "satisfied":
        status = "unknown"
        prem_status = g3["status"]
        failed = [k for k, v in g3["premises"].items() if v["state"] != "satisfied"]
        evidence = f"premise gate not satisfied (A3): {', '.join(failed)}"
    elif M_low is not None and M_low > 0.0:
        status = "falsified"
        prem_status = "satisfied"
        violated = [g1["theorem_id"]] if g1["status"] == "satisfied" else []
        if g2["status"] == "satisfied":
            violated.append(g2["theorem_id"])
        violated.append(g3["theorem_id"])
        evidence = (
            f"max d(alpha_app)/dE point estimate = {M_hat:+.4g} V^-1 at E = {E_at_max:.4g} V; "
            f"one-sided 95% lower bound = {M_low:+.4g} V^-1 > 0 at E = {E_at_max_low:.4g} V"
        )
        entry = {
            "family": fam_id,
            "status": "falsified",
            "theorem_id": g3["theorem_id"],
            "lean_id": g3["lean_id"],
            "violated_theorems": violated,
            "premise_status": "satisfied",
            "evidence": evidence,
            "implication": THEOREMS["A3_MultiReactant"].implication,
        }
        families[fam_id] = entry
        falsified.append(entry)
    else:
        status = "consistent"
        prem_status = "satisfied"
        evidence = (
            f"one-sided 95% lower bound of max d(alpha_app)/dE = {M_low:+.4g} V^-1 <= 0 "
            f"(point estimate {M_hat:+.4g} V^-1); no positive curvature detected, family not falsified"
        )
        if R_u is None or (R_u is not None and R_u > 0 and not ir_corrected_flag):
            evidence += ("; note: without full iR correction negative curvature cannot exclude "
                         "a masked positive curvature (M7)")
    if fam_id not in families:
        families[fam_id] = {
            "family": fam_id,
            "status": status,
            "theorem_id": "A3_MultiReactant",
            "lean_id": THEOREMS["A3_MultiReactant"].lean_id,
            "premise_status": prem_status,
            "evidence": evidence,
            "implication": THEOREMS["A3_MultiReactant"].implication,
        }
        if status == "falsified":
            falsified.append(families[fam_id])
        elif status == "consistent":
            not_falsified.append(fam_id)
        else:
            unknown_list.append(fam_id)

    # (2) Repulsive Frumkin single cycle (B1)
    fam_id = "frumkin_repulsive_single_cycle"
    g_b1 = gates["B1_FrumkinRepulsive"]
    if not data_valid or main_est is None:
        status, prem_status, evidence = "unknown", "unknown", "data invalid or insufficient"
    elif g_b1["status"] != "satisfied":
        status, prem_status = "unknown", g_b1["status"]
        failed = [k for k, v in g_b1["premises"].items() if v["state"] != "satisfied"]
        evidence = f"premise gate not satisfied (B1): {', '.join(failed)}"
    elif M_low is not None and M_low > 0.0:
        status, prem_status = "falsified", "satisfied"
        evidence = (
            f"repulsive Frumkin single cycle predicts d alpha_app/dE < 0, but the one-sided "
            f"95% lower bound is {M_low:+.4g} V^-1 > 0 (point estimate {M_hat:+.4g} V^-1)"
        )
    else:
        status, prem_status = "consistent", "satisfied"
        evidence = (
            f"one-sided 95% lower bound of max d(alpha_app)/dE = {M_low:+.4g} V^-1 <= 0; "
            "consistent with repulsive Frumkin single cycle (no positive curvature detected)"
        )
    families[fam_id] = {
        "family": fam_id,
        "status": status,
        "theorem_id": "B1_FrumkinRepulsive",
        "lean_id": THEOREMS["B1_FrumkinRepulsive"].lean_id,
        "premise_status": prem_status,
        "evidence": evidence,
        "implication": THEOREMS["B1_FrumkinRepulsive"].implication,
    }
    if status == "falsified":
        falsified.append(families[fam_id])
    elif status == "consistent":
        not_falsified.append(fam_id)
    else:
        unknown_list.append(fam_id)

    # (3) Attractive Frumkin single cycle (B2/B3) -> interaction lower bound
    fam_id = "frumkin_attractive_single_cycle"
    g_b3 = gates["B3_FrumkinGammaLowerBound"]
    g_b2 = gates["B2_FrumkinQEThreshold"]
    gamma_candidate = _to_float(assumptions.get("frumkin_gamma", meta.get("frumkin_gamma")))
    gamma_c_value = None
    if gamma_candidate is not None and 0.0 <= gamma_candidate <= 1.0:
        gamma_c_value = 1.0 / max(gamma_candidate, 1.0 - gamma_candidate)
    else:
        gamma_c_value = 1.0  # inf over gamma in [0, 1]
    if not data_valid or main_est is None or inv is None:
        status, prem_status, evidence = "unknown", "unknown", "data invalid or insufficient"
        entry = {"family": fam_id, "status": "unknown", "theorem_id": "B3_FrumkinGammaLowerBound",
                 "lean_id": THEOREMS["B3_FrumkinGammaLowerBound"].lean_id,
                 "premise_status": "unknown", "evidence": evidence,
                 "implication": THEOREMS["B3_FrumkinGammaLowerBound"].implication}
    elif g_b3["status"] != "satisfied":
        status, prem_status = "unknown", g_b3["status"]
        failed = [k for k, v in g_b3["premises"].items() if v["state"] != "satisfied"]
        evidence = f"premise gate not satisfied (B3): {', '.join(failed)}"
        entry = {"family": fam_id, "status": "unknown", "theorem_id": "B3_FrumkinGammaLowerBound",
                 "lean_id": THEOREMS["B3_FrumkinGammaLowerBound"].lean_id,
                 "premise_status": g_b3["status"], "evidence": evidence,
                 "implication": THEOREMS["B3_FrumkinGammaLowerBound"].implication}
    elif inv["positive_curvature_lower_ci"]:
        if inv["beyond_qe_frumkin_range_lower_ci"]:
            status, prem_status = "falsified", "satisfied"
            evidence = (
                f"observed lower-bound curvature M_low = {M_low:+.4g} V^-1 (m_low = {inv['m_low']:.4g}) "
                "requires Gamma_min >= 4, beyond the QE FrumkinParams range 1 < Gamma < 4; "
                "the QE attractive-Frumkin single-cycle family cannot explain it"
            )
            entry = {
                "family": fam_id,
                "status": "falsified",
                "theorem_id": "B3_FrumkinGammaLowerBound",
                "lean_id": THEOREMS["B3_FrumkinGammaLowerBound"].lean_id,
                "premise_status": "satisfied",
                "min_abs_g_point_estimate": inv["gamma_min_point"],
                "min_abs_g_lower_ci": inv["gamma_min_lower_ci"],
                "gamma_min_given_gamma_point_estimate": gamma_c_value,
                "evidence": evidence,
                "implication": THEOREMS["B3_FrumkinGammaLowerBound"].implication,
            }
        else:
            status, prem_status = "requires_interaction_at_least", "satisfied"
            evidence = (
                f"max d(alpha_app)/dE point estimate = {M_hat:+.4g} V^-1 "
                f"(m = {inv['m_point']:.5g}) -> Gamma_min = {inv['gamma_min_point']:.4f}; "
                f"one-sided 95% lower bound M_low = {M_low:+.4g} V^-1 (m_low = {inv['m_low']:.5g}) "
                f"-> conservative Gamma_min = {inv['gamma_min_lower_ci']:.4f} "
                f"(closed-form cubic bound {inv['gamma_cubic_lower_ci']:.4f})"
            )
            entry = {
                "family": fam_id,
                "status": "requires_interaction_at_least",
                "theorem_id": "B3_FrumkinGammaLowerBound",
                "lean_id": THEOREMS["B3_FrumkinGammaLowerBound"].lean_id,
                "premise_status": "satisfied",
                "min_abs_g_point_estimate": inv["gamma_min_point"],
                "min_abs_g_lower_ci": inv["gamma_min_lower_ci"],
                "gamma_cubic_point_estimate": inv["gamma_cubic_point"],
                "gamma_cubic_lower_ci": inv["gamma_cubic_lower_ci"],
                "gamma_min_given_gamma_point_estimate": gamma_c_value,
                "gamma_critical_for_gamma": gamma_c_value,
                "curvature_point_estimate": M_hat,
                "curvature_lower_ci": M_low,
                "m_point": inv["m_point"],
                "m_low": inv["m_low"],
                "convention": inv["convention"],
                "evidence": evidence,
                "implication": THEOREMS["B3_FrumkinGammaLowerBound"].implication,
            }
            interaction_requirements.append(entry)
    elif M_hat is not None and M_hat > CURV_ATOL:
        status, prem_status = "unknown", "satisfied"
        evidence = (
            f"point estimate of max curvature is {M_hat:+.4g} V^-1 but the one-sided 95% lower "
            f"bound is {M_low:+.4g} V^-1 <= 0; no interaction lower bound is claimed"
        )
        entry = {"family": fam_id, "status": "unknown", "theorem_id": "B3_FrumkinGammaLowerBound",
                 "lean_id": THEOREMS["B3_FrumkinGammaLowerBound"].lean_id,
                 "premise_status": "satisfied", "evidence": evidence,
                 "implication": THEOREMS["B3_FrumkinGammaLowerBound"].implication}
    else:
        status, prem_status = "consistent", "satisfied"
        evidence = (
            f"one-sided 95% lower bound of max d(alpha_app)/dE = {M_low:+.4g} V^-1 <= 0; "
            "attractive interaction is not required by the data"
        )
        entry = {"family": fam_id, "status": "consistent", "theorem_id": "B3_FrumkinGammaLowerBound",
                 "lean_id": THEOREMS["B3_FrumkinGammaLowerBound"].lean_id,
                 "premise_status": "satisfied", "evidence": evidence,
                 "implication": THEOREMS["B3_FrumkinGammaLowerBound"].implication}
    families[fam_id] = entry
    if status == "falsified":
        falsified.append(entry)
    elif status == "consistent":
        not_falsified.append(fam_id)
    elif status == "unknown":
        unknown_list.append(fam_id)

    # (4) C1 reaction order vs alpha_app cone
    fam_id = "unicyclic_all_electrochemical_with_stoich_bounds"
    g_c1 = gates["C1_OrderAlphaCoupling"]
    c1_diag: dict[str, Any] = {
        "tested": False,
        "status": "unknown",
        "stoich_bounds_used": sb,
        "violation": None,
    }
    if (reaction_orders is not None and stoich_bounds_provided
            and sb.get("r_min") is not None and sb.get("r_max") is not None):
        p_pt = np.asarray(reaction_orders["p_k"])
        p_lo = np.asarray(reaction_orders["lower"])
        p_hi = np.asarray(reaction_orders["upper"])
        a_pt = reaction_orders["_alpha_pt"]
        a_lo = reaction_orders["_alpha_lo"]
        a_hi = reaction_orders["_alpha_hi"]
        Eg = np.asarray(reaction_orders["E_V"])
        r_min_all = np.asarray(sb["r_min"], dtype=float)
        r_max_all = np.asarray(sb["r_max"], dtype=float)
        q_species = int(r_min_all.size)
        raw_k = meta.get("target_reactant_index", meta.get("reactant_index", 0))
        k_val = _to_float(raw_k)
        target_k = int(k_val) if (k_val is not None and float(k_val).is_integer()) else 0
        if target_k < 0 or target_k >= q_species:
            c1_diag["reason"] = (
                f"target_reactant_index={target_k} out of range for {q_species} reactant species"
            )
        else:
            r_min_eff = float(r_min_all[target_k])
            r_max_eff = float(r_max_all[target_k])
            if q_species > 1:
                warnings.append(
                    f"stoich_bounds declare {q_species} reactant species with a single c_M "
                    f"column; C1 aligns to target_reactant_index={target_k} (default 0)."
                )
            order_atol = 1e-4
            upper_margin_pt = p_pt - r_max_eff * a_pt
            lower_margin_pt = r_min_eff * a_pt - p_pt
            p_boot = reaction_orders.get("_p_boot")
            alpha_boot_ref = main_est.alpha_boot if main_est is not None else None
            use_sim = bool(
                p_boot is not None and alpha_boot_ref is not None
                and p_boot.ndim == 2 and p_boot.shape[1] >= 2
                and alpha_boot_ref.ndim == 2
                and alpha_boot_ref.shape[1] == p_boot.shape[1]
            )
            if use_sim:
                alpha_bt = _interp_matrix(main_est.E, alpha_boot_ref, Eg)
                up_b = p_boot - r_max_eff * alpha_bt
                lo_b = r_min_eff * alpha_bt - p_boot
                # simultaneous LOWER confidence bounds on the cone violation
                # quantities (margin > 0 means outside the cone)
                up_decision, _, q_up = simultaneous_band(
                    upper_margin_pt, up_b, confidence)
                lo_decision, _, q_lo = simultaneous_band(
                    lower_margin_pt, lo_b, confidence)
            else:
                q_up = q_lo = None
                # fallback without bootstrap: pointwise one-sided lower bounds
                up_decision = p_lo - r_max_eff * a_hi
                lo_decision = r_min_eff * a_lo - p_hi
            max_upper_violation = float(np.max(up_decision))
            max_lower_violation = float(np.max(lo_decision))
            violated_mask = (up_decision > order_atol) | (lo_decision > order_atol)
            violated_idx = np.where(violated_mask)[0]
            violation_detected = bool(violated_idx.size > 0)
            c1_diag.update({
                "tested": True,
                "E_V": reaction_orders["E_V"],
                "p_k": reaction_orders["p_k"],
                "p_lower": reaction_orders["lower"],
                "p_upper": reaction_orders["upper"],
                "alpha_app": a_pt.tolist(),
                "alpha_lower": a_lo.tolist(),
                "alpha_upper": a_hi.tolist(),
                "r_min": r_min_eff,
                "r_max": r_max_eff,
                "reactant_index": target_k,
                "n_reactant_species": q_species,
                "upper_margin": upper_margin_pt.tolist(),
                "lower_margin": lower_margin_pt.tolist(),
                "max_upper_violation": max_upper_violation,
                "max_lower_violation": max_lower_violation,
                "min_lower_violation": -max_lower_violation,
                "violation_detected": violation_detected,
                "simultaneous_band": use_sim,
                "q_sup_t_up": q_up,
                "q_sup_t_lo": q_lo,
                "order_atol": order_atol,
                "n_violating_grid_points": int(violated_idx.size),
                "E_at_first_violation_V": float(Eg[violated_idx[0]]) if violation_detected else None,
            })
            if violation_detected:
                c1_diag["violation"] = {
                    "type": "upper" if max_upper_violation > order_atol else "lower",
                    "max_upper_violation": max_upper_violation,
                    "max_lower_violation": max_lower_violation,
                    "min_lower_violation": -max_lower_violation,
                }
    elif reaction_orders is not None:
        if sb is not None and sb.get("invalid_steps"):
            c1_diag["reason"] = "stoich_bounds invalid: " + "; ".join(sb["invalid_steps"])
        else:
            c1_diag["reason"] = "stoich_bounds not provided"

    diagnostics["c1_order_alpha_cone"] = c1_diag

    if not data_valid or main_est is None:
        status_c1, prem_c1, ev_c1 = "unknown", "unknown", "data invalid or insufficient"
    elif g_c1["status"] != "satisfied":
        status_c1, prem_c1 = "unknown", g_c1["status"]
        failed = [k for k, v in g_c1["premises"].items() if v["state"] != "satisfied"]
        ev_c1 = f"premise gate not satisfied (C1): {', '.join(failed)}"
    elif not c1_diag.get("tested"):
        status_c1, prem_c1 = "unknown", "satisfied"
        ev_c1 = f"C1 not tested: {c1_diag.get('reason', 'reaction-order or stoich bounds unavailable')}"
    elif c1_diag.get("violation_detected"):
        status_c1, prem_c1 = "falsified", "satisfied"
        ev_c1 = (
            f"p_k is outside the cone [r_min alpha_app, r_max alpha_app] with r_min={c1_diag['r_min']}, "
            f"r_max={c1_diag['r_max']} (reactant index {c1_diag.get('reactant_index')}): "
            f"simultaneous sup-t upper violation = {c1_diag['max_upper_violation']:+.4g}, "
            f"lower violation = {c1_diag['max_lower_violation']:+.4g} "
            f"(order_atol={c1_diag['order_atol']:g}; {c1_diag['n_violating_grid_points']} grid "
            f"points violate; first at E = {c1_diag['E_at_first_violation_V']:.4g} V)"
        )
    else:
        status_c1, prem_c1 = "consistent", "satisfied"
        ev_c1 = (
            f"p_k lies inside the cone [r_min alpha_app, r_max alpha_app] with r_min={c1_diag['r_min']}, "
            f"r_max={c1_diag['r_max']} (reactant index {c1_diag.get('reactant_index')}; simultaneous "
            f"sup-t max upper violation {c1_diag['max_upper_violation']:+.4g}, max lower violation "
            f"{c1_diag['max_lower_violation']:+.4g}, order_atol={c1_diag['order_atol']:g}); "
            "no cone violation detected"
        )
    entry_c1 = {
        "family": fam_id,
        "status": status_c1,
        "theorem_id": "C1_OrderAlphaCoupling",
        "lean_id": THEOREMS["C1_OrderAlphaCoupling"].lean_id,
        "premise_status": prem_c1,
        "evidence": ev_c1,
        "implication": THEOREMS["C1_OrderAlphaCoupling"].implication,
    }
    if status_c1 == "falsified":
        entry_c1["violation"] = c1_diag["violation"]
    families[fam_id] = entry_c1
    if status_c1 == "falsified":
        falsified.append(entry_c1)
    elif status_c1 == "consistent":
        not_falsified.append(fam_id)
    else:
        unknown_list.append(fam_id)

    # (5) C2 parallel-branch selectivity box
    fam_id = "parallel_branch_selectivity"
    g_c2 = gates["C2_SelectivityBox"]
    c2_diag: dict[str, Any] = {"tested": False, "status": "unknown", "box": None}
    if selectivity_slope is not None and alpha_bounds_valid is True:
        a_min, a_max = alpha_bounds_parsed["A"]
        b_min, b_max = alpha_bounds_parsed["B"]
        box_lo = f * (a_min - b_max)
        box_hi = f * (a_max - b_min)
        sl_lo = np.asarray(selectivity_slope["lower"])
        sl_hi = np.asarray(selectivity_slope["upper"])
        viol = bool(np.any((sl_lo > box_hi) | (sl_hi < box_lo)))
        c2_diag.update({
            "tested": True,
            "box": [box_lo, box_hi],
            "slope_min": float(np.min(sl_lo)),
            "slope_max": float(np.max(sl_hi)),
            "violation_detected": viol,
        })
    elif selectivity_slope is None:
        c2_diag["reason"] = "two product columns not present"
    else:
        c2_diag["reason"] = alpha_bounds_reason or "selectivity_alpha_bounds not provided"
    if not data_valid or selectivity_slope is None:
        status_c2, prem_c2, ev_c2 = "unknown", "unknown", "selectivity data not available"
    elif g_c2["status"] != "satisfied":
        status_c2, prem_c2 = "unknown", g_c2["status"]
        failed = [k for k, v in g_c2["premises"].items() if v["state"] != "satisfied"]
        ev_c2 = f"premise gate not satisfied (C2): {', '.join(failed)}"
    elif c2_diag.get("violation_detected"):
        status_c2, prem_c2 = "falsified", "satisfied"
        ev_c2 = f"selectivity slope uncertainty leaves the box {c2_diag['box']}"
    else:
        status_c2, prem_c2 = "consistent", "satisfied"
        ev_c2 = f"selectivity slope uncertainty inside the box {c2_diag['box']}"
    diagnostics["c2_selectivity_box"] = c2_diag
    entry_c2 = {
        "family": fam_id,
        "status": status_c2,
        "theorem_id": "C2_SelectivityBox",
        "lean_id": THEOREMS["C2_SelectivityBox"].lean_id,
        "premise_status": prem_c2,
        "evidence": ev_c2,
        "implication": THEOREMS["C2_SelectivityBox"].implication,
    }
    families[fam_id] = entry_c2
    if status_c2 == "falsified":
        falsified.append(entry_c2)
    elif status_c2 == "consistent":
        not_falsified.append(fam_id)
    else:
        unknown_list.append(fam_id)

    # --- dataset / provenance ---------------------------------------------
    dataset_info = {
        "id": meta.get("dataset_id") or meta.get("id") or "unnamed",
        "source": meta.get("source"),
        "data_type": meta.get("data_type", "experimental_or_unspecified"),
        "model": meta.get("model"),
        "n_points": int(j.size),
        "temperature_K": T_K,
        "f_V_inv": f,
        "R_u_ohm_cm2": R_u,
        "j_L_mA_cm2": jL_min,
        "ir_corrected_input": ir_corrected_flag,
        "ir_correction_applied": ir_applied,
        "ir_correction_method": ir_method,
        "branch": branch,
        "E_range_V": [float(np.min(E_work)), float(np.max(E_work))] if E_work.size else None,
        "j_range_mA_cm2": [float(np.min(j)), float(np.max(j))] if j.size else None,
    }

    report = {
        "dataset": dataset_info,
        "diagnostics": diagnostics,
        "premise_gates": gates,
        "mechanism_families": families,
        "falsified_families": falsified,
        "not_falsified_families": sorted(set(not_falsified)),
        "unknown_families": sorted(set(unknown_list)),
        "interaction_requirements": interaction_requirements,
        "warnings": warnings,
        "provenance": {
            "code": "mechanism_falsify.falsify",
            "code_version": __version__,
            "theorem_manifest_hash": theorem_manifest_hash(),
            "data_hash": data_hash,
            "seed": int(seed),
            "n_boot": int(n_boot),
            "method": method,
            "confidence": confidence,
            "confidence_interval": "one-sided 95% (5th/95th bootstrap percentiles)",
        },
    }
    return _sanitize(report)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="python3 -m mechanism_falsify.falsify",
        description=(
            "Premise-gated macroscopic-curve mechanism falsification diagnostic "
            "(ideal unicyclic + mass transport, Frumkin QE bounds, reaction-order/alpha cone)."
        ),
        epilog=(
            "Verdicts: falsified / consistent / unknown (plus requires_interaction_at_least). "
            "A family is falsified only if every premise gate is satisfied and the one-sided "
            "95% lower confidence bound crosses the theorem threshold."
        ),
    )
    p.add_argument("--input", "-i", required=False, help="CSV with columns E_V, j_mA_cm2 (or j_A_cm2)")
    p.add_argument("--meta", "-m", default=None, help="metadata JSON sidecar (T_K, R_u, j_L, stoich_bounds, assumptions)")
    p.add_argument("--out", "-o", default=None, help="output JSON report path (default: stdout)")
    p.add_argument("--T-K", dest="T_K", type=float, default=None, help="temperature in K (default 298.15)")
    p.add_argument("--R-u", dest="R_u", type=float, default=None, help="uncompensated series resistance in ohm cm^2")
    p.add_argument("--j-L", dest="j_L", type=float, default=None, help="limiting current in mA/cm^2 (scalar)")
    p.add_argument("--stoich-r-min", dest="stoich_r_min", type=float, default=None, help="C1 lower stoichiometric ratio r_min")
    p.add_argument("--stoich-r-max", dest="stoich_r_max", type=float, default=None, help="C1 upper stoichiometric ratio r_max")
    p.add_argument("--bootstrap", type=int, default=500, help="bootstrap replicates B (default 500)")
    p.add_argument("--seed", type=int, default=20261222, help="random seed (default 20261222)")
    p.add_argument("--method", choices=["local_poly", "savgol"], default="local_poly", help="smoothing method")
    p.add_argument("--n-grid", type=int, default=120, help="number of interior evaluation points")
    p.add_argument("--confidence", type=float, default=0.95, help="one-sided confidence level (default 0.95)")
    p.add_argument("--trim", type=float, default=0.1, help="fraction trimmed from each potential edge")
    p.add_argument("--version", action="version", version=f"%(prog)s {__version__}")
    return p


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)
    if not args.input:
        parser.print_usage(sys.stderr)
        print("error: --input CSV is required (use --help for details)", file=sys.stderr)
        return 2
    try:
        meta: dict = {}
        if args.meta:
            with open(args.meta, "r", encoding="utf-8") as fh:
                meta = json.load(fh)
            if not isinstance(meta, dict):
                raise ValueError("metadata JSON must be an object")
        if args.T_K is not None:
            meta["T_K"] = args.T_K
        if args.R_u is not None:
            meta["R_u"] = args.R_u
        if args.j_L is not None:
            meta["j_L"] = args.j_L
        if args.stoich_r_min is not None or args.stoich_r_max is not None:
            sb = dict(meta.get("stoich_bounds") or {})
            if args.stoich_r_min is not None:
                sb["r_min"] = args.stoich_r_min
            if args.stoich_r_max is not None:
                sb["r_max"] = args.stoich_r_max
            meta["stoich_bounds"] = sb
        with open(args.input, "rb") as fh:
            data_hash = hashlib.sha256(fh.read()).hexdigest()
        data = load_csv(args.input)
        warnings = list(data.get("warnings") or [])
        report = analyze(
            data["E_V"],
            data["j_mA_cm2"],
            j_err_mA_cm2=data["j_err_mA_cm2"],
            c_M=data["c_M"],
            FE=data["FE"],
            FE_columns=data.get("FE_columns"),
            meta=meta,
            n_boot=args.bootstrap,
            seed=args.seed,
            method=args.method,
            n_grid=args.n_grid,
            confidence=args.confidence,
            trim_fraction=args.trim,
            data_hash=data_hash,
            extra_warnings=warnings,
        )
    except Exception as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    text = json.dumps(report, indent=2, ensure_ascii=False)
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text + "\n", encoding="utf-8")
        # concise human summary on stderr
        print(f"report written to {out_path}", file=sys.stderr)
        for fam in report["falsified_families"]:
            print(f"  FALSIFIED: {fam['family']} ({fam['theorem_id']})", file=sys.stderr)
        for name in report["not_falsified_families"]:
            print(f"  consistent: {name}", file=sys.stderr)
        for name in report["unknown_families"]:
            print(f"  unknown: {name}", file=sys.stderr)
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
