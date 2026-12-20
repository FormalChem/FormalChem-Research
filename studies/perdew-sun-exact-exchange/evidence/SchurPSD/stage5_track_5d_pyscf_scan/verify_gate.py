"""WP-5D-1 independent fail-closed verification gate.

Every scanned state (and especially any raw C_PS exceedance) is rebuilt from
its saved parameters and re-checked with independent recomputations before any
verdict is emitted:

  (1) Reconstruction: mol rebuilt from the saved atom/basis/charge/spin; the
      single-spin AO 1-RDM rebuilt as P = C diag(occ) C^H from the saved
      occupied natural-orbital coefficients; Hermiticity P = P^H, overlap S
      positive definite, SCF convergence flag, exact spin trace tr(P S) vs the
      saved N_sigma, and generalised occupations 0 <= lambda_i <= 1.
  (2) Independent exchange X: Route 1 AO get_jk (real hermi=1 + antisymmetric
      hermi=0 imaginary part) AND Route 2 chunked MO contraction are both
      recomputed; they must agree with each other (X_rel_diff) and with the
      saved X (rebuild tolerance).
  (3) Independent denominator I: two DFT grids (treutler-L5 vs mura_knowles-L7)
      recomputed; their spread must be within tolerance, and consistent with
      the saved I.
  (4) Gauge-invariant real-space ring: the SAVED spatial witness is re-evaluated
      directly in 60-digit Decimal on 100% of genuinely complex states.

Strict tri-state verdict with raw exceedances ALWAYS preserved:
  GATE_FAILED  if any input/schema/coverage/reconstruction/trace/precision gate
               fails (raw_exceedances_scan/rebuilt still populated);
  CANDIDATE_REQUIRES_VERIFICATION  else if any raw scan OR rebuilt exceedance;
  UNDECIDED    otherwise.
A raw scan exceedance is NEVER overwritten by its rebuilt value, NEVER dropped
on malformed sibling rows, and NEVER downgraded to UNDECIDED.  All JSON is
strict RFC 8259 (no NaN/Infinity, no duplicate keys, no personal paths).
"""
from __future__ import annotations

import argparse
import json
import math
import re
import time
from pathlib import Path

import numpy as np
from pyscf import gto

import ps_core as core

OUT = Path(__file__).resolve().parent

HERM_TOL = 1e-10
OCC_TOL = 1e-8
TRACE_TOL = 1e-6
REBUILD_TOL = 1e-6          # rebuilt X vs saved X
X_REL_TOL = 1e-6           # route1 vs route2
I_SPREAD_TOL = 1e-5        # two independent grids
I_REBUILD_TOL = 5e-3       # rebuilt I vs saved I (grids rebuilt, slightly looser)
RATIO_SCAN_TOL = 5e-3      # rebuilt ratio vs saved ratio
RING_GATE = 1e-6
RING_HP_TOL = 1e-9

AXES = ("A1", "A2", "A3", "A4", "A5")
TARGET_DISTINCT = 200
SMALL_NAO = 40


# --------------------------------------------------------------------------
# raw-exceedance detection and verbatim preservation (shared discipline)
# --------------------------------------------------------------------------
def _is_finite_num(v):
    return core._is_finite_num(v)


def _pos_overflow_int(v):
    return core._pos_overflow_int(v)


def _pos_overflow_int_str(v):
    return core._pos_overflow_int_str(v)


def _json_safe(obj):
    return core._json_safe(obj)


def _scan_raw_exceed(r) -> bool:
    """raw ratio >= C_PS, X/I >= C_PS, OR cube_test > 0 (verbatim; also catches
    positive overflowing ints / digit strings and positive non-finite JSON
    float sentinels like '<nonfinite_float:1e320>')."""
    if not isinstance(r, dict):
        return False
    ratio, cube = r.get("ratio"), r.get("cube_test")
    ratio_hit = bool((_is_finite_num(ratio) and (float(ratio) >= core.C_PS or core.exceeds_ps(float(ratio))))
                     or _pos_overflow_int(ratio) or _pos_overflow_int_str(ratio)
                     or core._pos_nonfinite_float_sentinel(ratio))
    cube_hit = bool((_is_finite_num(cube) and float(cube) > 0.0)
                    or _pos_overflow_int(cube) or _pos_overflow_int_str(cube)
                    or core._pos_nonfinite_float_sentinel(cube))
    calc_hit = core._ratio_pair_exceeds_ps(r.get("X"), r.get("I"))
    return ratio_hit or cube_hit or calc_hit or bool(r.get("exceeds_CPS_raw") is True)


def _compact(r) -> dict:
    if not isinstance(r, dict):
        return dict(axis=None, label=None, params=None, ratio=None, cube_test=None,
                    malformed_record=True)
    out = dict(
        axis=core._json_safe(r.get("axis")),
        label=core._json_safe(r.get("label")),
        params=core._json_safe(r.get("params")),
        ratio=core._normalize_raw_scalar(r.get("ratio")),
        cube_test=core._normalize_raw_scalar(r.get("cube_test")))
    if "X" in r:
        out["X"] = core._normalize_raw_scalar(r.get("X"))
    if "I" in r:
        out["I"] = core._normalize_raw_scalar(r.get("I"))
    return out


def _sanitize_exc(exc: Exception) -> str:
    if isinstance(exc, OSError):
        return f"OSError(errno={exc.errno}): {core.scrub_path(str(exc.strerror))}"
    return core.scrub_path(str(exc))


def _raw_merge_key(axis, label, params, norm_ratio) -> str:
    """Hashable merge key computed from RAW (unsanitized) identifiers +
    normalized ratio using JSON encoding, so unhashable label/params (list/dict)
    never raise TypeError and distinct raw paths are not collapsed before
    output scrubbing."""
    return json.dumps(
        [axis, label, params, None if norm_ratio is None else str(norm_ratio)],
        sort_keys=True,
        default=str,
    )


def _merge_key(comp) -> str:
    """Fallback merge key from an already-compacted record."""
    return _raw_merge_key(comp.get("axis"), comp.get("label"), comp.get("params"), comp.get("ratio"))


def _merge_into(bucket: dict, comp: dict, raw_key: str = None):
    k = raw_key if raw_key is not None else _merge_key(comp)
    if k not in bucket:
        bucket[k] = dict(comp)
        return
    cur = bucket[k]
    # Preserve conflicting non-null ratio, cube_test, X, or I values instead of
    # silently discarding the second record; still backfill complementary None.
    conflict = False
    for fld in ("ratio", "cube_test", "X", "I"):
        cv, nv = cur.get(fld), comp.get(fld)
        if cv is not None and nv is not None and cv != nv:
            conflict = True
            break
    if conflict:
        disambig = json.dumps(
            [k, str(comp.get("ratio")), str(comp.get("cube_test")),
             str(comp.get("X")), str(comp.get("I"))],
            sort_keys=True,
            default=str,
        )
        if disambig not in bucket:
            bucket[disambig] = dict(comp)
        return
    for fld in ("ratio", "cube_test", "X", "I"):          # fill complementary non-null fields
        if cur.get(fld) is None and comp.get(fld) is not None:
            cur[fld] = comp[fld]


def extract_raw_scan_exceedances(scan) -> list:
    """ALL readable raw exceedances from rows + top-level raw_exceedances,
    BEFORE any schema/coverage filtering, never raising.  Records are MERGED by
    raw (unsanitized) (state key, normalized ratio) so unhashable fields never
    crash, distinct raw paths do not collapse, and complementary fields (e.g.
    cube_test) are combined before output path scrubbing."""
    if not isinstance(scan, dict):
        return []
    bucket = {}

    def _add(item, force=False):
        if not isinstance(item, dict):
            return
        if not force and not _scan_raw_exceed(item):
            return
        comp = _compact(item)
        rk = _raw_merge_key(item.get("axis"), item.get("label"), item.get("params"), comp.get("ratio"))
        _merge_into(bucket, comp, raw_key=rk)

    rows = scan.get("rows")
    if isinstance(rows, list):
        for r in rows:
            _add(r, force=False)
    top = scan.get("raw_exceedances")
    if isinstance(top, list):
        for r in top:
            _add(r, force=True)
    # Second pass: if a top-level raw_exceedances entry shares the same
    # (axis, label, params, ratio) key as a scan row that carried a conflicting
    # field (e.g. cube_test=-10**320), merge the scan row so the conflict is
    # preserved regardless of list ordering.
    if isinstance(rows, list) and bucket:
        existing_rks = set(bucket.keys())
        for r in rows:
            if not isinstance(r, dict):
                continue
            comp = _compact(r)
            rk = _raw_merge_key(r.get("axis"), r.get("label"), r.get("params"), comp.get("ratio"))
            if rk in existing_rks:
                _merge_into(bucket, comp, raw_key=rk)
    return list(bucket.values())


# --------------------------------------------------------------------------
# schema / coverage validation
# --------------------------------------------------------------------------
def _rebuild_C_occ_raw(r):
    cre = np.asarray(r["orb_coeff_re"], dtype=float)
    cim = np.asarray(r["orb_coeff_im"], dtype=float)
    return cre + 1j * cim, np.asarray(r["occ"], dtype=float)


def _strict_cart(r) -> bool:
    if "cart" not in r:
        return False
    val = r.get("cart")
    if type(val) is not bool:
        raise TypeError(f"cart must be a bool, got {type(val).__name__}")
    return val


def row_fingerprint(r):
    """Independent canonical fingerprint of a scan row: full molecular identity
    + P rebuilt from the saved occupied natural orbitals (P1-1).  Does not trust
    the scan's own dedup; renamed copies of one state collapse here."""
    C, occ = _rebuild_C_occ_raw(r)
    return core.state_fingerprint(r.get("atom"), r.get("basis"), r.get("charge"),
                                  r.get("spin"), C, occ, cart=_strict_cart(r))


STATE_ORIGINS = ("molecular_scf_channel", "constructed_complex_1rdm")
CORRELATED_METHOD_PREFIXES = ("MP2", "CASSCF", "FCI")
LARGE_BASIS_KEYS = ("augccpvqz", "augccpv5z", "ccpv5z")


def _is_valid_raw_scalar_field(v) -> bool:
    """True iff ``v`` is None or a finite binary64-representable JSON number;
    rejects bool/list/dict, overflowing integers (e.g. +-10**320), and
    non-finite float sentinels so schema validation fails closed while
    ``_normalize_raw_scalar`` still preserves them verbatim."""
    if v is None:
        return True
    if isinstance(v, bool):
        return False
    return bool(_is_finite_num(v))


def validate_raw_exceedance_item(item, prefix: str) -> list:
    """Strict schema check for an exceedance entry in raw_exceedances* lists.
    Invalid identifier types (e.g. list/dict) or non-scalar ratio/cube_test
    emit validation issues so the gate fails closed instead of accepting them."""
    errs = []
    if not isinstance(item, dict):
        return [f"{prefix} is not an object ({type(item).__name__})"]
    for fld in ("axis", "label", "params"):
        val = item.get(fld)
        if not isinstance(val, str) or not val.strip():
            errs.append(f"{prefix}.{fld} must be a non-empty string (got {type(val).__name__})")
    if "ratio" not in item:
        errs.append(f"{prefix} missing required key 'ratio'")
    elif not _is_valid_raw_scalar_field(item.get("ratio")):
        errs.append(f"{prefix}.ratio has invalid scalar type ({type(item.get('ratio')).__name__})")
    if "cube_test" in item and not _is_valid_raw_scalar_field(item.get("cube_test")):
        errs.append(f"{prefix}.cube_test has invalid scalar type ({type(item.get('cube_test')).__name__})")
    for fld in ("X", "I"):
        if fld in item and not _is_valid_raw_scalar_field(item.get(fld)):
            errs.append(f"{prefix}.{fld} has invalid scalar type ({type(item.get(fld)).__name__})")
    return errs


def _check_axis_origin_binding(r) -> list:
    """Bidirectional axis <-> state_origin and physical axis-content invariants:
      - A1..A4 <=> state_origin == 'molecular_scf_channel' and non-complex
      - A5     <=> state_origin == 'constructed_complex_1rdm' and genuinely_complex
      - A1..A3: UHF; A2 single-atom (natoms == 1); A3 multi-atom (natoms >= 2)
      - A4: correlated post-HF / multireference method (MP2 / CASSCF / FCI)
    """
    errs = []
    axis_val = r.get("axis")
    origin_val = r.get("state_origin")
    method_val = r.get("method")
    if axis_val not in AXES:
        errs.append(f"unknown axis ({axis_val!r})")
        return errs
    if origin_val not in STATE_ORIGINS:
        errs.append(f"missing/invalid state_origin ({origin_val!r})")
        return errs
    if axis_val == "A5":
        if origin_val != "constructed_complex_1rdm":
            errs.append(f"axis A5 requires state_origin='constructed_complex_1rdm', got {origin_val!r}")
        if r.get("genuinely_complex") is not True:
            errs.append("axis A5 requires genuinely_complex=True")
        ri = r.get("ring_invariant")
        if not _is_finite_num(ri) or float(ri) <= RING_GATE:
            errs.append(f"axis A5 requires ring_invariant > {RING_GATE:g}")
    else:
        if origin_val != "molecular_scf_channel":
            errs.append(f"axis {axis_val} requires state_origin='molecular_scf_channel', got {origin_val!r}")
        if r.get("genuinely_complex") is True:
            errs.append(f"axis {axis_val} cannot mark genuinely_complex=True")
        if axis_val in ("A1", "A2", "A3"):
            if method_val != "UHF":
                errs.append(f"axis {axis_val} requires method='UHF', got {method_val!r}")
        elif axis_val == "A4":
            if not isinstance(method_val, str) or not any(
                method_val.startswith(p) for p in CORRELATED_METHOD_PREFIXES
            ):
                errs.append(f"axis A4 requires correlated method ({CORRELATED_METHOD_PREFIXES}), got {method_val!r}")
        if axis_val in ("A2", "A3") and isinstance(r.get("atom"), str):
            try:
                nat = len(gto.mole.format_atom(r["atom"]))
                if axis_val == "A2" and nat != 1:
                    errs.append(f"axis A2 (atoms/ions) requires 1 atom, got {nat}")
                elif axis_val == "A3" and nat < 2:
                    errs.append(f"axis A3 (bond dissociation) requires >= 2 atoms, got {nat}")
            except Exception:   # noqa: BLE001
                errs.append(f"axis {axis_val} could not parse atom geometry")
    return errs


def _row_schema(r) -> list:
    errs = []
    if not isinstance(r, dict):
        return ["row is not an object"]
    for k in ("axis", "label", "params", "basis", "atom", "method", "spin_channel"):
        if not isinstance(r.get(k), str) or not r.get(k):
            errs.append(f"missing/invalid {k}")
    if r.get("spin_channel") not in ("a", "b"):
        errs.append(f"invalid spin_channel ({r.get('spin_channel')!r})")
    if "cart" in r and type(r.get("cart")) is not bool:
        errs.append(f"invalid cart (must be bool, got {type(r.get('cart')).__name__})")
    errs.extend(_check_axis_origin_binding(r))
    if not _is_finite_num(r.get("target_N_sigma")) or float(r.get("target_N_sigma", -1)) <= 0.0:
        errs.append("missing/non-positive target_N_sigma")
    for k in ("charge", "spin", "nao", "nocc"):
        if not isinstance(r.get(k), int) or isinstance(r.get(k), bool):
            errs.append(f"missing/invalid {k}")
    if r.get("converged") is not True:
        errs.append("state not converged")
    if not _is_finite_num(r.get("ratio")) or float(r.get("ratio")) < 0.0:
        errs.append("missing/invalid ratio")
    if not _is_finite_num(r.get("X")) or float(r.get("X")) < 0.0:
        errs.append("missing/invalid X")
    if not _is_finite_num(r.get("I")) or float(r.get("I")) <= 0.0:
        errs.append("missing/non-positive I")
    if not _is_finite_num(r.get("N_sigma")):
        errs.append("missing/non-finite N_sigma")
    if (_is_finite_num(r.get("X")) and _is_finite_num(r.get("I"))
            and float(r["I"]) > 0.0 and _is_finite_num(r.get("ratio"))):
        calc = float(r["X"]) / float(r["I"])
        if not math.isfinite(calc) or abs(calc - float(r["ratio"])) > 1e-9 * max(abs(calc), 1.0):
            errs.append("ratio inconsistent with X/I")
    for k in ("occ", "orb_coeff_re", "orb_coeff_im"):
        if not isinstance(r.get(k), list) or len(r.get(k)) == 0:
            errs.append(f"missing/empty {k}")
    if "ring_invariant" in r and not _is_finite_num(r.get("ring_invariant")):
        errs.append("non-finite ring_invariant")
    if "cube_test" in r and not _is_valid_raw_scalar_field(r.get("cube_test")):
        errs.append("missing/invalid cube_test")
    return errs


def validate_scan(scan) -> list:
    issues = []
    if not isinstance(scan, dict):
        return ["scan root is not a JSON object"]
    rows = scan.get("rows")
    if not isinstance(rows, list) or not rows:
        return ["scan has no rows"]
    if type(scan.get("n_states")) is not int or scan.get("n_states") != len(rows):
        issues.append(f"n_states {scan.get('n_states')} != len(rows) {len(rows)}")
    keys, axes, fps = [], set(), set()
    for idx, r in enumerate(rows):
        errs = _row_schema(r)
        if errs:
            issues.append(f"row[{idx}] malformed: {'; '.join(errs)}")
            continue
        keys.append((r["axis"], r["label"], r["params"]))
        axes.add(r["axis"])
        try:
            fps.add(row_fingerprint(r))
        except Exception as exc:   # noqa: BLE001
            issues.append(f"row[{idx}] fingerprint failed: {_sanitize_exc(exc)}")
    if len(set(keys)) != len(keys):
        issues.append("duplicate (axis,label,params) state keys in scan")
    for a in AXES:
        if a not in axes:
            issues.append(f"axis {a} absent")
    # Axis-level physical coverage checks (prevent cross-axis relabelling)
    a1_bases = set()
    a4_has_frac = False
    a5_count = 0
    for r in rows:
        if not isinstance(r, dict):
            continue
        ax = r.get("axis")
        if ax == "A1" and isinstance(r.get("basis"), str) and r["basis"].strip():
            try:
                a1_bases.add(core._canon_basis_key(r["basis"]))
            except Exception:   # noqa: BLE001
                pass
        elif ax == "A4" and isinstance(r.get("occ"), list):
            if any(_is_finite_num(o) and 1e-4 < float(o) < 1.0 - 1e-4 for o in r["occ"]):
                a4_has_frac = True
        elif ax == "A5" and r.get("state_origin") == "constructed_complex_1rdm":
            a5_count += 1
    if "A1" in axes and (len(a1_bases) < 2 or not (a1_bases & set(LARGE_BASIS_KEYS))):
        issues.append(f"axis A1 lacks multi-basis QZ/5Z convergence coverage (bases={sorted(a1_bases)})")
    if "A4" in axes and not a4_has_frac:
        issues.append("axis A4 lacks genuinely fractional natural occupations (1e-4 < n_i < 1-1e-4)")
    if "A5" in axes and a5_count == 0:
        issues.append("axis A5 has zero constructed_complex_1rdm rows")
    # INDEPENDENT distinct count by canonical fingerprint (renamed copies collapse)
    n_distinct = len(fps)
    if len(keys) and n_distinct < len(keys):
        issues.append(f"scan contains {len(keys)-n_distinct} duplicate physical 1-RDM(s) "
                      f"under distinct labels (independent fingerprint)")
    if n_distinct < TARGET_DISTINCT:
        issues.append(f"distinct verified states {n_distinct} < target {TARGET_DISTINCT}")
    # calibration must be present and fully passing (P1-4)
    cal = scan.get("calibration")
    if not isinstance(cal, dict):
        issues.append("calibration missing or not an object")
    else:
        if cal.get("all_pass") is not True:
            issues.append("calibration all_pass is not True")
        for sub in ("gaussian_primitive", "hydrogen_1s_slater"):
            s = cal.get(sub)
            if not isinstance(s, dict) or s.get("passed") is not True:
                issues.append(f"calibration {sub} missing or not passed")
    if "raw_exceedances" in scan:
        if not isinstance(scan["raw_exceedances"], list):
            issues.append("top-level raw_exceedances is not a list")
        else:
            for i, item in enumerate(scan["raw_exceedances"]):
                issues.extend(validate_raw_exceedance_item(item, f"top-level raw_exceedances[{i}]"))
    return issues


# --------------------------------------------------------------------------
# reconstruction + independent per-state verification
# --------------------------------------------------------------------------
def _rebuild_mol(rec):
    return gto.M(atom=rec["atom"], basis=rec["basis"], charge=int(rec["charge"]),
                 spin=int(rec["spin"]), cart=_strict_cart(rec), verbose=0)


def _rebuild_C_occ(rec):
    cre = np.asarray(rec["orb_coeff_re"], dtype=float)
    cim = np.asarray(rec["orb_coeff_im"], dtype=float)
    C = cre + 1j * cim
    occ = np.asarray(rec["occ"], dtype=float)
    if C.ndim != 2 or C.shape[1] != occ.shape[0]:
        raise ValueError("orb_coeff / occ shape mismatch")
    return C, occ


def audit_all_complex_witnesses(rows) -> tuple:
    """60-digit Decimal re-verification of SAVED spatial witnesses across ALL
    rows claiming ring_invariant > RING_GATE (100% of complex states)."""
    issues, checked, passed, failures, max_rel = [], 0, 0, [], 0.0
    for idx, r in enumerate(rows):
        if not isinstance(r, dict):
            continue
        ri = r.get("ring_invariant")
        claimed = (_is_finite_num(ri) and float(ri) > RING_GATE) or r.get("genuinely_complex") is True
        if not claimed:
            continue
        checked += 1
        key = f"{r.get('axis')} {r.get('label')}"
        wit = r.get("ring_witness")
        if not _is_finite_num(ri) or not _is_valid_witness(wit):
            msg = f"complex row[{idx}] ({key}) missing/invalid saved witness or ring_invariant"
            issues.append(msg); failures.append(msg); continue
        try:
            mol = _rebuild_mol(r)
            C, occ = _rebuild_C_occ(r)
            hp = core.realspace_ring_hp(mol, C, occ, wit)
        except Exception as exc:   # noqa: BLE001
            msg = f"complex row[{idx}] ({key}) 60-digit Decimal witness eval failed: {_sanitize_exc(exc)}"
            issues.append(msg); failures.append(msg); continue
        rel = abs(hp - float(ri)) / max(abs(float(ri)), 1e-30)
        if hp <= RING_GATE or rel > RING_HP_TOL:
            msg = (f"complex row[{idx}] ({key}) witness failed 60-digit Decimal check "
                   f"(saved={float(ri):.9g}, hp={hp:.9g}, rel_dev={rel:.2e})")
            issues.append(msg); failures.append(msg)
        else:
            passed += 1
            max_rel = max(max_rel, rel)
    return dict(n_checked=checked, n_passed=passed, n_failed=len(failures),
                max_rel_dev=float(max_rel), failures=failures), issues


def _is_valid_witness(w) -> bool:
    if not isinstance(w, list) or len(w) != 3:
        return False
    for pt in w:
        if not isinstance(pt, list) or len(pt) != 3 or not all(_is_finite_num(c) for c in pt):
            return False
    return True


def build_todo(rows, top=None):
    """Verify 100% of counted states (P1-3): no state is left unverified where an
    out-of-range occupation or a tampered value could hide.  Every valid row is
    returned; the breakdown is reported for transparency."""
    valid = [r for r in rows if isinstance(r, dict)
             and all(isinstance(r.get(k), str) for k in ("axis", "label", "params"))]
    finite = [r for r in valid if _is_finite_num(r.get("ratio"))]
    forced = [r for r in valid if _scan_raw_exceed(r)]
    complexers = [r for r in valid if r.get("genuinely_complex") is True]
    frac = [r for r in valid if r["axis"] == "A4"]
    large = [r for r in valid if isinstance(r.get("basis"), str)
             and ("pv5z" in r["basis"] or "pvqz" in r["basis"])]
    return valid, dict(n_total=len(valid), n_finite=len(finite), n_forced=len(forced),
                       n_complex=len(complexers), n_frac=len(frac), n_large=len(large))


def verify_one(rec, log):
    validity, precision = [], []
    mol = _rebuild_mol(rec)
    C, occ = _rebuild_C_occ(rec)
    P = (C * occ) @ C.conj().T
    S = mol.intor("int1e_ovlp")

    herm_P = float(np.max(np.abs(P - P.conj().T)))
    herm_S = float(np.max(np.abs(S - S.T)))
    evS = np.linalg.eigvalsh(S)
    if evS.min() <= 0:
        validity.append(f"overlap not positive definite (min eig {evS.min():.3e})")
    if herm_P > HERM_TOL:
        validity.append(f"P not Hermitian ({herm_P:.2e})")
    if herm_S > HERM_TOL:
        validity.append(f"S not symmetric ({herm_S:.2e})")

    # generalised occupations and S-orthonormality of the rebuilt natural orbitals
    occ2 = np.linalg.eigvalsh(core.mat_pow(S, 0.5) @ P @ core.mat_pow(S, 0.5)).real
    if occ2.min() < -OCC_TOL or occ2.max() > 1.0 + OCC_TOL:
        validity.append(f"occupations out of [0,1] ([{occ2.min():.3e},{occ2.max():.3e}])")
    orth = float(np.max(np.abs(C.conj().T @ S @ C - np.eye(C.shape[1]))))
    if orth > 1e-6:
        validity.append(f"natural orbitals not S-orthonormal ({orth:.2e})")

    # physical trace tr(P S) vs the EXPLICIT target_N_sigma (non-circular, P1-2):
    # for molecular_scf_channel, target is independently checked against
    # mol.nelec[spin_channel]; for constructed_complex_1rdm, against sum(occ)
    # and target_N_sigma.  Saved N_sigma is also cross-checked.
    N_phys = float(np.real(np.einsum("ij,ji->", P, S)))
    saved_N = rec.get("N_sigma")
    if not _is_finite_num(saved_N):
        validity.append("missing/non-finite saved N_sigma")
    elif abs(N_phys - float(saved_N)) > TRACE_TOL:
        validity.append(f"tr(PS) {N_phys:.9f} != saved N_sigma {float(saved_N):.9f}")
    target_N = rec.get("target_N_sigma")
    origin = rec.get("state_origin")
    axis_val = rec.get("axis")
    validity.extend(_check_axis_origin_binding(rec))
    if not _is_finite_num(target_N) or float(target_N) <= 0.0:
        validity.append("missing/non-positive target_N_sigma")
    elif abs(N_phys - float(target_N)) > TRACE_TOL:
        validity.append(f"tr(PS) {N_phys:.9f} != target_N_sigma {float(target_N):.9f} "
                        f"[{origin}]")
    if origin == "molecular_scf_channel" or axis_val in ("A1", "A2", "A3", "A4"):
        ch = rec.get("spin_channel")
        if ch not in ("a", "b"):
            validity.append(f"invalid spin_channel {ch!r}")
        else:
            exp_N = float(mol.nelec[0] if ch == "a" else mol.nelec[1])
            if _is_finite_num(target_N) and abs(float(target_N) - exp_N) > 1e-9:
                validity.append(f"molecular target_N_sigma {target_N} != mol.nelec[{ch}]={exp_N}")
            if abs(N_phys - exp_N) > TRACE_TOL:
                validity.append(f"tr(PS) {N_phys:.9f} != mol.nelec[{ch}]={exp_N}")
    elif origin == "constructed_complex_1rdm":
        occ_sum = float(np.sum(occ))
        if _is_finite_num(target_N) and abs(occ_sum - float(target_N)) > TRACE_TOL:
            validity.append(f"constructed sum(occ) {occ_sum:.9f} != target_N_sigma {float(target_N):.9f}")

    # independent dual-route exchange
    budget = int(mol.nao) if mol.nao <= SMALL_NAO else 8
    x1 = core.X_route1_getjk(mol, P)
    x2 = core.X_route2_mo(mol, C, occ, ao_budget=budget)
    x_rel = abs(x1 - x2) / max(abs(x1), 1e-30)
    if x_rel > X_REL_TOL:
        precision.append(f"route1/route2 X spread ({x_rel:.2e})")
    saved_X = rec.get("X")
    rebuild_X_dev = None
    if not _is_finite_num(saved_X):
        validity.append("missing/non-finite saved X")
    else:
        rebuild_X_dev = abs(x1 - float(saved_X)) / max(abs(float(saved_X)), 1e-30)
        if rebuild_X_dev > REBUILD_TOL:
            validity.append(f"rebuilt X deviates from saved ({rebuild_X_dev:.2e})")

    # independent dual-grid denominator
    Idat = core.I_dual_grid(mol, P)
    I_spread = Idat["I_spread"]
    if I_spread > I_SPREAD_TOL:
        precision.append(f"I dual-grid spread ({I_spread:.2e})")
    I_b = Idat["I"]
    saved_I = rec.get("I")
    if not _is_finite_num(saved_I) or float(saved_I) <= 0.0:
        validity.append("missing/non-positive saved I")
    elif _is_finite_num(I_b) and float(I_b) > 0.0 and \
            abs(I_b - float(saved_I)) / max(abs(float(saved_I)), 1e-30) > I_REBUILD_TOL:
        validity.append(f"rebuilt I deviates from saved ({abs(I_b-float(saved_I))/abs(float(saved_I)):.2e})")

    # guard the division: ratio only when x1 and I_b are finite and I_b > 0 (P1-4);
    # never raise, so a sibling 10**320 exceedance is never lost.
    if _is_finite_num(x1) and _is_finite_num(I_b) and float(I_b) > 0.0:
        ratio = float(x1) / float(I_b)
    else:
        ratio = float("nan")
        validity.append("cannot form rebuilt ratio (non-finite X or non-positive I)")
    saved_ratio = rec.get("ratio")
    if _is_finite_num(saved_ratio) and math.isfinite(ratio):
        dev = abs(ratio - float(saved_ratio)) / max(abs(float(saved_ratio)), 1e-30)
        if dev > RATIO_SCAN_TOL:
            validity.append(f"rebuilt ratio deviates from scan ({dev:.2e})")
    cube = float(core.cube_test(ratio)) if math.isfinite(ratio) else None
    rebuilt_exceeds = bool(math.isfinite(ratio) and (float(ratio) >= core.C_PS
                                                     or core.exceeds_ps(float(ratio))
                                                     or (cube is not None and cube > 0.0)))

    # gauge-invariant real-space ring at the SAVED witness, 60-digit Decimal
    saved_ri = rec.get("ring_invariant")
    saved_wit = rec.get("ring_witness")
    claims_complex = (_is_finite_num(saved_ri) and float(saved_ri) > RING_GATE) \
        or rec.get("genuinely_complex") is True
    ring_hp = ring_hp_dev = None
    if claims_complex:
        if not _is_finite_num(saved_ri) or not _is_valid_witness(saved_wit):
            validity.append("complex state missing/invalid saved ring_witness or ring_invariant")
            genuinely_complex = True
        else:
            ring_hp = core.realspace_ring_hp(mol, C, occ, saved_wit)
            ring_hp_dev = abs(ring_hp - float(saved_ri)) / max(abs(float(saved_ri)), 1e-30)
            if ring_hp <= RING_GATE or ring_hp_dev > RING_HP_TOL:
                validity.append(f"saved ring witness failed 60-digit Decimal check "
                                f"(saved={float(saved_ri):.9g}, hp={ring_hp:.9g}, rel_dev={ring_hp_dev:.2e})")
            genuinely_complex = bool(ring_hp is not None and ring_hp > RING_GATE)
    else:
        rs_val, _, _ = core.realspace_ring(mol, C, occ)
        if rs_val > RING_GATE:
            validity.append(f"scan marked state non-complex but reconstructed kernel has ring={rs_val:.2e}")
            genuinely_complex = True
        else:
            genuinely_complex = False

    scan_exceeds = _scan_raw_exceed(rec)
    issues = validity + precision
    fp = core.state_fingerprint(rec["atom"], rec["basis"], rec["charge"],
                                rec["spin"], C, occ, cart=_strict_cart(rec))
    entry = dict(
        axis=rec["axis"], label=rec["label"], params=rec["params"],
        basis=rec["basis"], nao=int(mol.nao), nocc=int(C.shape[1]),
        state_fingerprint=fp,
        N_phys=N_phys, saved_N_sigma=float(saved_N) if _is_finite_num(saved_N) else None,
        target_N_sigma=float(target_N) if _is_finite_num(target_N) else None,
        state_origin=origin,
        X_route1=float(x1), X_route2=float(x2), X_rel_diff=float(x_rel),
        X_saved=float(saved_X) if _is_finite_num(saved_X) else None,
        rebuild_X_rel_dev=float(rebuild_X_dev) if rebuild_X_dev is not None else None,
        I_treutler_L5=float(Idat["I_treutler_L5"]), I_mura_knowles_L7=float(Idat["I_mura_knowles_L7"]),
        I_b=float(I_b), I_spread=float(I_spread),
        ratio=float(ratio) if math.isfinite(ratio) else None,
        ratio_scan=core._normalize_raw_scalar(saved_ratio),
        cube_test=cube, occupations=[float(occ2.min()), float(occ2.max())],
        hermiticity_P=herm_P, overlap_min_eig=float(evS.min()), orthonormality=orth,
        ring_invariant=float(saved_ri) if _is_finite_num(saved_ri) else 0.0,
        ring_invariant_hp_decimal=ring_hp, ring_hp_rel_dev=ring_hp_dev,
        genuinely_complex=genuinely_complex,
        exceeds_C1=bool(math.isfinite(ratio) and ratio > core.C_1_REF),
        scan_exceeds_CPS_raw=scan_exceeds, rebuilt_exceeds_CPS=rebuilt_exceeds,
        validity_issues=validity, precision_issues=precision, gate_issues=issues)
    status = "ok" if not issues else ("INVALID" if validity else "prec")
    log(core.scrub_path(
        f"  {rec['axis']} {str(rec['label']):28s} ratio={ratio:.9f} "
        f"X(rel {x_rel:.1e}) I(spread {I_spread:.1e}) ring={entry['ring_invariant']:.2e} [{status}]"
        + ("  *SCAN-RAW-EXCEED*" if scan_exceeds else "")
        + ("  *REBUILT-EXCEED*" if rebuilt_exceeds else "")))
    return core.clean_for_json(entry)


# --------------------------------------------------------------------------
# verdict assembly and output
# --------------------------------------------------------------------------
def assemble_verdict(global_issues, report, raw_scan):
    """Strict precedence; raw_scan is every readable raw scan exceedance,
    raw_rebuilt every verified rebuilt exceedance.  Neither is ever suppressed."""
    raw_rebuilt = [dict(axis=e["axis"], label=e["label"], params=e["params"],
                        ratio=e.get("ratio"), cube_test=e.get("cube_test"))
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
    "Lean certification). (3) Otherwise UNDECIDED. raw_exceedances_scan is EVERY readable scan "
    "exceedance (raw ratio >= C_PS, cube_test > 0, X/I >= C_PS, or top-level raw_exceedances), "
    "recorded verbatim before filtering and never overwritten by its rebuilt value nor "
    "downgraded. Validity failures (reconstruction, Hermiticity, S positive-definiteness, SCF "
    "convergence, occupations outside [0,1], trace, rebuilt-exchange, rebuilt-I, saved ring "
    "witness 60-digit Decimal check) and precision failures (route1/route2 X spread or "
    "two-grid I spread beyond tolerance) both block the gate; no counterexample is asserted.")


def _tolerances():
    return dict(hermiticity=HERM_TOL, occupation=OCC_TOL, trace=TRACE_TOL,
                rebuild_X=REBUILD_TOL, X_rel=X_REL_TOL, I_spread=I_SPREAD_TOL,
                I_rebuild=I_REBUILD_TOL, ratio_scan=RATIO_SCAN_TOL,
                ring_gate=RING_GATE, ring_hp_decimal=RING_HP_TOL)


def _failed_gate_json(out, global_issues, raw_scan=None, extra=None):
    raw_scan_list = list(raw_scan) if raw_scan else []
    summary = dict(work_package="WP-5D-1", gate="pyscf_dual_route_ring_independent",
                   C_PS=core.C_PS, C_1=core.C_1_REF, tolerances=_tolerances(),
                   verdict="GATE_FAILED", verdict_policy=VERDICT_POLICY,
                   global_issues=list(global_issues), n_scanned=0, n_verified=0,
                   n_invalid=0, n_precision_failures=0,
                   n_raw_exceedances_scan=len(raw_scan_list), n_raw_exceedances_rebuilt=0,
                   raw_exceedances_scan=raw_scan_list, raw_exceedances_rebuilt=[],
                   all_complex_hp_audit=dict(n_checked=0, n_passed=0, n_failed=0,
                                             max_rel_dev=0.0, failures=[]),
                   invalid_states=[], precision_failures=[], report=[])
    if extra:
        summary.update(extra)
    core.dump_json_strict(core.clean_for_json(summary), out)
    print(core.scrub_path(f"verdict=GATE_FAILED  global_issues={len(global_issues)}  "
          f"raw_exceedances_scan={len(raw_scan_list)}"))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scan", default=str(OUT / "scan_results.json"))
    ap.add_argument("--out", default=str(OUT / "verify_gate.json"))
    args = ap.parse_args()

    try:
        scan = core.load_json_strict(args.scan)
    except (ValueError, OSError) as exc:
        _failed_gate_json(args.out, [f"scan JSON load failed: {_sanitize_exc(exc)}"])
        return

    raw_scan = extract_raw_scan_exceedances(scan)
    global_issues = validate_scan(scan)
    rows = scan.get("rows") if isinstance(scan, dict) and isinstance(scan.get("rows"), list) else []
    if not rows:
        _failed_gate_json(args.out, global_issues or ["scan has no rows"],
                          raw_scan=raw_scan, extra=dict(n_scanned=0))
        return

    logs = []

    def log(m):
        m = core.scrub_path(str(m))
        print(m, flush=True)
        logs.append(m)

    hp_audit, hp_issues = audit_all_complex_witnesses(rows)
    global_issues.extend(hp_issues)
    log(f"audited saved 60-digit Decimal witnesses across all {hp_audit['n_checked']} complex rows: "
        f"passed={hp_audit['n_passed']}, failed={hp_audit['n_failed']}, max_rel_dev={hp_audit['max_rel_dev']:.2e}")

    todo, breakdown = build_todo(rows)
    log(f"verifying {len(todo)} states (100% of counted; {breakdown})")
    t0 = time.time()
    report = []
    distinct_fps = set()
    for r in todo:
        try:
            distinct_fps.add(row_fingerprint(r))
        except Exception:   # noqa: BLE001
            pass
        try:
            report.append(verify_one(r, log))
        except Exception as exc:   # noqa: BLE001
            report.append(core.clean_for_json(dict(
                axis=r.get("axis"), label=r.get("label"), params=r.get("params"),
                validity_issues=[f"exception: {_sanitize_exc(exc)}"], precision_issues=[],
                gate_issues=[f"exception: {_sanitize_exc(exc)}"], ratio=None,
                ratio_scan=core._normalize_raw_scalar(r.get("ratio")),
                scan_exceeds_CPS_raw=_scan_raw_exceed(r), rebuilt_exceeds_CPS=False)))
            log(core.scrub_path(f"  {r.get('axis')} {r.get('label')}: EXCEPTION {_sanitize_exc(exc)}"))

    n_distinct = len(distinct_fps)
    if n_distinct < TARGET_DISTINCT:
        global_issues.append(f"verified distinct physical states {n_distinct} < target {TARGET_DISTINCT}")
    if len(report) < len(rows):
        global_issues.append(f"verified {len(report)} < scanned {len(rows)} (not 100% coverage)")
    if n_distinct < len(report):
        global_issues.append(f"verified distinct physical states {n_distinct} < verified rows {len(report)}")

    verdict, raw_scan_out, raw_rebuilt, bad = assemble_verdict(global_issues, report, raw_scan)
    invalid = [e for e in report if e.get("validity_issues")]
    precision = [e for e in report if e.get("precision_issues") and not e.get("validity_issues")]
    max_entry = max((e for e in report if _is_finite_num(e.get("ratio"))),
                    key=lambda e: float(e["ratio"]), default=None)

    summary = dict(
        work_package="WP-5D-1", gate="pyscf_dual_route_ring_independent",
        C_PS=core.C_PS, C_1=core.C_1_REF,
        n_scanned=len(rows), n_verified=len(report),
        n_distinct_verified=n_distinct, target_distinct=TARGET_DISTINCT, coverage=breakdown,
        global_issues=global_issues, all_complex_hp_audit=hp_audit,
        elapsed_s=time.time() - t0, tolerances=_tolerances(),
        grids=dict(a="treutler_L5", b="mura_knowles_L7"),
        verdict=verdict, verdict_policy=VERDICT_POLICY,
        n_invalid=len(invalid), n_precision_failures=len(precision),
        n_raw_exceedances_scan=len(raw_scan_out), n_raw_exceedances_rebuilt=len(raw_rebuilt),
        n_genuinely_complex_verified=sum(1 for e in report if e.get("genuinely_complex")),
        max_verified_ratio=float(max_entry["ratio"]) if max_entry else None,
        max_verified_label=(f"{max_entry['axis']} {max_entry['label']} {max_entry['params']}")
        if max_entry else None,
        raw_exceedances_scan=raw_scan_out, raw_exceedances_rebuilt=raw_rebuilt,
        invalid_states=invalid, precision_failures=precision, report=report)
    core.dump_json_strict(core.clean_for_json(summary), args.out)
    log(f"\nverdict={verdict}  max verified ratio={summary['max_verified_ratio']}  "
        f"({len(raw_scan_out)} raw scan, {len(raw_rebuilt)} raw rebuilt exceedances, "
        f"{len(invalid)} invalid, {len(precision)} precision) in {summary['elapsed_s']:.1f}s")


if __name__ == "__main__":
    main()
