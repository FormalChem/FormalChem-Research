"""Assemble WP-4B-3 summary.json from scan_results.json and verify_gate.json.

A single unified verdict (GATE_FAILED > CANDIDATE_REQUIRES_VERIFICATION >
UNDECIDED) is computed from BOTH the scan and the gate, after bidirectional
schema, coverage, count, failure-field, witness-audit, expected-todo, and
record-correspondence checks.  The human-readable conclusion is generated
strictly from that single verdict and actual numerical comparisons -- no
hardcoded prose that could contradict the status.

Strict RFC 8259 output (no NaN/Infinity, no duplicate keys, no personal paths).
A malformed or incomplete scan/gate JSON yields a clean GATE_FAILED summary
with all readable raw exceedances from whichever input loaded preserved, never
an uncaught exception.
"""
from __future__ import annotations

import argparse
import json
import math
import re
from pathlib import Path

import b3core as core
import verify_gate as vg

OUT = Path(__file__).resolve().parent
ORDER = {"GATE_FAILED": 2, "CANDIDATE_REQUIRES_VERIFICATION": 1, "UNDECIDED": 0}
TARGET_N = {4, 8, 12, 16, 20, 24, 32}
F3_REQUIRED_LR = {2.0, 1.5, 1.2}


def _is_finite_num(v) -> bool:
    if not isinstance(v, (int, float)) or isinstance(v, bool):
        return False
    try:
        return math.isfinite(float(v))
    except OverflowError:
        return False


def _sanitize_exc(exc: Exception) -> str:
    if isinstance(exc, OSError):
        return f"OSError(errno={exc.errno}): {exc.strerror}"
    return re.sub(r"/(?:home|mnt|Users)/[^\n]+", "<path>", str(exc))


def _json_safe(obj):
    if isinstance(obj, float):
        return obj if math.isfinite(obj) else f"<nonfinite_float:{obj}>"
    if isinstance(obj, list):
        return [_json_safe(x) for x in obj]
    if isinstance(obj, dict):
        return {k: _json_safe(v) for k, v in obj.items()}
    return obj


def _pos_overflow_int(v) -> bool:
    return vg._pos_overflow_int(v)


def _pos_overflow_int_str(v) -> bool:
    return vg._pos_overflow_int_str(v)


def _normalize_raw_scalar(v):
    return vg._normalize_raw_scalar(v)


def _scan_raw_exceed(r) -> bool:
    return vg._scan_raw_exceed(r)


def _rebuilt_num_exceed(e) -> bool:
    if not isinstance(e, dict):
        return False
    ratio = e.get("ratio")
    cube = e.get("cube_test")
    hit_r = bool((_is_finite_num(ratio) and (float(ratio) >= core.C_PS or core.exceeds_ps(float(ratio))))
                 or _pos_overflow_int(ratio) or _pos_overflow_int_str(ratio))
    hit_c = bool((_is_finite_num(cube) and float(cube) > 0.0)
                 or _pos_overflow_int(cube) or _pos_overflow_int_str(cube))
    hit_calc = False
    x_val, i_val = e.get("X_analytic"), e.get("I_b")
    if _is_finite_num(x_val) and _is_finite_num(i_val) and float(i_val) > 0.0:
        calc_r = float(x_val) / float(i_val)
        hit_calc = bool(math.isfinite(calc_r) and (calc_r >= core.C_PS or core.exceeds_ps(calc_r)))
    return hit_r or hit_c or hit_calc


def _compact_raw(r) -> dict:
    if not isinstance(r, dict):
        return dict(family=None, label=None, params=None, ratio=None, cube_test=None)
    return dict(
        family=_json_safe(r.get("family")),
        label=_json_safe(r.get("label")),
        params=_json_safe(r.get("params")),
        ratio=_normalize_raw_scalar(r.get("ratio")),
        cube_test=_normalize_raw_scalar(r.get("cube_test")),
    )


def _collect_raw_scan(scan, gate) -> list[dict]:
    out = []
    seen = set()

    def _add(item, force=False):
        if not isinstance(item, dict):
            return
        if not force and not _scan_raw_exceed(item):
            return
        c = _compact_raw(item)
        key = json.dumps(c, sort_keys=True, default=str)
        if key not in seen:
            seen.add(key)
            out.append(c)

    if isinstance(scan, dict):
        if isinstance(scan.get("rows"), list):
            for r in scan["rows"]:
                _add(r, force=False)
        if isinstance(scan.get("raw_exceedances"), list):
            for r in scan["raw_exceedances"]:
                _add(r, force=True)
    if isinstance(gate, dict) and isinstance(gate.get("raw_exceedances_scan"), list):
        for r in gate["raw_exceedances_scan"]:
            _add(r, force=True)
    return out


def _collect_raw_rebuilt(gate) -> list[dict]:
    out = []
    seen = set()

    def _add(item):
        if not isinstance(item, dict):
            return
        c = _compact_raw(item)
        key = json.dumps(c, sort_keys=True, default=str)
        if key not in seen:
            seen.add(key)
            out.append(c)

    if isinstance(gate, dict):
        if isinstance(gate.get("raw_exceedances_rebuilt"), list):
            for r in gate["raw_exceedances_rebuilt"]:
                _add(r)
        if isinstance(gate.get("report"), list):
            for e in gate["report"]:
                if isinstance(e, dict) and (_rebuilt_num_exceed(e) or e.get("rebuilt_exceeds_CPS") is True):
                    _add(e)
    return out


def cross_check(scan, gate, *, check_witnesses: bool = True, expected_top: int = 30) -> list[str]:
    """Bidirectional schema, coverage, count, failure-field, witness-audit,
    expected-todo, and record-correspondence checks."""
    issues = []
    if not isinstance(scan, dict):
        issues.append("scan root is not a JSON object")
    if not isinstance(gate, dict):
        issues.append("gate root is not a JSON object")
    if issues:
        return issues

    # Reuse full scan schema/coverage validation so an old gate can never mask scan corruption
    scan_issues = vg.validate_scan(scan)
    for si in scan_issues:
        issues.append(f"scan validation: {si}")

    rows = scan.get("rows")
    if not isinstance(rows, list) or not rows:
        if not scan_issues:
            issues.append("scan rows missing or empty")
        return issues
    if gate.get("n_scanned") != len(rows):
        issues.append(f"gate n_scanned {gate.get('n_scanned')} != scan rows {len(rows)}")

    # Build lookup over valid scan rows
    by_key = {}
    n_complex_scan = 0
    for idx, r in enumerate(rows):
        if not isinstance(r, dict):
            continue
        fam, lab, par = r.get("family"), r.get("label"), r.get("params")
        if all(isinstance(k, str) and k for k in (fam, lab, par)):
            by_key[(fam, lab, par)] = r
        ri = r.get("ring_invariant")
        if (_is_finite_num(ri) and float(ri) > vg.RING_GATE) or r.get("ring_class") == "genuinely_complex":
            n_complex_scan += 1

    # Gate completeness, failure fields, and coverage
    report = gate.get("report")
    if not isinstance(report, list) or not report:
        issues.append("gate report missing or empty")
        return issues
    if type(gate.get("n_verified")) is not int or gate["n_verified"] != len(report):
        issues.append(f"gate n_verified {gate.get('n_verified')} != len(report) {len(report)}")
    if "global_issues" not in gate or not isinstance(gate["global_issues"], list):
        issues.append(f"gate global_issues missing or invalid type ({type(gate.get('global_issues')).__name__})")
    elif gate["global_issues"]:
        issues.append(f"gate global_issues non-empty ({len(gate['global_issues'])})")
    ni = gate.get("n_invalid")
    if type(ni) is not int or ni != 0:
        issues.append(f"gate n_invalid={ni!r}")
    npf = gate.get("n_precision_failures")
    if type(npf) is not int or npf != 0:
        issues.append(f"gate n_precision_failures={npf!r}")

    # Verify all-complex 60-digit Decimal audit completeness & actual scan witnesses
    hp_audit = gate.get("all_complex_hp_audit")
    if n_complex_scan > 0:
        if not isinstance(hp_audit, dict):
            issues.append("gate missing all_complex_hp_audit for complex scan rows")
        else:
            if type(hp_audit.get("n_checked")) is not int or hp_audit["n_checked"] != n_complex_scan:
                issues.append(
                    f"gate all_complex_hp_audit n_checked={hp_audit.get('n_checked')!r} != scan complex count {n_complex_scan}"
                )
            if type(hp_audit.get("n_passed")) is not int or hp_audit["n_passed"] != n_complex_scan:
                issues.append(
                    f"gate all_complex_hp_audit n_passed={hp_audit.get('n_passed')!r} != scan complex count {n_complex_scan}"
                )
            if "n_failed" not in hp_audit or type(hp_audit["n_failed"]) is not int or hp_audit["n_failed"] != 0:
                issues.append(
                    f"gate all_complex_hp_audit missing/nonzero n_failed={hp_audit.get('n_failed')!r}"
                )
        if check_witnesses and not scan_issues:
            _, hp_issues = vg.audit_all_complex_witnesses(rows)
            for hi in hp_issues:
                issues.append(f"live witness audit: {hi}")

    # Verify every report entry corresponds to scan, has consistent flags/values, and covers expected set
    rep_fams = set()
    rep_f3lr = set()
    seen_rep = set()
    gate_rebuilt_keys = set()
    if isinstance(gate.get("raw_exceedances_rebuilt"), list):
        for r in gate["raw_exceedances_rebuilt"]:
            if isinstance(r, dict) and all(isinstance(r.get(k), str) for k in ("family", "label", "params")):
                gate_rebuilt_keys.add((r["family"], r["label"], r["params"]))

    for idx, e in enumerate(report):
        if not isinstance(e, dict):
            issues.append(f"gate report[{idx}] is not an object")
            continue
        fam, lab, par = e.get("family"), e.get("label"), e.get("params")
        if not all(isinstance(k, str) and k for k in (fam, lab, par)):
            issues.append(f"gate report[{idx}] missing/invalid family/label/params")
            continue
        key = (fam, lab, par)
        if key in seen_rep:
            issues.append(f"duplicate gate report key {key}")
            continue
        seen_rep.add(key)
        for ik in ("validity_issues", "precision_issues", "gate_issues"):
            if not isinstance(e.get(ik), list) or e.get(ik):
                issues.append(f"gate report entry {key} has invalid or unresolved {ik}")
        if not _is_finite_num(e.get("ratio")) or float(e["ratio"]) < 0.0:
            issues.append(f"gate report entry {key} missing/invalid ratio")
        if not _is_finite_num(e.get("cube_test")):
            issues.append(f"gate report entry {key} missing/non-finite cube_test")

        # Independently recompute ratio, X_rel_diff, and I_spread from saved numerators/denominators (P1-2)
        xa, xi, xrd = e.get("X_analytic"), e.get("X_independent"), e.get("X_rel_diff")
        ia, ib, isp = e.get("I_a"), e.get("I_b"), e.get("I_spread")
        if not _is_finite_num(xa) or float(xa) < 0.0:
            issues.append(f"gate report entry {key} missing/invalid X_analytic")
        if not _is_finite_num(xi) or float(xi) < 0.0:
            issues.append(f"gate report entry {key} missing/invalid X_independent")
        if not _is_finite_num(xrd) or float(xrd) < 0.0:
            issues.append(f"gate report entry {key} missing/invalid X_rel_diff")
        if not _is_finite_num(ia) or float(ia) <= 0.0:
            issues.append(f"gate report entry {key} missing/non-positive I_a")
        if not _is_finite_num(ib) or float(ib) <= 0.0:
            issues.append(f"gate report entry {key} missing/non-positive I_b")
        if not _is_finite_num(isp) or float(isp) < 0.0:
            issues.append(f"gate report entry {key} missing/invalid I_spread")
        if _is_finite_num(xa) and _is_finite_num(ib) and float(ib) > 0.0 and _is_finite_num(e.get("ratio")):
            ratio_calc = float(xa) / float(ib)
            if not math.isfinite(ratio_calc) or abs(ratio_calc - float(e["ratio"])) > 1e-9 * max(abs(ratio_calc), 1.0):
                issues.append(
                    f"gate report {key} ratio {float(e['ratio']):.12g} inconsistent with X_analytic/I_b {ratio_calc:.12g}"
                )
        if _is_finite_num(xa) and _is_finite_num(xi) and _is_finite_num(xrd):
            x_rel_calc = abs(float(xi) - float(xa)) / max(abs(float(xa)), 1e-30)
            if abs(x_rel_calc - float(xrd)) > 1e-9 * max(abs(x_rel_calc), 1.0) or x_rel_calc > vg.X_REL_TOL:
                issues.append(
                    f"gate report {key} X_rel_diff inconsistent or above tolerance (saved={xrd}, calc={x_rel_calc:.3e})"
                )
        if _is_finite_num(ia) and float(ia) > 0.0 and _is_finite_num(ib) and float(ib) > 0.0 and _is_finite_num(isp):
            i_spread_calc = abs(float(ia) - float(ib)) / max(min(abs(float(ia)), abs(float(ib))), 1e-30)
            if abs(i_spread_calc - float(isp)) > 1e-9 * max(abs(i_spread_calc), 1.0) or i_spread_calc > vg.I_SPREAD_TOL:
                issues.append(
                    f"gate report {key} I_spread inconsistent or above tolerance (saved={isp}, calc={i_spread_calc:.3e})"
                )

        # Independent recomputation of rebuilt exceedance vs strict boolean flag (P0-2)
        if type(e.get("rebuilt_exceeds_CPS")) is not bool:
            issues.append(f"gate report {key} invalid rebuilt_exceeds_CPS type")
        num_hit = _rebuilt_num_exceed(e)
        flag_hit = bool(e.get("rebuilt_exceeds_CPS") is True)
        if num_hit != flag_hit:
            issues.append(
                f"gate report {key} rebuilt_exceeds_CPS={flag_hit} contradicts numerical ratio/X_analytic/I_b/cube_test"
            )
        if (num_hit or flag_hit) and key not in gate_rebuilt_keys:
            issues.append(f"rebuilt exceedance {key} missing from gate raw_exceedances_rebuilt")

        sr = by_key.get(key)
        if sr is None:
            issues.append(f"gate record {key} absent from scan")
            continue
        es, ss = e.get("ratio_scan"), sr.get("ratio")
        if not _is_finite_num(es) or not _is_finite_num(ss) or abs(float(es) - float(ss)) > 1e-9:
            issues.append(f"gate/scan ratio mismatch for {key} ({es} vs {ss})")
        if ("X_saved" not in e or not _is_finite_num(e["X_saved"]) or not _is_finite_num(sr.get("X"))
                or abs(float(e["X_saved"]) - float(sr["X"])) > 1e-9 * max(abs(float(sr["X"])), 1.0)):
            issues.append(f"gate/scan missing or mismatched X_saved for {key}")
        if ("saved_trace" not in e or not _is_finite_num(e["saved_trace"]) or not _is_finite_num(sr.get("trace_PS"))
                or abs(float(e["saved_trace"]) - float(sr["trace_PS"])) > 1e-9):
            issues.append(f"gate/scan missing or mismatched saved_trace for {key}")

        rep_fams.add(fam)
        if fam == "F3":
            try:
                rep_f3lr.add(round(float(str(par).split("=")[-1]), 6))
            except ValueError:
                pass

    for fam in ("F1", "F2", "F3"):
        if fam not in rep_fams:
            issues.append(f"gate report missing family {fam}")
    missing_rep_lr = {x for x in F3_REQUIRED_LR if round(x, 6) not in rep_f3lr}
    if missing_rep_lr:
        issues.append(f"gate report F3 missing required L/R {sorted(missing_rep_lr)}")

    # Verify expected verification set from build_todo is not truncated (P1-3)
    if not scan_issues:
        expected_todo, _ = vg.build_todo(rows, expected_top)
        expected_keys = {(r["family"], r["label"], r["params"]) for r in expected_todo}
        missing_expected = expected_keys - seen_rep
        if missing_expected:
            issues.append(f"gate report missing {len(missing_expected)} expected verified state(s)")

    # Bidirectional check: every raw scan exceedance must be recorded in gate
    gate_raw_keys = set()
    if isinstance(gate.get("raw_exceedances_scan"), list):
        for r in gate["raw_exceedances_scan"]:
            if isinstance(r, dict) and all(isinstance(r.get(k), str) for k in ("family", "label", "params")):
                gate_raw_keys.add((r["family"], r["label"], r["params"]))
    for key, sr in by_key.items():
        if _scan_raw_exceed(sr) and key not in gate_raw_keys:
            issues.append(f"raw scan exceedance {key} missing from gate raw_exceedances_scan")

    return issues


def unified_verdict(scan, gate, *, check_witnesses: bool = True, expected_top: int = 30):
    """One verdict from scan + gate with strict precedence."""
    issues = cross_check(scan, gate, check_witnesses=check_witnesses, expected_top=expected_top)
    raw_scan = _collect_raw_scan(scan, gate)
    raw_rebuilt = _collect_raw_rebuilt(gate)
    v = gate.get("verdict", "GATE_FAILED") if isinstance(gate, dict) else "GATE_FAILED"
    if not isinstance(v, str) or v not in ORDER:
        issues.append(f"unknown gate verdict {v!r}")
        v = "GATE_FAILED"
    if issues:
        v = "GATE_FAILED"
    elif (raw_scan or raw_rebuilt) and ORDER[v] < ORDER["CANDIDATE_REQUIRES_VERIFICATION"]:
        v = "CANDIDATE_REQUIRES_VERIFICATION"
    return v, issues, raw_scan, raw_rebuilt


def conclusion(verdict, scan, gate, sync_issues, raw_scan, raw_rebuilt):
    """Conclusion generated strictly from the single unified verdict and actual values."""
    if verdict == "GATE_FAILED":
        why = []
        if sync_issues:
            why.append(f"scan/gate validation failed ({len(sync_issues)} issue(s))")
        if isinstance(gate, dict) and gate.get("n_invalid"):
            why.append(f"{gate['n_invalid']} invalid reconstruction(s)")
        if isinstance(gate, dict) and gate.get("n_precision_failures"):
            why.append(f"{gate['n_precision_failures']} precision failure(s)")
        if isinstance(gate, dict) and gate.get("global_issues"):
            why.append("scan coverage/schema validation failed")
        reason = "; ".join(why) if why else "a gate check failed"
        return (f"GATE_FAILED ({reason}). All readable raw floating-point C_PS exceedances "
                f"({len(raw_scan)} scan, {len(raw_rebuilt)} rebuilt) are preserved in "
                f"raw_exceedances_scan/raw_exceedances_rebuilt. No counterexample is asserted.")
    if verdict == "CANDIDATE_REQUIRES_VERIFICATION":
        return (f"{len(raw_scan)} raw scan exceedance(s) and {len(raw_rebuilt)} rebuilt "
                f"exceedance(s) of C_PS were found and flagged CANDIDATE_REQUIRES_VERIFICATION "
                f"pending exact/interval or Lean certification; none is asserted as a counterexample.")
    scan_ratios = [float(r["ratio"]) for r in scan["rows"] if _is_finite_num(r.get("ratio"))]
    gate_ratios = [float(e["ratio"]) for e in gate.get("report", []) if _is_finite_num(e.get("ratio"))]
    top = max(scan_ratios + gate_ratios)
    if top < core.C_1_REF:
        return (f"No state in the three scanned families exceeds C_PS; the maximum ratio found is "
                f"{top:.9f} < C_1 = {core.C_1_REF:.9f} < C_PS = {core.C_PS:.9f}. Every genuinely "
                f"complex (broken time-reversal) state, multi-centre p/d configuration up to N=32, and "
                f"N=8 Lane--Emden post-contact overlap stays strictly below C_1. Verdict UNDECIDED: no "
                f"counterexample and no proof.")
    rel = "equal to C_1" if top == core.C_1_REF else "above C_1"
    return (f"No state in the three scanned families exceeds C_PS; the maximum ratio found is "
            f"{top:.9f} < C_PS = {core.C_PS:.9f} ({rel} = {core.C_1_REF:.9f}). "
            f"Verdict UNDECIDED: no counterexample and no proof.")


def top_rows(rows, k=12):
    finite = [r for r in rows if isinstance(r, dict) and _is_finite_num(r.get("ratio"))
              and _is_finite_num(r.get("trace_PS"))]
    return [dict(family=r.get("family"), label=r.get("label"), params=r.get("params"),
                 N_phys=round(float(r["trace_PS"]), 6), ratio=float(r["ratio"]),
                 margin_to_C1=core.C_1_REF - float(r["ratio"]),
                 margin_to_CPS=core.C_PS - float(r["ratio"]),
                 ring_invariant=(float(r["ring_invariant"]) if _is_finite_num(r.get("ring_invariant")) else 0.0),
                 min_occ=r.get("min_occ"), max_occ=r.get("max_occ"))
            for r in sorted(finite, key=lambda r: -float(r["ratio"]))[:k]]


def _laneemden_convergence(gate):
    out = {}
    if isinstance(gate, dict) and isinstance(gate.get("report"), list):
        for e in gate["report"]:
            if isinstance(e, dict) and e.get("laneemden_convergence"):
                out[e["params"]] = e["laneemden_convergence"]
    return out


def _failed_summary_json(out, issues, raw_scan, raw_rebuilt, msg, gate=None):
    summary = dict(
        work_package="WP-4B-3",
        verdict="GATE_FAILED",
        sync_issues=[_json_safe(x) for x in issues],
        n_raw_exceedances_scan=len(raw_scan),
        n_raw_exceedances_rebuilt=len(raw_rebuilt),
        raw_exceedances_scan=_json_safe(raw_scan),
        raw_exceedances_rebuilt=_json_safe(raw_rebuilt),
        gate_verdict=_json_safe(gate.get("verdict")) if isinstance(gate, dict) else None,
        conclusion=msg,
    )
    core.dump_json_strict(summary, out)
    print(f"wrote {out}: unified verdict=GATE_FAILED ({len(issues)} issue(s))")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scan", default=str(OUT / "scan_results.json"))
    ap.add_argument("--gate", default=str(OUT / "verify_gate.json"))
    ap.add_argument("--out", default=str(OUT / "summary.json"))
    args = ap.parse_args()

    # Load scan and gate INDEPENDENTLY so failure in one never wipes readable
    # raw exceedances from the other (P1-1).
    load_issues = []
    scan = None
    gate = None
    try:
        scan = core.load_json_strict(args.scan)
    except (ValueError, OSError) as exc:
        load_issues.append(f"scan JSON load failed: {_sanitize_exc(exc)}")
    try:
        gate = core.load_json_strict(args.gate)
    except (ValueError, OSError) as exc:
        load_issues.append(f"gate JSON load failed: {_sanitize_exc(exc)}")

    if load_issues:
        raw_scan = _collect_raw_scan(scan, gate)
        raw_rebuilt = _collect_raw_rebuilt(gate)
        msg = conclusion("GATE_FAILED", scan, gate, load_issues, raw_scan, raw_rebuilt)
        _failed_summary_json(args.out, load_issues, raw_scan, raw_rebuilt, msg, gate=gate)
        return

    verdict, sync_issues, raw_scan, raw_rebuilt = unified_verdict(scan, gate)
    if verdict == "GATE_FAILED":
        msg = conclusion(verdict, scan, gate, sync_issues, raw_scan, raw_rebuilt)
        _failed_summary_json(args.out, sync_issues, raw_scan, raw_rebuilt, msg, gate=gate)
        return

    rows = scan["rows"]
    by_family = {}
    for fam in ("F1", "F2", "F3"):
        fr = [r for r in rows if r["family"] == fam and _is_finite_num(r.get("ratio"))]
        if not fr:
            continue
        best = max(fr, key=lambda r: float(r["ratio"]))
        by_family[fam] = dict(
            n_states=len(fr), max_ratio=float(best["ratio"]),
            max_ratio_label=f"{best['label']} {best['params']}",
            max_ring_invariant=max(
                (float(r["ring_invariant"]) for r in fr if _is_finite_num(r.get("ring_invariant"))),
                default=0.0,
            ),
            n_genuinely_complex=sum(1 for r in fr if _is_finite_num(r.get("ring_invariant"))
                                    and float(r["ring_invariant"]) > 1e-6),
            n_exceed_C1=sum(1 for r in fr if r.get("exceeds_C1")),
            n_exceed_CPS_raw=sum(1 for r in fr if _scan_raw_exceed(r)))

    le = sorted([r for r in rows if r["family"] == "F3"],
                key=lambda r: -float(str(r["params"]).split("=")[-1]))
    le_curve = [dict(LR=float(str(r["params"]).split("=")[-1]), ratio=float(r["ratio"]),
                     margin_to_C1=core.C_1_REF - float(r["ratio"]),
                     N_phys=round(float(r["trace_PS"]), 6))
                for r in le]

    complexers = sorted([r for r in rows if _is_finite_num(r.get("ring_invariant"))
                         and float(r["ring_invariant"]) > 1e-6],
                        key=lambda r: -float(r["ring_invariant"]))
    below_1e12 = [r for r in rows if _is_finite_num(r.get("ring_invariant"))
                  and float(r["ring_invariant"]) <= 1e-12]
    no_ring = [r for r in rows if r.get("ring_class") == "no_nonzero_ring_on_probe_grid"]

    n_total = len(rows)
    n_distinct = scan.get("n_distinct_states")
    n_dup = scan.get("n_duplicate_records")
    n_coin = scan.get("n_pcomplex_proj_coincide_Sinv")
    record_accounting = (
        f"{n_total} scanned records ({n_distinct} distinct physical states; {n_coin} full-rank "
        f"complex p projections coincide with S^{{-1}})" if None not in (n_distinct, n_coin)
        else f"{n_total} scanned records")

    tols = gate.get("tolerances") if isinstance(gate.get("tolerances"), dict) else {}
    top_list = top_rows(rows, 15)

    summary = dict(
        work_package="WP-4B-3",
        title="Targeted counterexample scan for the 3D single-spin Perdew--Sun exchange bound",
        object="X/I <= C_PS with X = (1/2) int int |gamma|^2/|x-y|, I = int rho^{4/3}, 0 <= gamma <= 1",
        constants=dict(C_Dirac=core.C_DIRAC, C_1=core.C_1_REF, C_PS=core.C_PS,
                       cube_test="32*pi*1000^3*r^3 - 81*1174^3 (60-digit decimal; > 0 <=> r > C_PS)"),
        families=dict(
            F1="genuinely complex 3D vortex orbitals (x+-iy)^m, m=1,2,3, toroidal and multi-centre",
            F2="multi-centre p,d Cartesian Gaussians, N in {4,8,12,16,20,24,32}, projections and contractions",
            F3="N=8 Lane--Emden post-contact overlap (Gaussian-fitted droplets, Loewdin-orthonormalised)"),
        n_states=n_total,
        n_distinct_states=n_distinct,
        n_duplicate_records=n_dup,
        n_pcomplex_proj_coincide_Sinv=n_coin,
        record_accounting=record_accounting,
        n_construction_failures=scan.get("n_construction_failures", 0),
        per_family=by_family,
        top_overall=top_list,
        lane_emden_curve=le_curve,
        lane_emden_convergence=_laneemden_convergence(gate),
        complex_check=dict(
            ring_gate=1e-6,
            method="gauge-invariant real-space ring |Im(g_xy g_yz g_zx)|/|g_xy g_yz g_zx| on the "
                   "reconstructed 1-RDM kernel gamma(x,y)=sum_i phi_i(x) n_i phi_i(y)^*, with 60-digit "
                   "Decimal re-check directly at the saved spatial witnesses for ALL genuinely complex rows",
            n_genuinely_complex=len(complexers),
            n_no_ring_on_probe_grid=len(no_ring),
            n_probe_grid_lt_1e_12=len(below_1e12),
            all_complex_hp_audit=gate.get("all_complex_hp_audit"),
            top_complex=[dict(family=r["family"], label=r["label"], params=r["params"],
                              ring_invariant=(float(r["ring_invariant"]) if _is_finite_num(r.get("ring_invariant")) else 0.0),
                              ring_witness=r.get("ring_witness"), ratio=float(r["ratio"]))
                         for r in complexers[:8]],
            note=("A rank-1 (single-orbital) state has a real-space ring product by construction "
                  "(its normalised invariant is ~0, 'no_nonzero_ring_on_probe_grid'); a nonzero "
                  "invariant requires rank >= 2 with broken time-reversal symmetry.")),
        independent_checks=dict(
            X_route="analytic Cartesian-Gaussian ERI (McMurchie--Davidson) vs erf (pure s), "
                    "axisymmetric Fourier (coaxial chains) or Fourier-space Coulomb (general)",
            I_route="exact axisymmetric reduction at two orders (coaxial chains) or two independent "
                    "Becke fuzzy-Voronoi partitions (power 8 vs 13)",
            cube_test="exact 60-digit decimal",
            X_rel_tol=tols.get("X_rel"), I_spread_tol=tols.get("I_spread")),
        verification=dict(
            n_scanned=gate.get("n_scanned"), n_verified=gate.get("n_verified"),
            gate_verdict=gate.get("verdict"), sync_issues=sync_issues,
            n_invalid=gate.get("n_invalid"), n_precision_failures=gate.get("n_precision_failures"),
            n_raw_exceedances_scan=len(raw_scan),
            n_raw_exceedances_rebuilt=len(raw_rebuilt),
            raw_exceedances_scan=raw_scan,
            raw_exceedances_rebuilt=raw_rebuilt,
            max_verified_ratio=gate.get("max_verified_ratio"),
            max_verified_label=gate.get("max_verified_label"),
            verdict_policy=gate.get("verdict_policy")),
        verdict=verdict,
        conclusion=conclusion(verdict, scan, gate, sync_issues, raw_scan, raw_rebuilt),
    )
    core.dump_json_strict(summary, args.out)
    top_str = f"{top_list[0]['ratio']:.9f}" if top_list else "n/a"
    print(f"wrote {args.out}: unified verdict={verdict} max ratio over all families={top_str}")


if __name__ == "__main__":
    main()
