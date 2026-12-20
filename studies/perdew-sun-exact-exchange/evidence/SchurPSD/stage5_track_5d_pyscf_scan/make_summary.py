"""Assemble WP-5D-1 summary.json from scan_results.json and verify_gate.json.

A single unified verdict (GATE_FAILED > CANDIDATE_REQUIRES_VERIFICATION >
UNDECIDED) is computed from BOTH inputs after bidirectional schema, coverage,
count, failure-field, witness-audit, expected-todo and record-correspondence
checks, with X / X_rel_diff / I_spread independently recomputed from the saved
numerators and denominators.  The human-readable conclusion is generated
strictly from that single verdict and actual numerical comparisons.

Strict RFC 8259 output (no NaN/Infinity, no duplicate keys, no personal paths).
A malformed or incomplete scan/gate JSON yields a clean GATE_FAILED summary with
all readable raw exceedances from whichever input loaded preserved, never an
uncaught exception.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import numpy as np

import ps_core as core
import verify_gate as vg

OUT = Path(__file__).resolve().parent
ORDER = {"GATE_FAILED": 2, "CANDIDATE_REQUIRES_VERIFICATION": 1, "UNDECIDED": 0}


def _is_finite_num(v):
    return core._is_finite_num(v)


def _json_safe(obj):
    return core._json_safe(obj)


def _scan_raw_exceed(r):
    return vg._scan_raw_exceed(r)


def _report_ratio_scan_exceeds(e) -> bool:
    if not isinstance(e, dict):
        return False
    rs = e.get("ratio_scan")
    return bool(
        (_is_finite_num(rs) and (float(rs) >= core.C_PS or core.exceeds_ps(float(rs))))
        or vg._pos_overflow_int(rs) or vg._pos_overflow_int_str(rs)
        or core._pos_nonfinite_float_sentinel(rs)
    )


def _rebuilt_num_exceed(e) -> bool:
    if not isinstance(e, dict):
        return False
    ratio, cube = e.get("ratio"), e.get("cube_test")
    hit_r = bool((_is_finite_num(ratio) and (float(ratio) >= core.C_PS or core.exceeds_ps(float(ratio))))
                 or vg._pos_overflow_int(ratio) or vg._pos_overflow_int_str(ratio)
                 or core._pos_nonfinite_float_sentinel(ratio))
    hit_c = bool((_is_finite_num(cube) and float(cube) > 0.0)
                 or vg._pos_overflow_int(cube) or vg._pos_overflow_int_str(cube)
                 or core._pos_nonfinite_float_sentinel(cube))
    hit_calc = core._ratio_pair_exceeds_ps(e.get("X_route1"), e.get("I_b"))
    return hit_r or hit_c or hit_calc


def _compact_raw(r) -> dict:
    if not isinstance(r, dict):
        return dict(axis=None, label=None, params=None, ratio=None, cube_test=None)
    out = dict(axis=core._json_safe(r.get("axis")), label=core._json_safe(r.get("label")),
               params=core._json_safe(r.get("params")),
               ratio=core._normalize_raw_scalar(r.get("ratio")),
               cube_test=core._normalize_raw_scalar(r.get("cube_test")))
    if "X" in r:
        out["X"] = core._normalize_raw_scalar(r.get("X"))
    if "I" in r:
        out["I"] = core._normalize_raw_scalar(r.get("I"))
    return out


def _recovered_from_report(e) -> dict:
    """Build a raw-scan exceedance record from a gate report entry's saved
    ratio_scan (recovers a readable exceedance even if the scan is missing)."""
    return dict(axis=core._json_safe(e.get("axis")),
                label=core._json_safe(e.get("label")),
                params=core._json_safe(e.get("params")),
                ratio=core._normalize_raw_scalar(e.get("ratio_scan")),
                cube_test=None)


def _state_id_key(axis, label, params) -> str:
    return json.dumps([axis, label, params], sort_keys=True, default=str)


def _collect_raw_scan(scan, gate) -> list:
    """All readable raw scan exceedances, MERGED by raw (unsanitized)
    (state key, normalized ratio) so unhashable identifiers never crash,
    distinct raw paths do not collapse before output scrubbing, and
    complementary fields (e.g. cube_test) combine cleanly.  Also recovers
    exceedances from gate report ratio_scan when scan is missing/incomplete."""
    bucket = {}
    scrubbed_to_keys = {}
    seen_state_ids = set()

    def _put(raw_axis, raw_label, raw_params, comp, *, from_gate=False):
        sk = vg._merge_key(comp)
        if from_gate and sk in scrubbed_to_keys:
            # Already collected from scan (possibly with distinct raw paths);
            # backfill complementary non-null fields, or preserve if any of
            # ratio/cube_test/X/I conflicts with every existing record.
            matched_compat = False
            for existing_rk in scrubbed_to_keys[sk]:
                cur = bucket[existing_rk]
                if any(cur.get(f) is not None and comp.get(f) is not None and cur.get(f) != comp.get(f)
                       for f in ("ratio", "cube_test", "X", "I")):
                    continue
                matched_compat = True
                for fld in ("ratio", "cube_test", "X", "I"):
                    if cur.get(fld) is None and comp.get(fld) is not None:
                        cur[fld] = comp[fld]
            if matched_compat:
                return
        rk = vg._raw_merge_key(raw_axis, raw_label, raw_params, comp.get("ratio"))
        before = set(bucket.keys())
        vg._merge_into(bucket, comp, raw_key=rk)
        for added_k in (set(bucket.keys()) - before) | ({rk} if rk in bucket else set()):
            scrubbed_to_keys.setdefault(sk, set()).add(added_k)
        seen_state_ids.add(_state_id_key(raw_axis, raw_label, raw_params))
        seen_state_ids.add(_state_id_key(comp.get("axis"), comp.get("label"), comp.get("params")))

    def _add(item, force=False, *, from_gate=False):
        if not isinstance(item, dict):
            return
        if not force and not _scan_raw_exceed(item):
            return
        comp = _compact_raw(item)
        _put(item.get("axis"), item.get("label"), item.get("params"), comp, from_gate=from_gate)

    if isinstance(scan, dict):
        if isinstance(scan.get("rows"), list):
            for r in scan["rows"]:
                _add(r, force=False, from_gate=False)
        if isinstance(scan.get("raw_exceedances"), list):
            for r in scan["raw_exceedances"]:
                _add(r, force=True, from_gate=False)
        if isinstance(scan.get("rows"), list) and bucket:
            existing_rks = set(bucket.keys())
            for r in scan["rows"]:
                if not isinstance(r, dict):
                    continue
                comp = _compact_raw(r)
                rk = vg._raw_merge_key(r.get("axis"), r.get("label"), r.get("params"), comp.get("ratio"))
                if rk in existing_rks:
                    _put(r.get("axis"), r.get("label"), r.get("params"), comp, from_gate=False)
    if isinstance(gate, dict):
        if isinstance(gate.get("raw_exceedances_scan"), list):
            for r in gate["raw_exceedances_scan"]:
                _add(r, force=True, from_gate=True)
        if isinstance(gate.get("report"), list):
            for e in gate["report"]:
                if not isinstance(e, dict):
                    continue
                hit_val = _report_ratio_scan_exceeds(e)
                hit_flag = e.get("scan_exceeds_CPS_raw") is True
                if hit_val or hit_flag:
                    rec = _recovered_from_report(e)
                    if rec["ratio"] is not None:
                        _put(e.get("axis"), e.get("label"), e.get("params"), rec, from_gate=True)
                    elif hit_flag:
                        sid_raw = _state_id_key(e.get("axis"), e.get("label"), e.get("params"))
                        sid_sc = _state_id_key(rec.get("axis"), rec.get("label"), rec.get("params"))
                        if sid_raw not in seen_state_ids and sid_sc not in seen_state_ids:
                            _put(e.get("axis"), e.get("label"), e.get("params"), rec, from_gate=True)
    return list(bucket.values())


def _collect_raw_rebuilt(gate) -> list:
    bucket = {}

    def _add(item):
        if isinstance(item, dict):
            comp = _compact_raw(item)
            rk = vg._raw_merge_key(item.get("axis"), item.get("label"), item.get("params"), comp.get("ratio"))
            vg._merge_into(bucket, comp, raw_key=rk)

    if isinstance(gate, dict):
        if isinstance(gate.get("raw_exceedances_rebuilt"), list):
            for r in gate["raw_exceedances_rebuilt"]:
                _add(r)
        if isinstance(gate.get("report"), list):
            for e in gate["report"]:
                if isinstance(e, dict) and (_rebuilt_num_exceed(e) or e.get("rebuilt_exceeds_CPS") is True):
                    _add(e)
    return list(bucket.values())


def cross_check(scan, gate, *, expected_top: int = 40) -> list:
    """Bidirectional schema, coverage, count, failure-field, witness-audit,
    expected-todo and record-correspondence checks."""
    issues = []
    if not isinstance(scan, dict):
        issues.append("scan root is not a JSON object")
    if not isinstance(gate, dict):
        issues.append("gate root is not a JSON object")
    if issues:
        return issues

    for si in vg.validate_scan(scan):
        issues.append(f"scan validation: {si}")
    scan_ok = not any(s.startswith("scan validation") for s in issues)
    rows = scan.get("rows")
    if not isinstance(rows, list) or not rows:
        issues.append("scan rows missing or empty")
        return issues
    if gate.get("n_scanned") != len(rows):
        issues.append(f"gate n_scanned {gate.get('n_scanned')} != scan rows {len(rows)}")

    by_key, n_complex_scan = {}, 0
    for r in rows:
        if not isinstance(r, dict):
            continue
        k = (r.get("axis"), r.get("label"), r.get("params"))
        if all(isinstance(x, str) and x for x in k):
            by_key[k] = r
        ri = r.get("ring_invariant")
        if (_is_finite_num(ri) and float(ri) > vg.RING_GATE) or r.get("genuinely_complex") is True:
            n_complex_scan += 1

    report = gate.get("report")
    if not isinstance(report, list) or not report:
        issues.append("gate report missing or empty")
        return issues
    if type(gate.get("n_verified")) is not int or gate["n_verified"] != len(report):
        issues.append(f"gate n_verified {gate.get('n_verified')} != len(report) {len(report)}")
    if not isinstance(gate.get("global_issues"), list):
        issues.append("gate global_issues missing/invalid type")
    elif gate["global_issues"]:
        issues.append(f"gate global_issues non-empty ({len(gate['global_issues'])})")
    for fld in ("n_invalid", "n_precision_failures"):
        if type(gate.get(fld)) is not int or gate.get(fld) != 0:
            issues.append(f"gate {fld}={gate.get(fld)!r}")

    hp = gate.get("all_complex_hp_audit")
    if n_complex_scan > 0:
        if not isinstance(hp, dict):
            issues.append("gate missing all_complex_hp_audit for complex scan rows")
        else:
            if hp.get("n_checked") != n_complex_scan:
                issues.append(f"hp_audit n_checked={hp.get('n_checked')!r} != scan complex {n_complex_scan}")
            if hp.get("n_passed") != n_complex_scan:
                issues.append(f"hp_audit n_passed={hp.get('n_passed')!r} != scan complex {n_complex_scan}")
            if hp.get("n_failed") != 0:
                issues.append(f"hp_audit n_failed={hp.get('n_failed')!r}")

    # calibration must be present and fully passing (P1-4)
    cal = scan.get("calibration")
    if not isinstance(cal, dict) or cal.get("all_pass") is not True:
        issues.append("scan calibration missing or not fully passing")
    elif not all(isinstance(cal.get(s), dict) and cal[s].get("passed") is True
                 for s in ("gaussian_primitive", "hydrogen_1s_slater")):
        issues.append("scan calibration sub-check(s) missing or not passed")

    # INDEPENDENT distinct count by canonical fingerprint; enforce 100% verified
    # == distinct counted (P1-1, P1-3), so renamed copies and unverified states
    # cannot pass the >= 200 gate.
    if scan_ok:
        fps = set()
        for r in rows:
            if isinstance(r, dict):
                try:
                    fps.add(vg.row_fingerprint(r))
                except Exception:   # noqa: BLE001
                    issues.append("summary could not fingerprint a scan row")
        n_distinct = len(fps)
        if n_distinct < vg.TARGET_DISTINCT:
            issues.append(f"independent distinct physical states {n_distinct} < target {vg.TARGET_DISTINCT}")
        if type(gate.get("n_verified")) is int and (gate["n_verified"] != len(rows) or gate["n_verified"] != n_distinct):
            issues.append(f"gate verified {gate.get('n_verified')} != distinct {n_distinct} / scanned {len(rows)} (not 100%)")
        gnd = gate.get("n_distinct_verified")
        if type(gnd) is not int or gnd != n_distinct:
            issues.append(f"gate n_distinct_verified={gnd!r} != independent distinct {n_distinct}")

        # live 60-digit Decimal witness audit so a stale gate cannot mask a
        # tampered complex witness (P1-3)
        live_hp, live_issues = vg.audit_all_complex_witnesses(rows)
        for hi in live_issues:
            issues.append(f"live witness audit: {hi}")
        if isinstance(hp, dict) and live_hp.get("n_checked") != hp.get("n_checked"):
            issues.append(f"live witness audit n_checked {live_hp.get('n_checked')} "
                          f"!= gate {hp.get('n_checked')}")

    rep_axes, seen_rep = set(), set()
    gate_rebuilt_keys = set()
    if isinstance(gate.get("raw_exceedances_rebuilt"), list):
        for r in gate["raw_exceedances_rebuilt"]:
            if isinstance(r, dict) and all(isinstance(r.get(k), str) for k in ("axis", "label", "params")):
                gate_rebuilt_keys.add((r["axis"], r["label"], r["params"]))

    for idx, e in enumerate(report):
        if not isinstance(e, dict):
            issues.append(f"gate report[{idx}] is not an object")
            continue
        k = (e.get("axis"), e.get("label"), e.get("params"))
        if not all(isinstance(x, str) and x for x in k):
            issues.append(f"gate report[{idx}] missing/invalid axis/label/params")
            continue
        if k in seen_rep:
            issues.append(f"duplicate gate report key {k}")
            continue
        seen_rep.add(k)
        for ik in ("validity_issues", "precision_issues", "gate_issues"):
            if not isinstance(e.get(ik), list) or e.get(ik):
                issues.append(f"gate report entry {k} has invalid or unresolved {ik}")
        if not _is_finite_num(e.get("ratio")) or float(e["ratio"]) < 0.0:
            issues.append(f"gate report entry {k} missing/invalid ratio")
        if not _is_finite_num(e.get("cube_test")):
            issues.append(f"gate report entry {k} missing/non-finite cube_test")

        # independent recomputation of ratio, X_rel_diff, I_spread
        x1, x2, xrd = e.get("X_route1"), e.get("X_route2"), e.get("X_rel_diff")
        ia, ib, isp = e.get("I_treutler_L5"), e.get("I_mura_knowles_L7"), e.get("I_spread")
        for nm, val, pos in (("X_route1", x1, True), ("X_route2", x2, True),
                             ("X_rel_diff", xrd, False), ("I_treutler_L5", ia, True),
                             ("I_mura_knowles_L7", ib, True), ("I_spread", isp, False)):
            if not _is_finite_num(val) or (pos and float(val) <= 0.0) or (not pos and float(val) < 0.0):
                issues.append(f"gate report entry {k} missing/invalid {nm}")
        if _is_finite_num(x1) and _is_finite_num(ib) and float(ib) > 0.0 and _is_finite_num(e.get("ratio")):
            rc = float(x1) / float(ib)
            if abs(rc - float(e["ratio"])) > 1e-9 * max(abs(rc), 1.0):
                issues.append(f"gate report {k} ratio inconsistent with X_route1/I_b")
        if _is_finite_num(x1) and _is_finite_num(x2) and _is_finite_num(xrd):
            xc = abs(float(x1) - float(x2)) / max(abs(float(x1)), 1e-30)
            if abs(xc - float(xrd)) > 1e-9 * max(abs(xc), 1.0) or xc > vg.X_REL_TOL:
                issues.append(f"gate report {k} X_rel_diff inconsistent or above tol (saved={xrd}, calc={xc:.2e})")
        if _is_finite_num(ia) and _is_finite_num(ib) and float(ib) > 0.0 and _is_finite_num(isp):
            ic = abs(float(ia) - float(ib)) / max(abs(float(ib)), 1e-30)
            if abs(ic - float(isp)) > 1e-7 * max(abs(ic), 1.0) or ic > vg.I_SPREAD_TOL:
                issues.append(f"gate report {k} I_spread inconsistent or above tol (saved={isp}, calc={ic:.2e})")
        # I_b present, finite, positive, == I_mura_knowles_L7, and ratio-consistent (P1-5)
        ibb = e.get("I_b")
        if not _is_finite_num(ibb) or float(ibb) <= 0.0:
            issues.append(f"gate report {k} missing/non-positive I_b")
        else:
            if _is_finite_num(ib) and abs(float(ibb) - float(ib)) > 1e-9 * max(abs(float(ib)), 1.0):
                issues.append(f"gate report {k} I_b {ibb} != I_mura_knowles_L7 {ib}")
            if _is_finite_num(x1) and _is_finite_num(e.get("ratio")):
                rcb = float(x1) / float(ibb)
                if abs(rcb - float(e["ratio"])) > 1e-9 * max(abs(float(e["ratio"])), 1.0):
                    issues.append(f"gate report {k} ratio inconsistent with X_route1/I_b")

        if type(e.get("rebuilt_exceeds_CPS")) is not bool:
            issues.append(f"gate report {k} invalid rebuilt_exceeds_CPS type")
        num_hit = _rebuilt_num_exceed(e)
        flag_hit = bool(e.get("rebuilt_exceeds_CPS") is True)
        if num_hit != flag_hit:
            issues.append(f"gate report {k} rebuilt_exceeds_CPS={flag_hit} contradicts numerics")
        if (num_hit or flag_hit) and k not in gate_rebuilt_keys:
            issues.append(f"rebuilt exceedance {k} missing from gate raw_exceedances_rebuilt")

        sr = by_key.get(k)
        if sr is None:
            issues.append(f"gate record {k} absent from scan")
            continue
        # Per-row physical & cross-file state binding (P1-3): independently
        # rebuild (mol, S, C, occ, P) from the scan row; verify S > 0,
        # S-orthonormality C^H S C == I, generalised occupations in [0,1],
        # physical trace tr(P S) against saved N_sigma, target_N_sigma, and
        # mol.nelec[ch] (or sum(occ) for constructed_complex_1rdm), canonical
        # state_fingerprint, and gate-reported occupations & ring_hp fields.
        try:
            C_sr, occ_sr = vg._rebuild_C_occ(sr)
            if not np.all(np.isfinite(C_sr)) or not np.all(np.isfinite(occ_sr)):
                issues.append(f"scan row {k} has non-finite orbital coefficients or occupations")
            else:
                if float(occ_sr.min()) < -vg.OCC_TOL or float(occ_sr.max()) > 1.0 + vg.OCC_TOL:
                    issues.append(
                        f"scan row {k} occupations out of [0,1] "
                        f"([{float(occ_sr.min()):.3e},{float(occ_sr.max()):.3e}])"
                    )
                if C_sr.shape != (sr.get("nao"), sr.get("nocc")):
                    issues.append(f"scan row {k} orb_coeff shape {C_sr.shape} != ({sr.get('nao')},{sr.get('nocc')})")
                mol_sr = vg._rebuild_mol(sr)
                S_sr = mol_sr.intor("int1e_ovlp")
                evS_sr = np.linalg.eigvalsh(S_sr)
                if float(evS_sr.min()) <= 0.0:
                    issues.append(f"scan row {k} overlap not positive definite ({float(evS_sr.min()):.3e})")
                else:
                    orth_sr = float(np.max(np.abs(C_sr.conj().T @ S_sr @ C_sr - np.eye(C_sr.shape[1]))))
                    if orth_sr > 1e-6:
                        issues.append(f"scan row {k} natural orbitals not S-orthonormal ({orth_sr:.2e})")
                    P_sr = (C_sr * occ_sr) @ C_sr.conj().T
                    herm_P_sr = float(np.max(np.abs(P_sr - P_sr.conj().T)))
                    if herm_P_sr > vg.HERM_TOL:
                        issues.append(f"scan row {k} rebuilt P not Hermitian ({herm_P_sr:.2e})")
                    # Cross-check gate's reported structural diagnostics against live rebuilt values
                    g_orth = e.get("orthonormality")
                    if not _is_finite_num(g_orth) or float(g_orth) < 0.0 or float(g_orth) > 1e-6 or abs(float(g_orth) - orth_sr) > 1e-6:
                        issues.append(f"gate report {k} orthonormality invalid/mismatched ({g_orth!r} vs {orth_sr:.2e})")
                    g_herm = e.get("hermiticity_P")
                    if not _is_finite_num(g_herm) or float(g_herm) < 0.0 or float(g_herm) > vg.HERM_TOL or abs(float(g_herm) - herm_P_sr) > 1e-8:
                        issues.append(f"gate report {k} hermiticity_P invalid/mismatched ({g_herm!r} vs {herm_P_sr:.2e})")
                    g_evS = e.get("overlap_min_eig")
                    if not _is_finite_num(g_evS) or float(g_evS) <= 0.0 or abs(float(g_evS) - float(evS_sr.min())) > 1e-6 * max(abs(float(evS_sr.min())), 1.0):
                        issues.append(f"gate report {k} overlap_min_eig invalid/mismatched ({g_evS!r} vs {float(evS_sr.min()):.3e})")
                    Sh_sr = core.mat_pow(S_sr, 0.5)
                    occ_eig = np.linalg.eigvalsh(Sh_sr @ P_sr @ Sh_sr).real
                    if float(occ_eig.min()) < -vg.OCC_TOL or float(occ_eig.max()) > 1.0 + vg.OCC_TOL:
                        issues.append(
                            f"scan row {k} generalised occupations out of [0,1] "
                            f"([{float(occ_eig.min()):.3e},{float(occ_eig.max()):.3e}])"
                        )
                    g_occs = e.get("occupations")
                    if (not isinstance(g_occs, list) or len(g_occs) != 2
                            or not all(_is_finite_num(x) for x in g_occs)):
                        issues.append(f"gate report {k} missing/invalid occupations pair")
                    else:
                        go_min, go_max = float(g_occs[0]), float(g_occs[1])
                        if go_min < -vg.OCC_TOL or go_max > 1.0 + vg.OCC_TOL:
                            issues.append(f"gate report {k} occupations out of [0,1] ([{go_min:.3e},{go_max:.3e}])")
                        if (abs(go_min - float(occ_eig.min())) > 1e-5
                                or abs(go_max - float(occ_eig.max())) > 1e-5):
                            issues.append(
                                f"gate report {k} occupations [{go_min:.6g},{go_max:.6g}] "
                                f"contradict rebuilt [{float(occ_eig.min()):.6g},{float(occ_eig.max()):.6g}]"
                            )
                    N_phys_sr = float(np.real(np.einsum("ij,ji->", P_sr, S_sr)))
                    if _is_finite_num(sr.get("N_sigma")) and abs(N_phys_sr - float(sr["N_sigma"])) > vg.TRACE_TOL:
                        issues.append(f"scan row {k} tr(PS)={N_phys_sr:.9f} != saved N_sigma={float(sr['N_sigma']):.9f}")
                    if not _is_finite_num(e.get("N_phys")) or abs(N_phys_sr - float(e["N_phys"])) > vg.TRACE_TOL:
                        issues.append(f"gate/scan N_phys mismatch for {k}")
                    s_tn_val = sr.get("target_N_sigma")
                    if _is_finite_num(s_tn_val) and abs(N_phys_sr - float(s_tn_val)) > vg.TRACE_TOL:
                        issues.append(f"scan row {k} tr(PS)={N_phys_sr:.9f} != target_N_sigma={float(s_tn_val):.9f}")
                    if sr.get("state_origin") == "molecular_scf_channel":
                        ch = sr.get("spin_channel")
                        if ch in ("a", "b"):
                            exp_N = float(mol_sr.nelec[0] if ch == "a" else mol_sr.nelec[1])
                            if _is_finite_num(s_tn_val) and abs(float(s_tn_val) - exp_N) > 1e-9:
                                issues.append(f"scan row {k} target_N_sigma={s_tn_val} != mol.nelec[{ch}]={exp_N}")
                            if abs(N_phys_sr - exp_N) > vg.TRACE_TOL:
                                issues.append(f"scan row {k} tr(PS)={N_phys_sr:.9f} != mol.nelec[{ch}]={exp_N}")
                    elif sr.get("state_origin") == "constructed_complex_1rdm":
                        occ_sum = float(np.sum(occ_sr))
                        if _is_finite_num(s_tn_val) and abs(occ_sum - float(s_tn_val)) > vg.TRACE_TOL:
                            issues.append(f"scan row {k} constructed sum(occ)={occ_sum:.9f} != target_N_sigma={float(s_tn_val):.9f}")
                sr_fp = core.state_fingerprint(
                    sr.get("atom"), sr.get("basis"), sr.get("charge"),
                    sr.get("spin"), C_sr, occ_sr, cart=vg._strict_cart(sr)
                )
                g_fp = e.get("state_fingerprint")
                if not isinstance(g_fp, str) or g_fp != sr_fp:
                    issues.append(f"gate/scan state_fingerprint mismatch for {k}")
        except Exception as exc:   # noqa: BLE001
            issues.append(f"scan row {k} state-binding check failed: {vg._sanitize_exc(exc)}")
        g_tn, s_tn = e.get("target_N_sigma"), sr.get("target_N_sigma")
        if (not _is_finite_num(g_tn) or not _is_finite_num(s_tn)
                or abs(float(g_tn) - float(s_tn)) > 1e-9):
            issues.append(f"gate/scan target_N_sigma mismatch for {k}")
        if e.get("state_origin") != sr.get("state_origin"):
            issues.append(f"gate/scan state_origin mismatch for {k}")

        es, ss = e.get("ratio_scan"), sr.get("ratio")
        if not _is_finite_num(es) or not _is_finite_num(ss) or abs(float(es) - float(ss)) > 1e-9:
            issues.append(f"gate/scan ratio mismatch for {k}")
        if ("X_saved" not in e or not _is_finite_num(e["X_saved"]) or not _is_finite_num(sr.get("X"))
                or abs(float(e["X_saved"]) - float(sr["X"])) > 1e-9 * max(abs(float(sr["X"])), 1.0)):
            issues.append(f"gate/scan missing or mismatched X_saved for {k}")
        if _is_finite_num(x1) and _is_finite_num(sr.get("X")):
            rx_dev = abs(float(x1) - float(sr["X"])) / max(abs(float(sr["X"])), 1e-30)
            if rx_dev > vg.REBUILD_TOL:
                issues.append(f"gate/scan rebuilt X_route1 deviates from scan X ({rx_dev:.2e} > {vg.REBUILD_TOL:.1e}) for {k}")
            g_rxd = e.get("rebuild_X_rel_dev")
            if not _is_finite_num(g_rxd) or float(g_rxd) > vg.REBUILD_TOL or abs(float(g_rxd) - rx_dev) > 1e-7 * max(rx_dev, 1.0):
                issues.append(f"gate report {k} rebuild_X_rel_dev invalid/mismatched ({g_rxd!r} vs {rx_dev:.2e})")
        if _is_finite_num(ibb) and _is_finite_num(sr.get("I")) and float(sr["I"]) > 0.0:
            if abs(float(ibb) - float(sr["I"])) / max(abs(float(sr["I"])), 1e-30) > vg.I_REBUILD_TOL:
                issues.append(f"gate/scan I_b deviates from scan I for {k}")
        if _is_finite_num(e.get("ratio")) and _is_finite_num(ss) and float(ss) > 0.0:
            if abs(float(e["ratio"]) - float(ss)) / max(abs(float(ss)), 1e-30) > vg.RATIO_SCAN_TOL:
                issues.append(f"gate/scan rebuilt ratio deviates from scan ratio for {k}")
        # scan_exceeds_CPS_raw flag must be a bool and match independent recomputation (P1-5)
        if type(e.get("scan_exceeds_CPS_raw")) is not bool:
            issues.append(f"gate report {k} invalid scan_exceeds_CPS_raw type")
        elif e["scan_exceeds_CPS_raw"] != _scan_raw_exceed(sr):
            issues.append(f"gate report {k} scan_exceeds_CPS_raw contradicts scan row")
        # complex status & 60-digit Decimal ring_invariant_hp_decimal binding
        is_cpx = bool(sr.get("genuinely_complex") is True)
        if bool(e.get("genuinely_complex") is True) != is_cpx:
            issues.append(f"gate/scan genuinely_complex mismatch for {k}")
        if (_is_finite_num(e.get("ring_invariant")) and _is_finite_num(sr.get("ring_invariant"))
                and abs(float(e["ring_invariant"]) - float(sr["ring_invariant"])) > 1e-9):
            issues.append(f"gate/scan ring_invariant mismatch for {k}")
        if is_cpx:
            ghp = e.get("ring_invariant_hp_decimal")
            sri = sr.get("ring_invariant")
            if not _is_finite_num(ghp) or float(ghp) <= vg.RING_GATE:
                issues.append(f"gate report {k} invalid/below-gate ring_invariant_hp_decimal ({ghp!r})")
            elif _is_finite_num(sri):
                rel_hp = abs(float(ghp) - float(sri)) / max(abs(float(sri)), 1e-30)
                if rel_hp > vg.RING_HP_TOL:
                    issues.append(f"gate report {k} ring_invariant_hp_decimal deviates from scan ({rel_hp:.2e})")
        rep_axes.add(k[0])

    for a in vg.AXES:
        if a not in rep_axes:
            issues.append(f"gate report missing axis {a}")

    if scan_ok:
        expected_todo, _ = vg.build_todo(rows)
        missing = {(r["axis"], r["label"], r["params"]) for r in expected_todo} - seen_rep
        if missing:
            issues.append(f"gate report missing {len(missing)} expected verified state(s)")

    # count/type/list consistency of the gate's own failure accounting (P1-5)
    for fld, lst in (("n_invalid", "invalid_states"), ("n_precision_failures", "precision_failures"),
                     ("n_raw_exceedances_scan", "raw_exceedances_scan"),
                     ("n_raw_exceedances_rebuilt", "raw_exceedances_rebuilt")):
        n = gate.get(fld)
        arr = gate.get(lst)
        if type(n) is not int:
            issues.append(f"gate {fld} not an int ({n!r})")
        if not isinstance(arr, list):
            issues.append(f"gate {lst} not a list")
        else:
            if type(n) is int and n != len(arr):
                issues.append(f"gate {fld}={n} != len({lst})={len(arr)}")
            for idx_el, item in enumerate(arr):
                if lst in ("raw_exceedances_scan", "raw_exceedances_rebuilt"):
                    issues.extend(vg.validate_raw_exceedance_item(item, f"gate {lst}[{idx_el}]"))
                elif not isinstance(item, dict):
                    issues.append(f"gate {lst}[{idx_el}] is not an object ({type(item).__name__})")
    if ((isinstance(gate.get("raw_exceedances_scan"), list) and len(gate["raw_exceedances_scan"]) > 0)
            or (isinstance(gate.get("raw_exceedances_rebuilt"), list) and len(gate["raw_exceedances_rebuilt"]) > 0)):
        if gate.get("verdict") == "UNDECIDED":
            issues.append("gate verdict UNDECIDED contradicts non-empty raw_exceedances list")
    # recomputed invalid/precision counts from the report must match
    rep_inv = sum(1 for e in report if isinstance(e, dict) and e.get("validity_issues"))
    rep_prec = sum(1 for e in report if isinstance(e, dict)
                   and e.get("precision_issues") and not e.get("validity_issues"))
    if type(gate.get("n_invalid")) is int and gate["n_invalid"] != rep_inv:
        issues.append(f"gate n_invalid {gate['n_invalid']} != report-derived {rep_inv}")
    if type(gate.get("n_precision_failures")) is int and gate["n_precision_failures"] != rep_prec:
        issues.append(f"gate n_precision_failures {gate['n_precision_failures']} != report-derived {rep_prec}")

    gate_raw_keys = set()
    if isinstance(gate.get("raw_exceedances_scan"), list):
        for r in gate["raw_exceedances_scan"]:
            if isinstance(r, dict) and all(isinstance(r.get(k), str) for k in ("axis", "label", "params")):
                gate_raw_keys.add((r["axis"], r["label"], r["params"]))
    for k, sr in by_key.items():
        if _scan_raw_exceed(sr) and k not in gate_raw_keys:
            issues.append(f"raw scan exceedance {k} missing from gate raw_exceedances_scan")
    return issues


def unified_verdict(scan, gate, *, expected_top: int = 40):
    issues = cross_check(scan, gate, expected_top=expected_top)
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


def conclusion(verdict, scan, gate, issues, raw_scan, raw_rebuilt):
    if verdict == "GATE_FAILED":
        why = []
        if issues:
            why.append(f"scan/gate validation failed ({len(issues)} issue(s))")
        if isinstance(gate, dict) and gate.get("n_invalid"):
            why.append(f"{gate['n_invalid']} invalid reconstruction(s)")
        if isinstance(gate, dict) and gate.get("n_precision_failures"):
            why.append(f"{gate['n_precision_failures']} precision failure(s)")
        if isinstance(gate, dict) and gate.get("global_issues"):
            why.append("scan coverage/schema validation failed")
        reason = "; ".join(why) if why else "a gate check failed"
        return (f"GATE_FAILED ({reason}). All readable raw C_PS exceedances "
                f"({len(raw_scan)} scan, {len(raw_rebuilt)} rebuilt) are preserved. "
                f"No counterexample is asserted.")
    if verdict == "CANDIDATE_REQUIRES_VERIFICATION":
        return (f"{len(raw_scan)} raw scan and {len(raw_rebuilt)} rebuilt C_PS exceedance(s) "
                f"flagged CANDIDATE_REQUIRES_VERIFICATION pending exact/interval or Lean "
                f"certification; none asserted as a counterexample.")
    srat = [float(r["ratio"]) for r in scan["rows"] if _is_finite_num(r.get("ratio"))]
    grat = [float(e["ratio"]) for e in gate.get("report", []) if _is_finite_num(e.get("ratio"))]
    top = max(srat + grat) if (srat or grat) else float("nan")
    n = len(scan["rows"])
    rel = "< C_1" if top < core.C_1_REF else ("= C_1" if top == core.C_1_REF else "> C_1 (still < C_PS)")
    return (f"No single-spin state among {n} distinct verified real-3D quantum-chemistry 1-RDMs "
            f"reaches C_PS; the maximum ratio found is {top:.9f} {rel} = {core.C_1_REF:.9f} "
            f"< C_PS = {core.C_PS:.9f}. Every atom/ion/spin, bond-dissociation point, fractional "
            f"natural-orbital and genuinely complex broken-TRS state stays strictly below C_PS. "
            f"Verdict UNDECIDED: no counterexample and no proof.")


def top_rows(rows, k=15):
    finite = [r for r in rows if isinstance(r, dict) and _is_finite_num(r.get("ratio"))]
    return [dict(axis=r.get("axis"), label=r.get("label"), params=r.get("params"),
                 N_sigma=round(float(r.get("N_sigma", 0.0)), 6), ratio=float(r["ratio"]),
                 margin_to_C1=core.C_1_REF - float(r["ratio"]),
                 margin_to_CPS=core.C_PS - float(r["ratio"]),
                 ring_invariant=(float(r["ring_invariant"]) if _is_finite_num(r.get("ring_invariant")) else 0.0),
                 occ_min=r.get("occ_min"), occ_max=r.get("occ_max"))
            for r in sorted(finite, key=lambda r: -float(r["ratio"]))[:k]]


def _failed_summary_json(out, issues, raw_scan, raw_rebuilt, msg, gate=None):
    summary = dict(work_package="WP-5D-1", verdict="GATE_FAILED",
                   sync_issues=[core._json_safe(x) for x in issues],
                   n_raw_exceedances_scan=len(raw_scan), n_raw_exceedances_rebuilt=len(raw_rebuilt),
                   raw_exceedances_scan=core._json_safe(raw_scan),
                   raw_exceedances_rebuilt=core._json_safe(raw_rebuilt),
                   gate_verdict=core._json_safe(gate.get("verdict")) if isinstance(gate, dict) else None,
                   conclusion=core._json_safe(msg))
    core.dump_json_strict(core._json_safe(summary), out)
    print(f"wrote {Path(out).name}: unified verdict=GATE_FAILED ({len(issues)} issue(s))")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scan", default=str(OUT / "scan_results.json"))
    ap.add_argument("--gate", default=str(OUT / "verify_gate.json"))
    ap.add_argument("--out", default=str(OUT / "summary.json"))
    args = ap.parse_args()

    load_issues, scan, gate = [], None, None
    try:
        scan = core.load_json_strict(args.scan)
    except (ValueError, OSError) as exc:
        load_issues.append(f"scan JSON load failed: {vg._sanitize_exc(exc)}")
    try:
        gate = core.load_json_strict(args.gate)
    except (ValueError, OSError) as exc:
        load_issues.append(f"gate JSON load failed: {vg._sanitize_exc(exc)}")
    if load_issues:
        raw_scan = _collect_raw_scan(scan, gate)
        raw_rebuilt = _collect_raw_rebuilt(gate)
        msg = conclusion("GATE_FAILED", scan, gate, load_issues, raw_scan, raw_rebuilt)
        _failed_summary_json(args.out, load_issues, raw_scan, raw_rebuilt, msg, gate=gate)
        return

    verdict, issues, raw_scan, raw_rebuilt = unified_verdict(scan, gate)
    if verdict == "GATE_FAILED":
        msg = conclusion(verdict, scan, gate, issues, raw_scan, raw_rebuilt)
        _failed_summary_json(args.out, issues, raw_scan, raw_rebuilt, msg, gate=gate)
        return

    rows = scan["rows"]
    by_axis = {}
    for a in vg.AXES:
        fr = [r for r in rows if r.get("axis") == a and _is_finite_num(r.get("ratio"))]
        if not fr:
            continue
        best = max(fr, key=lambda r: float(r["ratio"]))
        by_axis[a] = dict(
            n_states=len(fr), max_ratio=float(best["ratio"]),
            max_ratio_label=f"{best['label']} {best['params']}",
            max_ring_invariant=max((float(r["ring_invariant"]) for r in fr
                                    if _is_finite_num(r.get("ring_invariant"))), default=0.0),
            n_genuinely_complex=sum(1 for r in fr if r.get("genuinely_complex") is True),
            n_exceed_C1=sum(1 for r in fr if r.get("exceeds_C1") is True
                            or (_is_finite_num(r.get("ratio")) and float(r["ratio"]) > core.C_1_REF)),
            n_exceed_CPS_raw=sum(1 for r in fr if _scan_raw_exceed(r)))

    complexers = sorted([r for r in rows if r.get("genuinely_complex") is True],
                        key=lambda r: -float(r.get("ring_invariant", 0.0)))
    ssum = scan.get("summary", {}) if isinstance(scan.get("summary"), dict) else {}
    tols = gate.get("tolerances") if isinstance(gate.get("tolerances"), dict) else {}

    summary = dict(
        work_package="WP-5D-1",
        title="Full calibrated PySCF 2.15.1 real-3D single-spin Perdew--Sun exchange-ratio scan",
        object="X/I <= C_PS, X = 1/2 int int |gamma_sigma|^2/|x-y|, I = int rho_sigma^{4/3}, 0 <= gamma <= 1",
        constants=dict(C_Dirac=core.C_DIRAC, C_1=core.C_1_REF, C_PS=core.C_PS,
                       cube_test="32*pi*1000^3*r^3 - 81*1174^3 (60-digit Decimal; >0 <=> r>C_PS)"),
        axes=dict(
            A1="basis-set convergence (H, He, H2 through aug-cc-pV5Z; Li through cc-pV5Z)",
            A2="1st-3rd row atoms, ions, spins, both alpha/beta channels",
            A3="bond-dissociation curves (H2, H2+, N2, F2, LiH, C2, Be2)",
            A4="fractional-occupation natural orbitals (CASSCF/MP2/FCI)",
            A5="complex broken-TRS states (p_+/d_+, complex-MO, H3/H4 rings)"),
        basis_matrix=scan.get("basis_matrix"),
        n_distinct_states=len(rows),
        n_distinct_by_axis=ssum.get("n_distinct_by_axis"),
        n_duplicate_records=scan.get("n_duplicate_records"),
        n_construction_failures=scan.get("n_construction_failures"),
        meets_target=ssum.get("meets_target"),
        target_distinct=ssum.get("target_distinct"),
        calibration_all_pass=(scan["calibration"].get("all_pass")
                              if isinstance(scan.get("calibration"), dict) else None),
        per_axis=by_axis,
        top_overall=top_rows(rows, 15),
        dual_route_X=dict(
            route1="pyscf.scf.hf.get_jk real hermi=1 + antisymmetric hermi=0 imaginary part",
            route2="chunked MO-basis contraction 1/2 sum_ij n_i n_j G[i,j] over occupied natural orbitals",
            max_X_rel_diff=ssum.get("max_X_rel_diff"), X_rel_tol=tols.get("X_rel")),
        dual_grid_I=dict(grids=["treutler_L5", "mura_knowles_L7"],
                         max_I_spread=ssum.get("max_I_spread"), I_spread_tol=tols.get("I_spread")),
        complex_check=dict(
            ring_gate=vg.RING_GATE,
            method="non-negative normalized real-space ring |Im(g_xy g_yz g_zx)|/|g_xy g_yz g_zx| "
                   "on the reconstructed single-spin kernel, 60-digit Decimal re-check at the saved "
                   "spatial witness for 100% of genuinely complex states",
            n_genuinely_complex=len(complexers),
            max_ring_hp_rel_dev=ssum.get("max_ring_hp_rel_dev"),
            all_complex_hp_audit=gate.get("all_complex_hp_audit"),
            top_complex=[dict(axis=r["axis"], label=r["label"], params=r["params"],
                              ring_invariant=float(r.get("ring_invariant", 0.0)),
                              ring_hp_decimal=r.get("ring_hp_decimal"), ratio=float(r["ratio"]))
                         for r in complexers[:8]]),
        verification=dict(
            n_scanned=gate.get("n_scanned"), n_verified=gate.get("n_verified"),
            gate_verdict=gate.get("verdict"), sync_issues=issues,
            n_invalid=gate.get("n_invalid"), n_precision_failures=gate.get("n_precision_failures"),
            coverage=gate.get("coverage"),
            n_raw_exceedances_scan=len(raw_scan), n_raw_exceedances_rebuilt=len(raw_rebuilt),
            raw_exceedances_scan=raw_scan, raw_exceedances_rebuilt=raw_rebuilt,
            max_verified_ratio=gate.get("max_verified_ratio"),
            max_verified_label=gate.get("max_verified_label"),
            verdict_policy=gate.get("verdict_policy")),
        verdict=verdict,
        conclusion=conclusion(verdict, scan, gate, issues, raw_scan, raw_rebuilt))
    core.dump_json_strict(core.clean_for_json(summary), args.out)
    top = top_rows(rows, 1)
    ts = f"{top[0]['ratio']:.9f}" if top else "n/a"
    print(f"wrote {Path(args.out).name}: unified verdict={verdict}  max ratio={ts}")


if __name__ == "__main__":
    main()
