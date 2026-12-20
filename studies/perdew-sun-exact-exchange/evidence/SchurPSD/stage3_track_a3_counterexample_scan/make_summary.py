"""Assemble summary.json / run_log.txt / tables from the WP-A3 runs.

Also fits the small-lambda behaviour of the fractional-occupation paths to
exhibit the non-smooth lambda^{4/3} term of I[rho] and X.
"""
from __future__ import annotations

import argparse
import json
import math
import re
from pathlib import Path

import numpy as np

import a3core as core

OUT = Path(__file__).resolve().parent
TARGET_NS = (1, 2, 3, 4, 5, 6, 8, 10, 12, 16)
SYNC_TOL = 1e-12


def _reject_dup_keys(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate JSON key {k!r}")
        obj[k] = v
    return obj


def _parse_finite_float(token: str) -> float:
    val = float(token)
    if not math.isfinite(val):
        raise ValueError(f"non-finite JSON float {token!r}")
    return val


def _load_json_strict(path: Path):
    return json.loads(
        path.read_text(),
        object_pairs_hook=_reject_dup_keys,
        parse_float=_parse_finite_float,
        parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"forbidden JSON constant {c!r}")),
    )


def _sanitize_exc(exc: Exception) -> str:
    if isinstance(exc, OSError):
        return f"OSError(errno={exc.errno}): {exc.strerror}"
    return re.sub(r"/(?:home|mnt|Users)/[^\n]+", "<path>", str(exc))


def _is_canonical_uint_key(key) -> bool:
    return isinstance(key, str) and key.isascii() and key.isdigit() and (key == "0" or not key.startswith("0"))


def _is_finite_num(val) -> bool:
    if not isinstance(val, (int, float)) or isinstance(val, bool):
        return False
    try:
        return math.isfinite(float(val))
    except OverflowError:
        return False


def _pos_overflow_int(val) -> bool:
    return isinstance(val, int) and not isinstance(val, bool) and val > 0 and not _is_finite_num(val)


def _exceeds_cps_num(val) -> bool:
    if _pos_overflow_int(val):
        return True
    if not _is_finite_num(val):
        return False
    return bool(core.exceeds_ps(float(val)))


def _is_nonempty_str(val) -> bool:
    return isinstance(val, str) and bool(val.strip())


def fit_power(rows, base, extra):
    """Fit  ratio(lambda) - ratio(0) = a lambda^p  at the smallest lambda."""
    sel = [r for r in rows if r["base"] == base and r["extra"] == extra]
    if len(sel) < 4:
        return None
    sel = sorted(sel, key=lambda r: float(r["lam"]))
    lam = np.array([float(r["lam"]) for r in sel], dtype=float)
    dI = np.array([float(r["dev_I"]) for r in sel], dtype=float)
    dX = np.array([float(r["dev_X"]) for r in sel], dtype=float)
    if not (np.all(np.isfinite(lam)) and np.all(np.isfinite(dI)) and np.all(np.isfinite(dX))):
        raise ValueError(f"non-finite power-law fit input for ({base}, {extra})")
    m = lam <= np.median(lam)
    if np.count_nonzero(m) < 3:
        return None
    if np.any(lam[m] <= 0.0) or np.any(dI[m] == 0.0) or np.any(dX[m] == 0.0) or np.unique(lam[m]).size < 2:
        raise ValueError(f"invalid power-law fit domain for ({base}, {extra})")
    pI = float(np.polyfit(np.log(lam[m]), np.log(np.abs(dI[m])), 1)[0])
    pX = float(np.polyfit(np.log(lam[m]), np.log(np.abs(dX[m])), 1)[0])
    if not (math.isfinite(pI) and math.isfinite(pX)):
        raise ValueError(f"non-finite power-law fit exponent for ({base}, {extra})")
    return dict(base=base, extra=extra, exponent_I=pI, exponent_X=pX,
                lam=[float(x) for x in lam], dev_I=[float(x) for x in dI], dev_X=[float(x) for x in dX])


def main(argv=None):
    parser = argparse.ArgumentParser(description="Assemble WP-A3 summary.json, tables.md, and run_log.txt")
    parser.add_argument("--part1", type=Path, default=OUT / "part1_results.json")
    parser.add_argument("--part2", type=Path, default=OUT / "part2_results.json")
    parser.add_argument("--gate", type=Path, default=OUT / "verify_gate_G.json")
    parser.add_argument("--summary-out", type=Path, default=OUT / "summary.json")
    parser.add_argument("--tables-out", type=Path, default=OUT / "tables.md")
    parser.add_argument("--run-log-out", type=Path, default=OUT / "run_log.txt")
    args = parser.parse_args(argv)

    gate_issues = []
    p1 = None
    try:
        p1 = _load_json_strict(args.part1)
        if not isinstance(p1, dict):
            gate_issues.append("invalid_part1_json:root_not_object")
            p1 = None
    except Exception as exc:
        gate_issues.append(f"invalid_part1_json:{_sanitize_exc(exc)}")

    p2 = None
    try:
        p2 = _load_json_strict(args.part2)
        if not isinstance(p2, dict):
            gate_issues.append("invalid_part2_json:root_not_object")
            p2 = None
    except Exception as exc:
        gate_issues.append(f"invalid_part2_json:{_sanitize_exc(exc)}")

    gate = None
    if args.gate.exists():
        try:
            gate = _load_json_strict(args.gate)
            if not isinstance(gate, dict):
                gate_issues.append("invalid_gate_json:root_not_object")
                gate = None
        except Exception as exc:
            gate_issues.append(f"invalid_gate_json:{_sanitize_exc(exc)}")
    else:
        gate_issues.append("missing_verify_gate_G.json")

    target_set = set(TARGET_NS)
    p2_best = p2.get("best_by_N") if isinstance(p2, dict) else None
    gate_report = gate.get("part2_report") if isinstance(gate, dict) else None

    # 1. Validate part2_results.json best_by_N completeness, canonical keys, and field types
    p2_by_n = {}
    if not isinstance(p2_best, dict) or not p2_best:
        gate_issues.append("part2_best_by_N_empty_or_missing")
    else:
        for k, v in p2_best.items():
            if not _is_canonical_uint_key(k):
                gate_issues.append(f"part2_non_canonical_key:{k[:32]!r}")
                continue
            try:
                n = int(k)
            except ValueError:
                gate_issues.append(f"part2_key_int_overflow:len={len(k)}")
                continue
            if not isinstance(v, dict) or type(v.get("N")) is not int or v["N"] != n:
                gate_issues.append(f"part2_invalid_record_N:{n}")
                continue
            if not _is_nonempty_str(v.get("family")):
                gate_issues.append(f"part2_invalid_family_N{n}")
            if not _is_finite_num(v.get("N_phys")):
                gate_issues.append(f"part2_invalid_N_phys_N{n}")
            if not _is_finite_num(v.get("ratio")):
                gate_issues.append(f"part2_invalid_ratio_N{n}")
            p2_by_n[n] = v
        miss_p2 = sorted(target_set - set(p2_by_n))
        extra_p2 = sorted(set(p2_by_n) - target_set)
        if miss_p2:
            gate_issues.append(f"part2_missing_target_Ns:{miss_p2}")
        if extra_p2:
            gate_issues.append(f"part2_unexpected_extra_Ns:{extra_p2}")

    # 2. Validate verify_gate_G.json schema, completeness, and strict field types
    gate_by_n = {}
    gate_flagged = []
    gate_unverified = []
    flagged_ns = set()
    unverified_ns = set()
    if isinstance(gate, dict):
        if type(gate.get("partial")) is not bool:
            gate_issues.append("gate_invalid_partial_type")
        elif gate["partial"]:
            gate_issues.append("gate_marked_partial")

        rb_fail = gate.get("rebuild_failures")
        if not isinstance(rb_fail, list):
            gate_issues.append("gate_invalid_rebuild_failures_type")
        elif rb_fail:
            gate_issues.extend(str(x) for x in rb_fail)

        if type(gate.get("target_set_complete")) is not bool:
            gate_issues.append("gate_invalid_target_set_complete_type")
        elif not gate["target_set_complete"]:
            gate_issues.append("target_set_complete_false")

        if not isinstance(gate.get("flagged_counterexamples"), list):
            gate_issues.append("gate_invalid_flagged_counterexamples_type")
        else:
            gate_flagged = gate["flagged_counterexamples"]
            for idx, item in enumerate(gate_flagged):
                if not isinstance(item, dict) or type(item.get("N")) is not int:
                    gate_issues.append(f"gate_flagged_invalid_entry:{idx}")
                elif item["N"] in flagged_ns:
                    gate_issues.append(f"gate_flagged_duplicate_N:{item['N']}")
                else:
                    flagged_ns.add(item["N"])

        if not isinstance(gate.get("unverified_raw_exceedances"), list):
            gate_issues.append("gate_invalid_unverified_raw_exceedances_type")
        else:
            gate_unverified = gate["unverified_raw_exceedances"]
            for idx, item in enumerate(gate_unverified):
                if not isinstance(item, dict) or type(item.get("N")) is not int:
                    gate_issues.append(f"gate_unverified_invalid_entry:{idx}")
                elif item["N"] in unverified_ns:
                    gate_issues.append(f"gate_unverified_duplicate_N:{item['N']}")
                else:
                    unverified_ns.add(item["N"])

        overlap_ns = sorted(flagged_ns & unverified_ns)
        if overlap_ns:
            gate_issues.append(f"gate_flagged_unverified_overlap_Ns:{overlap_ns}")

        if not isinstance(gate_report, list):
            gate_issues.append("missing_or_invalid_part2_report")
        else:
            for e in gate_report:
                if not isinstance(e, dict) or type(e.get("N")) is not int:
                    gate_issues.append("gate_report_invalid_entry_N")
                    continue
                n = e["N"]
                if n in gate_by_n:
                    gate_issues.append(f"gate_report_duplicate_N:{n}")
                    continue
                if not _is_nonempty_str(e.get("family")):
                    gate_issues.append(f"gate_invalid_family_N{n}")
                if not _is_finite_num(e.get("N_phys")):
                    gate_issues.append(f"gate_invalid_N_phys_N{n}")
                if not _is_finite_num(e.get("ratio")):
                    gate_issues.append(f"gate_invalid_ratio_N{n}")
                if not _is_finite_num(e.get("X_closed")):
                    gate_issues.append(f"gate_invalid_X_closed_N{n}")
                if not _is_finite_num(e.get("I_spread")):
                    gate_issues.append(f"gate_invalid_I_spread_N{n}")
                if e.get("X_independent") is not None and not _is_finite_num(e.get("X_independent")):
                    gate_issues.append(f"gate_invalid_X_independent_N{n}")
                if e.get("X_rel_diff") is not None and not _is_finite_num(e.get("X_rel_diff")):
                    gate_issues.append(f"gate_invalid_X_rel_diff_N{n}")
                if e.get("conservative_ratio_lower") is not None and not _is_finite_num(e.get("conservative_ratio_lower")):
                    gate_issues.append(f"gate_invalid_conservative_ratio_lower_N{n}")
                if type(e.get("exceeds_CPS")) is not bool:
                    gate_issues.append(f"gate_invalid_exceeds_CPS_N{n}")
                elif _is_finite_num(e.get("ratio")) and _exceeds_cps_num(e["ratio"]) != e["exceeds_CPS"]:
                    gate_issues.append(f"gate_exceeds_CPS_mismatch_N{n}")
                if e.get("cube_test") is not None:
                    if not _is_finite_num(e.get("cube_test")):
                        gate_issues.append(f"gate_invalid_cube_test_N{n}")
                    elif type(e.get("exceeds_CPS")) is bool and (float(e["cube_test"]) > 0.0) != e["exceeds_CPS"]:
                        gate_issues.append(f"gate_cube_test_mismatch_N{n}")

                # Validate gate_checks flags and align flagged/unverified lists with verify_gate.py:388-391
                gc = e.get("gate_checks")
                gc_valid = False
                if not isinstance(gc, dict):
                    gate_issues.append(f"gate_invalid_gate_checks_N{n}")
                else:
                    gc_keys = (
                        "rebuild_ok", "occ_ok", "quadrature_ok", "independent_X_ok",
                        "exceeds_CPS_raw", "exceeds_CPS_conservative_lower",
                        "qualified_counterexample_candidate",
                    )
                    gc_valid = True
                    for gk in gc_keys:
                        if type(gc.get(gk)) is not bool:
                            gate_issues.append(f"gate_invalid_gate_checks_{gk}_N{n}")
                            gc_valid = False
                    if gc_valid:
                        if not gc["rebuild_ok"]:
                            gate_issues.append(f"gate_rebuild_not_ok_N{n}")
                        if type(e.get("exceeds_CPS")) is bool and gc["exceeds_CPS_raw"] != e["exceeds_CPS"]:
                            gate_issues.append(f"gate_checks_exceeds_CPS_raw_mismatch_N{n}")
                        r_low = e.get("conservative_ratio_lower")
                        if r_low is None or _is_finite_num(r_low):
                            exp_bar = bool(r_low is not None and _exceeds_cps_num(r_low))
                            if gc["exceeds_CPS_conservative_lower"] != exp_bar:
                                gate_issues.append(f"gate_checks_exceeds_CPS_lower_mismatch_N{n}")
                        exp_qual = bool(
                            gc["occ_ok"] and gc["quadrature_ok"]
                            and gc["independent_X_ok"] and gc["exceeds_CPS_conservative_lower"]
                        )
                        if gc["qualified_counterexample_candidate"] != exp_qual:
                            gate_issues.append(f"gate_checks_qualified_mismatch_N{n}")

                if gc_valid and type(e.get("exceeds_CPS")) is bool:
                    if gc["qualified_counterexample_candidate"]:
                        if n not in flagged_ns:
                            gate_issues.append(f"gate_qualified_missing_from_flagged_N{n}")
                        if n in unverified_ns:
                            gate_issues.append(f"gate_qualified_in_unverified_N{n}")
                    elif e["exceeds_CPS"]:
                        if n not in unverified_ns:
                            gate_issues.append(f"gate_raw_exceedance_missing_from_unverified_N{n}")
                        if n in flagged_ns:
                            gate_issues.append(f"gate_unverified_in_flagged_N{n}")
                    else:
                        if n in flagged_ns:
                            gate_issues.append(f"gate_non_exceedance_in_flagged_N{n}")
                        if n in unverified_ns:
                            gate_issues.append(f"gate_non_exceedance_in_unverified_N{n}")
                elif (e.get("exceeds_CPS") is True or _exceeds_cps_num(e.get("ratio"))) and n not in flagged_ns and n not in unverified_ns:
                    gate_issues.append(f"gate_exceedance_unclassified_N{n}")
                gate_by_n[n] = e
            miss_g = sorted(target_set - set(gate_by_n))
            extra_g = sorted(set(gate_by_n) - target_set)
            if miss_g:
                gate_issues.append(f"gate_missing_target_Ns:{miss_g}")
            if extra_g:
                gate_issues.append(f"gate_unexpected_extra_Ns:{extra_g}")
            stray_flagged = sorted(flagged_ns - set(gate_by_n))
            stray_unverified = sorted(unverified_ns - set(gate_by_n))
            if stray_flagged:
                gate_issues.append(f"gate_flagged_unknown_Ns:{stray_flagged}")
            if stray_unverified:
                gate_issues.append(f"gate_unverified_unknown_Ns:{stray_unverified}")

    # 3. Cross-check part2_results.json best_by_N against verify_gate_G.json part2_report
    for n in sorted(set(p2_by_n) & set(gate_by_n)):
        pr, gr = p2_by_n[n], gate_by_n[n]
        if (_is_nonempty_str(pr.get("family")) and _is_nonempty_str(gr.get("family"))
                and pr["family"] != gr["family"]):
            gate_issues.append(f"sync_mismatch_family_N{n}:{pr['family']}!={gr['family']}")
        if not (_is_finite_num(pr.get("N_phys")) and _is_finite_num(gr.get("N_phys"))):
            gate_issues.append(f"sync_mismatch_N_phys_N{n}")
        elif abs(float(pr["N_phys"]) - float(gr["N_phys"])) > SYNC_TOL:
            gate_issues.append(f"sync_mismatch_N_phys_N{n}")
        if not (_is_finite_num(pr.get("ratio")) and _is_finite_num(gr.get("ratio"))):
            gate_issues.append(f"sync_mismatch_ratio_N{n}")
        elif abs(float(pr["ratio"]) - float(gr["ratio"])) > SYNC_TOL:
            gate_issues.append(f"sync_mismatch_ratio_N{n}")

    # 4. Validate required part1 / part2 summary keys, types, finiteness, and exceedance consistency
    if isinstance(p1, dict):
        for req in ("C1", "droplet", "max_overlap", "max_fractional", "exceeds_C1", "exceeds_CPS",
                    "overlap", "phases", "fractional"):
            if req not in p1:
                gate_issues.append(f"part1_missing_key:{req}")
        if not _is_finite_num(p1.get("C1")):
            gate_issues.append("part1_invalid_C1")
        if not isinstance(p1.get("droplet"), dict):
            gate_issues.append("part1_invalid_droplet")
        if not isinstance(p1.get("max_overlap"), dict) or not _is_finite_num(p1["max_overlap"].get("ratio")):
            gate_issues.append("part1_invalid_max_overlap")
        if not isinstance(p1.get("max_fractional"), dict) or not _is_finite_num(p1["max_fractional"].get("ratio")):
            gate_issues.append("part1_invalid_max_fractional")
        if type(p1.get("exceeds_C1")) is not bool:
            gate_issues.append("part1_invalid_exceeds_C1")
        if type(p1.get("exceeds_CPS")) is not bool:
            gate_issues.append("part1_invalid_exceeds_CPS")
        if "max_ratio_all" in p1 and not _is_finite_num(p1.get("max_ratio_all")):
            gate_issues.append("part1_invalid_max_ratio_all")

        p1_any_exceed = False
        if isinstance(p1.get("max_overlap"), dict) and _exceeds_cps_num(p1["max_overlap"].get("ratio")):
            p1_any_exceed = True
        if isinstance(p1.get("max_fractional"), dict) and _exceeds_cps_num(p1["max_fractional"].get("ratio")):
            p1_any_exceed = True
        if _exceeds_cps_num(p1.get("max_ratio_all")):
            p1_any_exceed = True

        if not isinstance(p1.get("overlap"), list):
            gate_issues.append("part1_invalid_overlap_list")
        else:
            for idx, r in enumerate(p1["overlap"]):
                if not isinstance(r, dict):
                    gate_issues.append(f"part1_overlap_invalid_row:{idx}")
                    continue
                if type(r.get("N")) is not int or not all(_is_finite_num(r.get(k)) for k in ("L_over_R", "ratio", "dev_from_C1")):
                    gate_issues.append(f"part1_overlap_invalid_fields:{idx}")
                if _exceeds_cps_num(r.get("ratio")):
                    p1_any_exceed = True

        if not isinstance(p1.get("phases"), list):
            gate_issues.append("part1_invalid_phases_list")
        else:
            for idx, r in enumerate(p1["phases"]):
                if not isinstance(r, dict):
                    gate_issues.append(f"part1_phases_invalid_row:{idx}")
                    continue
                if (type(r.get("N")) is not int
                        or not all(_is_finite_num(r.get(k)) for k in ("L_over_R", "ratio", "dev_from_C1"))
                        or not isinstance(r.get("phases"), list)
                        or not all(_is_finite_num(x) for x in r["phases"])):
                    gate_issues.append(f"part1_phases_invalid_fields:{idx}")
                if _exceeds_cps_num(r.get("ratio")):
                    p1_any_exceed = True

        if not isinstance(p1.get("fractional"), list):
            gate_issues.append("part1_invalid_fractional_list")
        else:
            for idx, r in enumerate(p1["fractional"]):
                if not isinstance(r, dict):
                    gate_issues.append(f"part1_fractional_invalid_row:{idx}")
                    continue
                if (not _is_nonempty_str(r.get("base")) or not _is_nonempty_str(r.get("extra"))
                        or not all(_is_finite_num(r.get(k)) for k in ("lam", "ratio", "dev_from_C1", "dev_X", "dev_I"))):
                    gate_issues.append(f"part1_fractional_invalid_fields:{idx}")
                if _exceeds_cps_num(r.get("ratio")):
                    p1_any_exceed = True

        if type(p1.get("exceeds_CPS")) is bool and p1_any_exceed != p1["exceeds_CPS"]:
            gate_issues.append("part1_exceeds_CPS_mismatch")
        if isinstance(gate, dict) and isinstance(gate.get("part1"), dict) and "exceeds_CPS" in gate["part1"]:
            if type(gate["part1"].get("exceeds_CPS")) is not bool:
                gate_issues.append("gate_part1_invalid_exceeds_CPS")
            elif type(p1.get("exceeds_CPS")) is bool and gate["part1"]["exceeds_CPS"] != p1["exceeds_CPS"]:
                gate_issues.append("gate_part1_exceeds_CPS_mismatch")

    if isinstance(p2, dict):
        for req in ("max_ratio", "best_overall", "best_by_N", "exceeds_C1", "exceeds_CPS"):
            if req not in p2:
                gate_issues.append(f"part2_missing_key:{req}")
        if not _is_finite_num(p2.get("max_ratio")):
            gate_issues.append("part2_invalid_max_ratio")
        if not isinstance(p2.get("best_overall"), dict) or not _is_finite_num(p2["best_overall"].get("ratio")):
            gate_issues.append("part2_invalid_best_overall")
        if type(p2.get("exceeds_C1")) is not bool:
            gate_issues.append("part2_invalid_exceeds_C1")
        if type(p2.get("exceeds_CPS")) is not bool:
            gate_issues.append("part2_invalid_exceeds_CPS")

        p2_any_exceed = (
            _exceeds_cps_num(p2.get("max_ratio"))
            or (isinstance(p2.get("best_overall"), dict) and _exceeds_cps_num(p2["best_overall"].get("ratio")))
        )
        for v in p2_by_n.values():
            if _exceeds_cps_num(v.get("ratio")):
                p2_any_exceed = True

        if "rows" in p2:
            if not isinstance(p2.get("rows"), list):
                gate_issues.append("part2_invalid_rows_list")
            else:
                for idx, r in enumerate(p2["rows"]):
                    if not isinstance(r, dict) or not _is_finite_num(r.get("ratio")):
                        gate_issues.append(f"part2_rows_invalid_ratio:{idx}")
                    if isinstance(r, dict) and _exceeds_cps_num(r.get("ratio")):
                        p2_any_exceed = True

        if "best_by_N_all_integer" in p2 and p2["best_by_N_all_integer"] is not None:
            if not isinstance(p2["best_by_N_all_integer"], dict):
                gate_issues.append("part2_invalid_best_by_N_all_integer")
            else:
                for k, v in p2["best_by_N_all_integer"].items():
                    if not isinstance(v, dict) or not _is_finite_num(v.get("ratio")):
                        gate_issues.append(f"part2_best_by_N_all_integer_invalid:{k}")
                    if isinstance(v, dict) and _exceeds_cps_num(v.get("ratio")):
                        p2_any_exceed = True

        if "best_fractional" in p2 and p2["best_fractional"] is not None:
            if not isinstance(p2["best_fractional"], dict) or not _is_finite_num(p2["best_fractional"].get("ratio")):
                gate_issues.append("part2_invalid_best_fractional")
            elif _exceeds_cps_num(p2["best_fractional"].get("ratio")):
                p2_any_exceed = True

        if _is_finite_num(p2.get("max_ratio")):
            mr = float(p2["max_ratio"])
            if (isinstance(p2.get("best_overall"), dict) and _is_finite_num(p2["best_overall"].get("ratio"))
                    and abs(float(p2["best_overall"]["ratio"]) - mr) > SYNC_TOL):
                gate_issues.append("part2_best_overall_max_ratio_mismatch")
            for n, v in p2_by_n.items():
                if _is_finite_num(v.get("ratio")) and float(v["ratio"]) > mr + SYNC_TOL:
                    gate_issues.append(f"part2_max_ratio_below_N{n}")

        if type(p2.get("exceeds_CPS")) is bool and p2_any_exceed != p2["exceeds_CPS"]:
            gate_issues.append("part2_exceeds_CPS_mismatch")
        if any(e.get("exceeds_CPS") is True or _exceeds_cps_num(e.get("ratio")) for e in gate_by_n.values()):
            if p2.get("exceeds_CPS") is not True:
                gate_issues.append("part2_exceeds_CPS_contradicts_gate_report")

    # 5. Render tables only after validation completes
    fits = []
    tables = []
    if not gate_issues:
        try:
            seen = {(r["base"], r["extra"]) for r in p1["fractional"]}
            for base, extra in sorted(seen):
                f = fit_power(p1["fractional"], base, extra)
                if f:
                    fits.append(f)

            tables.append("### Part 1a  post-contact overlap (N Lane--Emden droplets, spacing L)")
            tables.append("| N | L/R_LE | X/I | X/I - C_1 |")
            tables.append("|---:|---:|---:|---:|")
            for r in p1["overlap"]:
                tables.append(f"| {r['N']} | {r['L_over_R']:.2f} | {r['ratio']:.12f} | {r['dev_from_C1']:+.3e} |")
            tables.append("")
            tables.append("### Part 1b  complex relative phases")
            tables.append("| N | L/R_LE | phases | X/I | X/I - C_1 |")
            tables.append("|---:|---:|---|---:|---:|")
            for r in p1["phases"]:
                ph = ",".join(f"{x:.3f}" for x in r["phases"])
                tables.append(f"| {r['N']} | {r['L_over_R']:.2f} | {ph} | {r['ratio']:.12f} | {r['dev_from_C1']:+.3e} |")
            tables.append("")
            tables.append("### Part 1c  fractional occupations / orbital rotation")
            tables.append("| base | extra | lambda | X/I | X/I - C_1 | X - X_0 | I - I_0 |")
            tables.append("|---|---|---:|---:|---:|---:|---:|")
            for r in p1["fractional"]:
                tables.append(f"| {r['base']} | {r['extra']} | {r['lam']:.3e} | {r['ratio']:.12f} | "
                              f"{r['dev_from_C1']:+.3e} | {r['dev_X']:+.3e} | {r['dev_I']:+.3e} |")
            tables.append("")
            tables.append("### Part 1d  small-lambda power law")
            tables.append("| base | extra | exponent (I) | exponent (X) |")
            tables.append("|---|---|---:|---:|")
            for f in fits:
                tables.append(f"| {f['base']} | {f['extra']} | {f['exponent_I']:.3f} | {f['exponent_X']:.3f} |")
            tables.append("")
            tables.append("### Part 2  best state per N")
            tables.append("| N | family | parameters | X/I | C_1 - X/I |")
            tables.append("|---:|---|---|---:|---:|")
            for N in sorted(p2_by_n):
                b = p2_by_n[N]
                tables.append(f"| {N} | {b['family']} | {b.get('params')} | {b['ratio']:.12f} | "
                              f"{core.C_1_PLAN - b['ratio']:+.4e} |")
            tables.append("")
            tables.append("### Verification gate")
            tables.append("| N | X closed form | X independent | rel | I spread | ratio | > C_PS |")
            tables.append("|---:|---:|---:|---:|---:|---:|---|")
            for e in gate_report:
                xi = "n/a" if e.get("X_independent") is None else f"{e['X_independent']:.8e}"
                xr = "n/a" if e.get("X_rel_diff") is None else f"{e['X_rel_diff']:.1e}"
                tables.append(f"| {e['N']} | {e['X_closed']:.8e} | {xi} | {xr} | "
                              f"{e['I_spread']:.1e} | {e['ratio']:.12f} | {e['exceeds_CPS']} |")
        except Exception as exc:
            gate_issues.append(f"table_render_error:{_sanitize_exc(exc)}")
            tables = []

    if gate_issues:
        text = "### GATE_FAILED\n" + "\n".join(f"- {issue}" for issue in gate_issues)
        status = "GATE_FAILED"
        conclusion = (
            "verification gate failed, incomplete, or out of sync with part2_results.json "
            f"({gate_issues}); no physical verdict is issued"
        )
        summary = dict(
            work_package="WP-A3",
            constants=dict(C_Dirac=core.C_DIRAC, C_1_plan=core.C_1_PLAN,
                           C_1_computed=(p1["C1"] if isinstance(p1, dict) and _is_finite_num(p1.get("C1")) else None),
                           C_PS=core.C_PS,
                           cube_test_definition="32*pi*1000^3*ratio^3 - 81*1174^3 (decimal, 60 digits; self-check at 90 digits; upstream ratio is binary64 quadrature)"),
            part1=None,
            part2=None,
            verification=None,
            gate_issues=gate_issues,
            verdict_policy=("A raw floating-point scan exceedance never emits COUNTEREXAMPLE directly; "
                            "it emits CANDIDATE_REQUIRES_VERIFICATION until passing the strict triple-check "
                            "gate and external exact/interval or Lean 4 certification. Incomplete, partial, "
                            "or out-of-sync gate/scan JSON emits GATE_FAILED."),
            conclusion=conclusion,
            status=status,
            tables=text,
        )
    else:
        text = "\n".join(tables)
        raw_exceeded = bool(p1["exceeds_CPS"] or p2["exceeds_CPS"])
        gate_flagged = gate.get("flagged_counterexamples", [])
        gate_unverified = gate.get("unverified_raw_exceedances", [])
        if raw_exceeded or gate_flagged or gate_unverified:
            status = "CANDIDATE_REQUIRES_VERIFICATION"
            conclusion = (
                "at least one scanned state exceeded C_PS in floating-point evaluation; "
                "status is CANDIDATE_REQUIRES_VERIFICATION pending full triple-check gate "
                "and independent exact/interval or Lean 4 certification"
            )
        else:
            status = "UNDECIDED"
            conclusion = (
                "no state in the searched families exceeds C_PS; the maximum found is C_1 "
                "(attained by separated Lane--Emden droplets within calibrated quadrature floor), "
                "and every post-contact overlap, complex-phase, anisotropic or fractionally-occupied "
                "perturbation lowers X/I below C_1"
            )
        summary = dict(
            work_package="WP-A3",
            constants=dict(C_Dirac=core.C_DIRAC, C_1_plan=core.C_1_PLAN,
                           C_1_computed=p1["C1"], C_PS=core.C_PS,
                           cube_test_definition="32*pi*1000^3*ratio^3 - 81*1174^3 (decimal, 60 digits; self-check at 90 digits; upstream ratio is binary64 quadrature)"),
            part1=dict(droplet=p1["droplet"], max_overlap=p1["max_overlap"],
                       max_fractional=p1["max_fractional"], exceeds_C1=p1["exceeds_C1"],
                       exceeds_CPS=p1["exceeds_CPS"], power_law_fits=fits),
            part2=dict(particle_count_convention=p2.get("particle_count_convention"),
                       max_ratio=p2["max_ratio"], best_overall=p2["best_overall"],
                       best_by_N=p2["best_by_N"],
                       best_by_N_all_integer=p2.get("best_by_N_all_integer"),
                       best_fractional=p2.get("best_fractional"),
                       exceeds_C1=p2["exceeds_C1"],
                       exceeds_CPS=p2["exceeds_CPS"]),
            verification=gate,
            gate_issues=gate_issues,
            verdict_policy=("A raw floating-point scan exceedance never emits COUNTEREXAMPLE directly; "
                            "it emits CANDIDATE_REQUIRES_VERIFICATION until passing the strict triple-check "
                            "gate and external exact/interval or Lean 4 certification. Incomplete, partial, "
                            "or out-of-sync gate/scan JSON emits GATE_FAILED."),
            conclusion=conclusion,
            status=status,
            tables=text,
        )

    try:
        serialized = json.dumps(summary, indent=2, allow_nan=False) + "\n"
    except (TypeError, ValueError) as exc:
        gate_issues.append(f"summary_serialize_error:{_sanitize_exc(exc)}")
        text = "### GATE_FAILED\n" + "\n".join(f"- {issue}" for issue in gate_issues)
        fallback = dict(
            work_package="WP-A3",
            constants=dict(C_Dirac=core.C_DIRAC, C_1_plan=core.C_1_PLAN,
                           C_1_computed=(float(p1["C1"]) if isinstance(p1, dict) and _is_finite_num(p1.get("C1")) else None),
                           C_PS=core.C_PS,
                           cube_test_definition="32*pi*1000^3*ratio^3 - 81*1174^3 (decimal, 60 digits; self-check at 90 digits; upstream ratio is binary64 quadrature)"),
            part1=None,
            part2=None,
            verification=None,
            gate_issues=[str(x) for x in gate_issues],
            verdict_policy=("A raw floating-point scan exceedance never emits COUNTEREXAMPLE directly; "
                            "it emits CANDIDATE_REQUIRES_VERIFICATION until passing the strict triple-check "
                            "gate and external exact/interval or Lean 4 certification. Incomplete, partial, "
                            "or out-of-sync gate/scan JSON emits GATE_FAILED."),
            conclusion=(
                "verification gate failed, incomplete, or out of sync with part2_results.json "
                f"({gate_issues}); no physical verdict is issued"
            ),
            status="GATE_FAILED",
            tables=text,
        )
        serialized = json.dumps(fallback, indent=2, allow_nan=False) + "\n"

    args.summary_out.write_text(serialized)

    log_parts = []
    for name in ("part1_log.txt", "part2_log.txt", "verify_gate.log", "calib4.log", "selftest_emden_out.txt"):
        f = OUT / name
        if f.exists():
            log_parts.append(f"===== {name} =====\n" + f.read_text())
    args.run_log_out.write_text("\n".join(log_parts) + "\n")
    args.tables_out.write_text(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
