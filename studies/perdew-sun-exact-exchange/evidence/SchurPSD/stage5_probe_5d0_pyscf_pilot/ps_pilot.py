"""Probe 5D-0 runner: calibrate + screen the single-spin 3D Perdew--Sun
exchange ratio across real quantum-chemistry regimes; write strict RFC 8259
PROBE_5D0_RESULT.json with zero personal filesystem paths.

Run:
    OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 \
    PYTHONDONTWRITEBYTECODE=1 python -B ps_pilot.py
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path

import numpy as np
from pyscf import gto, scf

import ps_core as core
import ps_systems as sysb

HERE = Path(__file__).resolve().parent
OUT = HERE / "PROBE_5D0_RESULT.json"
DIRECT_NAO_MAX = 36          # form full int2e for the dual-route X cross-check


def _finite(x):
    if isinstance(x, float) and not math.isfinite(x):
        return None
    return x


def _clean(obj):
    if isinstance(obj, dict):
        return {k: _clean(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_clean(v) for v in obj]
    if isinstance(obj, (np.floating,)):
        return _finite(float(obj))
    if isinstance(obj, (np.integer,)):
        return int(obj)
    if isinstance(obj, (np.bool_,)):
        return bool(obj)
    if isinstance(obj, float):
        return _finite(obj)
    return obj


def run_calibration():
    out = {}
    # (a) single normalized 1s Gaussian primitive (scale invariant)
    rows = []
    for alpha in (0.5, 3.0, 40.0):
        mol = gto.M(atom="H 0 0 0", basis={"H": [[0, [alpha, 1.0]]]},
                    spin=1, verbose=0)
        S = mol.intor("int1e_ovlp")
        P = np.array([[1.0 / S[0, 0]]])
        r = core.eval_state(mol, P, want_direct=True)
        rows.append({"alpha": alpha, "ratio": r["ratio"],
                     "abs_err_vs_exact": abs(r["ratio"] - core.CAL_GAUSSIAN),
                     "X_route_rel_diff": r["X_route_rel_diff"],
                     "I_rel_spread": r["I_rel_spread"], "N_sigma": r["N_sigma"]})
    out["gaussian_primitive"] = {
        "exact_ratio": core.CAL_GAUSSIAN,
        "formula": "2^(-1/2) * (4/3)^(3/2)",
        "max_abs_err": max(x["abs_err_vs_exact"] for x in rows),
        "tol": 1e-10, "pass": max(x["abs_err_vs_exact"] for x in rows) < 1e-10,
        "rows": rows,
    }
    # (b) hydrogen-atom 1s Slater via large Gaussian basis
    mol = gto.M(atom="H 0 0 0", basis="aug-cc-pv5z", spin=1, verbose=0)
    mf = scf.UHF(mol)
    mf.kernel()
    Pa = mf.make_rdm1()[0]
    r = core.eval_state(mol, Pa, want_direct=False)
    out["hydrogen_1s_slater"] = {
        "exact_ratio": core.CAL_H_SLATER, "formula": "(20/27) * pi^(1/3)",
        "exact_X": 5.0 / 16.0, "X_numeric": r["X"],
        "ratio_numeric": r["ratio"],
        "abs_err_vs_exact": abs(r["ratio"] - core.CAL_H_SLATER),
        "tol": 1e-4, "pass": abs(r["ratio"] - core.CAL_H_SLATER) < 1e-4,
        "basis": "aug-cc-pV5Z", "I_rel_spread": r["I_rel_spread"],
        "N_sigma": r["N_sigma"],
    }
    # Decimal cube_test anchors (exact certification harness sanity)
    out["decimal_cube_test"] = {
        "C_PS": core.C_PS, "C_Dirac": core.C_DIRAC, "C_1_ref": core.C_1_REF,
        "formula": "32*pi*1000^3*r^3 - 81*1174^3  (>0 <=> r>C_PS)",
        "at_C_PS": core.cube_test(core.C_PS),
        "at_C_PS_minus_1e_9": core.cube_test(core.C_PS - 1e-9),
        "at_C_PS_plus_1e_9": core.cube_test(core.C_PS + 1e-9),
    }
    return out


# --------------------------------------------------------------------------
# pilot registry: (label, regime, builder-callable)
# --------------------------------------------------------------------------
def build_registry():
    reg = []

    def add(label, regime, fn, want_ring=False):
        reg.append((label, regime, fn, want_ring))

    # --- atoms, alpha channel (UHF), cc-pVDZ (heavy fallback handled below) ---
    atom_spin = [("H", 1), ("He", 0), ("Li", 1), ("Be", 0), ("B", 1), ("C", 2),
                 ("N", 3), ("O", 2), ("F", 1), ("Ne", 0), ("Na", 1),
                 ("Ar", 0), ("Kr", 0)]
    for sym, sp in atom_spin:
        bas = "cc-pvdz"
        add(f"atom_{sym}_alpha", "atom",
            lambda s=sym, p=sp, b=bas: sysb.uhf_state(f"{s} 0 0 0", b, p, 0, "a"))
    # minority (beta) channel for open-shell atoms
    for sym, sp in [("C", 2), ("O", 2), ("N", 3)]:
        add(f"atom_{sym}_beta", "atom_open_shell_beta",
            lambda s=sym, p=sp: sysb.uhf_state(f"{s} 0 0 0", "cc-pvdz", p, 0, "b"))

    # --- stretched H2 (RHF/UHF/CASSCF natural orbitals) ---
    add("H2_R0.74_uhf", "molecule_equilibrium",
        lambda: sysb.uhf_state("H 0 0 0; H 0 0 0.74", "cc-pvdz", 0, 0, "a"))
    add("H2_R2.0_uhf", "stretched_bond",
        lambda: sysb.uhf_state("H 0 0 0; H 0 0 2.0", "cc-pvdz", 0, 0, "a"))
    add("H2_R4.0_uhf", "stretched_bond",
        lambda: sysb.uhf_state("H 0 0 0; H 0 0 4.0", "cc-pvdz", 0, 0, "a"))
    add("H2_R4.0_casscf22", "strong_correlation_fractional",
        lambda: sysb.casscf_natorb_state("H 0 0 0; H 0 0 4.0", "cc-pvdz", 0, 2, 2))

    # --- H2+ (one-electron stretched) ---
    add("H2+_R2.0", "one_electron_stretched",
        lambda: sysb.uhf_state("H 0 0 0; H 0 0 2.0", "cc-pvdz", 1, 1, "a"))
    add("H2+_R4.0", "one_electron_stretched",
        lambda: sysb.uhf_state("H 0 0 0; H 0 0 4.0", "cc-pvdz", 1, 1, "a"))

    # --- N2 (equilibrium + stretched) and MP2 natural orbitals ---
    add("N2_R1.10_uhf", "molecule_equilibrium",
        lambda: sysb.uhf_state("N 0 0 0; N 0 0 1.10", "cc-pvdz", 0, 0, "a"))
    add("N2_R2.50_uhf", "stretched_bond",
        lambda: sysb.uhf_state("N 0 0 0; N 0 0 2.50", "cc-pvdz", 0, 0, "a"))
    add("N2_R2.50_mp2", "stretched_correlated_fractional",
        lambda: sysb.mp2_natorb_state("N 0 0 0; N 0 0 2.50", "cc-pvdz"))

    # --- LiH, Be2 ---
    add("LiH_R1.60_rhf", "molecule_equilibrium",
        lambda: sysb.uhf_state("Li 0 0 0; H 0 0 1.60", "cc-pvdz", 0, 0, "a"))
    add("Be2_R2.45_uhf", "weakly_bound",
        lambda: sysb.uhf_state("Be 0 0 0; Be 0 0 2.45", "cc-pvdz", 0, 0, "a"))
    add("C_casscf44", "atom_fractional",
        lambda: sysb.casscf_natorb_state("C 0 0 0", "cc-pvdz", 2, 4, (3, 1)))

    # --- genuinely complex (broken time-reversal) 1-RDMs ---
    add("complex_C_pplus", "complex_broken_TRS",
        lambda: sysb.complex_atom_pplus("C", "cc-pvdz", 2, False), want_ring=True)
    add("complex_O_pplus_pz", "complex_broken_TRS",
        lambda: sysb.complex_atom_pplus("O", "cc-pvdz", 2, True), want_ring=True)
    add("complex_Ne_pplus_pz", "complex_broken_TRS",
        lambda: sysb.complex_atom_pplus("Ne", "cc-pvdz", 0, True), want_ring=True)
    add("complex_H3ring_eplus", "complex_broken_TRS_ring",
        lambda: sysb.complex_h3_ring(1.0, "sto-3g"), want_ring=True)
    return reg


def run_pilot():
    records = []
    for label, regime, fn, want_ring in build_registry():
        t0 = time.time()
        rec = {"label": label, "regime": regime}
        try:
            mol, P, meta = fn()
            want_direct = (mol.nao <= DIRECT_NAO_MAX)
            r = core.eval_state(mol, P, want_direct=want_direct, want_ring=want_ring)
            rec.update(meta)
            rec.update(r)
            rec["nao"] = int(mol.nao)
            rec["basis"] = str(mol.basis) if isinstance(mol.basis, str) else "custom"
            rec["status"] = "ok"
        except Exception as exc:                       # keep the pilot robust
            rec["status"] = "error"
            rec["error"] = f"{type(exc).__name__}: {exc}"
        rec["runtime_s"] = round(time.time() - t0, 3)
        records.append(rec)
        tag = rec.get("verdict", rec["status"])
        rr = rec.get("ratio")
        print(f"[{rec['runtime_s']:6.2f}s] {label:28s} "
              f"ratio={rr if rr is None else round(rr, 6)!s:>10}  {tag}")
    return records


def summarize(cal, records):
    ok = [r for r in records if r["status"] == "ok" and r.get("ratio") is not None]
    ratios = [(r["ratio"], r["label"]) for r in ok]
    ratios.sort(reverse=True)
    any_exceed = any(r["verdict"] == "CANDIDATE_REQUIRES_VERIFICATION" for r in ok)
    xrd = [r["X_route_rel_diff"] for r in ok if "X_route_rel_diff" in r]
    spreads = [r["I_rel_spread"] for r in ok]
    occ_viol = [r["label"] for r in ok
                if r.get("occ_min", 0) < -1e-6 or r.get("occ_max", 0) > 1.0 + 1e-6]
    complex_ok = [r["label"] for r in records
                  if r.get("genuinely_complex") is True]
    return {
        "n_states": len(records), "n_ok": len(ok),
        "highest_ratio": ratios[0][0] if ratios else None,
        "highest_ratio_label": ratios[0][1] if ratios else None,
        "top5_ratios": [{"label": l, "ratio": v} for v, l in ratios[:5]],
        "C_PS": core.C_PS, "C_1_ref": core.C_1_REF,
        "margin_highest_to_C_PS": (core.C_PS - ratios[0][0]) if ratios else None,
        "margin_highest_to_C_1": (core.C_1_REF - ratios[0][0]) if ratios else None,
        "any_ratio_exceeds_C_PS": any_exceed,
        "overall_verdict": ("CANDIDATE_REQUIRES_VERIFICATION" if any_exceed
                            else "NO_EXCEEDANCE_ALL_BELOW_C_PS"),
        "max_X_route_rel_diff": max(xrd) if xrd else None,
        "max_I_rel_spread": max(spreads) if spreads else None,
        "occupation_bound_violations": occ_viol,
        "genuinely_complex_states": complex_ok,
        "calibration_all_pass": bool(
            cal["gaussian_primitive"]["pass"] and cal["hydrogen_1s_slater"]["pass"]),
    }


def main():
    t0 = time.time()
    cal = run_calibration()
    print("--- calibration done; screening pilot states ---")
    records = run_pilot()
    summary = summarize(cal, records)
    doc = {
        "probe": "W4-1B Stage 5 Probe 5D-0",
        "title": "PySCF 2.15.1 calibrated real-3D single-spin Perdew-Sun "
                 "exchange-ratio pilot",
        "schema_version": "5d0.1",
        "quantities": {
            "X": "1/2 Tr(P K[P]) exchange functional of the single-spin 1-RDM",
            "I": "int rho_sigma^{4/3} dx",
            "ratio": "X/I", "bound": "C_PS = (1174/1000)*(3/4)*(6/pi)^{1/3}",
        },
        "constants": {"C_PS": core.C_PS, "C_Dirac": core.C_DIRAC,
                      "C_1_ref": core.C_1_REF},
        "verdict_discipline": "ratio>=C_PS => CANDIDATE_REQUIRES_VERIFICATION "
                              "(never COUNTEREXAMPLE without independent double "
                              "route + 60-digit Decimal cube_test + external "
                              "exact certification)",
        "env": {"pyscf": "2.15.1", "threads": 2, "device": "cpu"},
        "calibration": cal,
        "summary": summary,
        "states": records,
        "total_runtime_s": round(time.time() - t0, 2),
    }
    OUT.write_text(json.dumps(_clean(doc), ensure_ascii=False, indent=2,
                              allow_nan=False) + "\n")
    print(f"\nwrote {OUT.name}  (total {doc['total_runtime_s']}s)")
    print(f"highest ratio = {summary['highest_ratio']} "
          f"[{summary['highest_ratio_label']}]  verdict={summary['overall_verdict']}")


if __name__ == "__main__":
    main()
