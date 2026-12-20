#!/usr/bin/env python3
"""Audit and cross-check all Phase 0 W4-5 numerical & symbolic experiment logs."""

import os
import json

LOG_DIR = os.path.join(os.path.dirname(__file__), "..", "logs")


def load(name):
    with open(os.path.join(LOG_DIR, name)) as f:
        return json.load(f)


def main():
    e1 = load("exp1_3d_hk_fredholm.json")
    e2 = load("exp2_3d_obstructions.json")
    e3 = load("exp3_tddft_nonanalytic.json")
    e4 = load("exp4_lattice_counterexample.json")
    e5 = load("exp5_interacting_3d_coulomb.json")

    checks = []

    # 1. Exp 1: Weyl band containment >= 95% for all 3D configs, Newton inversion < 1e-11
    min_weyl = min(r["frac_in_weyl_band"] for r in e1["part1_weyl_and_convergence"])
    checks.append(("Exp1_Weyl_band_ge_95pct", min_weyl >= 0.95, f"min={100*min_weyl:.1f}%"))

    max_newton_res = max(r["final_res_H2"] for r in e1["part3_nonlinear_3d_inversion"])
    all_lip_ok = all(r["bound_satisfied"] for r in e1["part3_nonlinear_3d_inversion"])
    checks.append(("Exp1_3D_Newton_H2_converged", max_newton_res < 1e-11 and all_lip_ok, f"max_res={max_newton_res:.2e}"))

    # 2. Exp 2: Degeneracy gap*||chi|| stability & Gaussian exact null mode
    prods = [r["chi_max_times_gap"] for r in e2["partA_3d_degeneracy_limit"][-3:]]
    checks.append(("Exp2_3D_degeneracy_1_over_gap", max(prods) / min(prods) < 1.05, f"gap*||chi||={prods}"))
    max_null = max(abs(r["chi_L2_null_mode"]) for r in e2["partB_3d_gaussian_basis"])
    checks.append(("Exp2_Gaussian_exact_null_mode", max_null < 1e-15, f"max|null|={max_null:.2e}"))

    # 3. Exp 3: Non-analytic e^{-c/t^2} continuum TDDFT inversion & nonzero response
    inv_errs = [r["rel_err_dv"] for r in e3["partA1_1d_N1_nonanalytic_inversion"] if r["t"] >= 0.15]
    checks.append(("Exp3_SL_inversion_nonanalytic", max(inv_errs) < 2e-6, f"max_rel_err_dv={max(inv_errs):.2e}"))
    drho_2e = e3["partA2_1d_N2_interacting"]["samples"][-1]["drho_L2"]
    drho_3d = e3["partB_3d_continuum"]["samples"][-1]["drho_L2"]
    checks.append(("Exp3_nonzero_2e_and_3D_response", drho_2e > 1e-2 and drho_3d > 1e-3, f"2e={drho_2e:.3e}, 3D={drho_3d:.3e}"))

    # 4. Exp 4: Lattice C^infty non-analytic counterexample
    dz1 = e4["variant1_direct_t0"]["max_density_diff"]
    dz2 = e4["variant2_ground_state_split"]["max_density_diff"]
    dv2 = e4["variant2_ground_state_split"]["max_dv"]
    checks.append(("Exp4_lattice_Cinfty_counterexample", dz1 < 1e-14 and dz2 < 1e-13 and dv2 > 3.0, f"dz1={dz1:.2e}, dz2={dz2:.2e}, dv={dv2:.2f}"))

    # 5. Exp 5: Full-CI interacting 3D Coulomb Weyl band = 100%
    min_weyl_5 = min(r["frac_in_weyl_band"] for r in e5["interacting_3d_coulomb_2e"])
    checks.append(("Exp5_FullCI_3D_Coulomb_Weyl", min_weyl_5 >= 0.99, f"min={100*min_weyl_5:.1f}%"))

    print("W4-5 PHASE 0 VERIFICATION SUMMARY")
    print("-" * 72)
    all_pass = True
    for name, ok, detail in checks:
        status = "PASS" if ok else "FAIL"
        all_pass = all_pass and ok
        print(f"  [{status}] {name:34s} | {detail}")
    print("-" * 72)
    print(f"OVERALL: {'ALL CHECKS PASSED' if all_pass else 'SOME CHECKS FAILED'}")
    raise SystemExit(0 if all_pass else 1)


if __name__ == "__main__":
    main()
