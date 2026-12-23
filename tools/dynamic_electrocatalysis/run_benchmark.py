"""Run the full dynamic-electrocatalysis benchmark pipeline.

Steps:
1. CO2RR/HER 5-species periodic shooting scan (frequency x duty + potential
   window scan + Radau/BDF validation).
2. D1-D8 experimental atlas (JSON/CSV/Markdown).
3. Publication figures (300 dpi PNG + vector PDF).
4. CLI self-test.
5. Write ``benchmark_summary.json`` and regenerate the Markdown report with the
   CO2RR scan summary included.

All outputs go to ``--output-dir`` (default ``./exp_benchmark``); the
repository itself is not modified by running this script.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

from . import co2rr_periodic, exp_atlas, figures, pulsed_design_calculator


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=str, default=str(Path.cwd() / "exp_benchmark"))
    parser.add_argument("--quick", action="store_true",
                        help="smaller CO2RR scan grid for a quick self-check")
    args = parser.parse_args(argv)
    out = Path(args.output_dir)
    out.mkdir(parents=True, exist_ok=True)

    # 1. CO2RR/HER periodic scan
    scan_argv = ["--output-dir", str(out)]
    if args.quick:
        scan_argv.append("--quick")
    print("[1/5] CO2RR/HER periodic shooting scan ...", flush=True)
    rc = co2rr_periodic.main(scan_argv)
    if rc != 0:
        print("co2rr_periodic failed", file=sys.stderr)
        return rc
    scan_path = out / "co2rr_periodic_scan.json"
    with open(scan_path, encoding="utf-8") as fh:
        scan = json.load(fh)

    # 2. D1-D8 atlas
    print("[2/5] D1-D8 experimental atlas ...", flush=True)
    rc = exp_atlas.main(["--output-dir", str(out), "--co2rr-scan", str(scan_path)])
    if rc != 0:
        print("exp_atlas failed", file=sys.stderr)
        return rc

    # 3. Figures
    print("[3/5] Publication figures ...", flush=True)
    rc = figures.main(["--output-dir", str(out), "--scan-json", str(scan_path)])
    if rc != 0:
        print("figures failed", file=sys.stderr)
        return rc

    # 4. CLI self-test
    print("[4/5] pulsed_design_calculator self-test ...", flush=True)
    rc = pulsed_design_calculator.main(["--self-test"])
    if rc != 0:
        print("pulsed_design_calculator self-test failed", file=sys.stderr)
        return rc

    # 5. Summary + report regeneration
    print("[5/5] Summary ...", flush=True)
    val = scan["validation"]
    checks = {
        "co2rr_all_periodic_residuals_below_1e-9": bool(scan["all_converged"]),
        "co2rr_max_periodic_residual": float(scan["max_periodicity_residual"]),
        "co2rr_bdf_subgrid_max_residual": float(
            val["bdf_subgrid_check"]["max_periodicity_residual_bdf"]),
        "co2rr_bdf_best_residual": float(
            val["best_point_bdf"]["periodicity_residual_bdf"]),
        "co2rr_radau_best_residual": float(
            val["best_point_radau"]["periodicity_residual_radau"]),
        "fast_limit_abs_diff": float(val["fast_limit_T_1e-6"]["abs_diff"]),
        "slow_limit_abs_diff": float(val["slow_limit_T_1e6"]["abs_diff"]),
        "cli_self_test": "PASS",
        "figures": {
            stem: {
                "png": str(out / f"{stem}.png"),
                "pdf": str(out / f"{stem}.pdf"),
                "png_exists": (out / f"{stem}.png").is_file(),
                "pdf_exists": (out / f"{stem}.pdf").is_file(),
            }
            for stem in ("fig1_envelope_vs_resonance",
                         "fig2_d2_capacitive_atlas",
                         "fig3_co2rr_her_selectivity_map")
        },
    }
    checks["all_periodic_residuals_below_1e-9"] = bool(
        checks["co2rr_all_periodic_residuals_below_1e-9"]
        and checks["co2rr_bdf_subgrid_max_residual"] < 1e-9
        and checks["co2rr_bdf_best_residual"] < 1e-9
        and checks["co2rr_radau_best_residual"] < 1e-9)
    checks["all_figures_exist"] = bool(all(
        v["png_exists"] and v["pdf_exists"] for v in checks["figures"].values()))
    with open(out / "benchmark_summary.json", "w", encoding="utf-8") as fh:
        json.dump({
            "checks": checks,
            "co2rr_best_point": scan["best_point"],
            "co2rr_finite_frequency_check": scan["finite_frequency_check"],
            "co2rr_FE_static_max_window": scan["FE_static_max_window"],
            "co2rr_FE_fast_at_delta_0p5": scan["FE_fast_at_delta_0p5"],
            "co2rr_FE_slow_at_delta_0p5": scan["FE_slow_at_delta_0p5"],
            "files": sorted(p.name for p in out.iterdir() if p.is_file()),
        }, fh, indent=2)
    # regenerate report with CO2RR scan summary
    exp_atlas.main(["--output-dir", str(out), "--co2rr-scan", str(scan_path)])
    print("benchmark summary:", json.dumps(checks, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
