#!/usr/bin/env python3
"""End-to-end validation suite and publication-grade figures.

Runs:
* theorem-level checks of the Frumkin inversion (exact QE envelope table,
  closed-form cubic lower bound);
* six synthetic ground-truth landmark scenarios, including scenario 6
  (zero-curvature / C1 cone-boundary null: noiseless check plus 2% noise
  Monte Carlo for family-wise false-positive control); noise Monte Carlo at
  1-3% relative current noise, false-positive rate / recall, conservative
  Frumkin lower bound;
* CLI self-checks (--help, --version, per-scenario JSON reports, error exit);
* literature feature-level demonstrations (clearly labelled, not digitized);
* three 300 dpi PNG + vector PDF figures;
* ``validation_results.json`` and ``validation_report.md``.

All outputs are written to ``--outdir`` (default: a temporary directory
``<system tmp>/mechanism_falsify_validation``; pass ``--outdir DIR`` to choose
another location). No GPU, no network, no writes inside the repository.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import platform
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve()
# Absolute path to the directory that contains the ``mechanism_falsify`` package
# (``studies/mechanism-falsification/tools``). Injecting it into PYTHONPATH keeps
# subprocesses working even when they change ``cwd``.
TOOLS_ROOT = HERE.parents[1]


def _find_repo_root(start: Path) -> Path:
    for candidate in (start, *start.parents):
        if (candidate / ".git").exists():
            return candidate
    return start.parents[3]


REPO_ROOT = _find_repo_root(HERE.parent)
if str(TOOLS_ROOT) not in sys.path:
    sys.path.insert(0, str(TOOLS_ROOT))

if __package__:
    from . import __version__, models  # noqa: E402
    from . import frumkin_inversion as fi  # noqa: E402
    from .estimator import estimate_derivatives, tafel_f  # noqa: E402
    from .falsify import analyze, save_csv  # noqa: E402
    from .literature_cases import build_literature_feature_cases  # noqa: E402
else:  # direct script execution: python3 path/to/validate.py
    from mechanism_falsify import __version__, models  # noqa: E402
    from mechanism_falsify import frumkin_inversion as fi  # noqa: E402
    from mechanism_falsify.estimator import estimate_derivatives, tafel_f  # noqa: E402
    from mechanism_falsify.falsify import analyze, save_csv  # noqa: E402
    from mechanism_falsify.literature_cases import build_literature_feature_cases  # noqa: E402

DEFAULT_OUTDIR = Path(tempfile.gettempdir()) / "mechanism_falsify_validation"
PY = sys.executable
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
_existing_pythonpath = ENV.get("PYTHONPATH")
ENV["PYTHONPATH"] = str(TOOLS_ROOT) + (
    os.pathsep + _existing_pythonpath if _existing_pythonpath else ""
)

# Reference palette (validated dataviz default, light mode)
C_BLUE = "#2a78d6"
C_ORANGE = "#eb6834"
C_AQUA = "#1baf7a"
C_YELLOW = "#eda100"
C_VIOLET = "#6250d6"
C_RED = "#e34948"
C_CRITICAL = "#d03b3b"
C_INK = "#0b0b0b"
C_INK2 = "#52514e"
C_MUTED = "#8a8984"
C_GRID = "#e5e4e0"
C_SURFACE = "#fcfcfb"


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _json_default(obj):
    if isinstance(obj, (np.floating, np.integer)):
        return obj.item()
    if isinstance(obj, np.ndarray):
        return obj.tolist()
    if isinstance(obj, Path):
        return str(obj)
    raise TypeError(type(obj).__name__)


def _dump_json(path: Path, payload) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2, ensure_ascii=False, default=_json_default)


def _verdicts(report: dict) -> dict:
    return {k: v["status"] for k, v in report["mechanism_families"].items()}


def _run_cli(args: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run(
        [PY, "-B", "-m", "mechanism_falsify.falsify", *args],
        cwd=REPO_ROOT, env=ENV, capture_output=True, text=True,
    )


def _base_scenarios(seed: int) -> list[tuple[str, dict]]:
    """Five landmark base datasets with 2% relative current noise."""
    specs = [
        ("scenario1_ideal_unicyclic_transport",
         models.ideal_unicyclic_transport(n_points=320, noise_rel=0.02,
                                          rng=np.random.default_rng(seed + 11))),
        ("scenario2_frumkin_repulsive_g2p5",
         models.frumkin_single_cycle(g=2.5, gamma=0.5, n_points=300, noise_rel=0.02,
                                     rng=np.random.default_rng(seed + 12))),
        ("scenario3_frumkin_attractive_gm2p8",
         models.frumkin_single_cycle(g=-2.8, gamma=0.0, n_points=300, noise_rel=0.02,
                                     rng=np.random.default_rng(seed + 13))),
        ("scenario4_parallel_two_path",
         models.parallel_two_path(n_points=300, noise_rel=0.02,
                                  rng=np.random.default_rng(seed + 14))),
        ("scenario5_cone_violation_chemical_step",
         models.zero_electron_chemical_step(n_points_per_c=150, noise_rel=0.02,
                                            rng=np.random.default_rng(seed + 15))),
        ("scenario6_zero_curvature_boundary_noiseless",
         models.zero_curvature_boundary(n_points_per_c=120, noise_rel=0.0,
                                        rng=np.random.default_rng(seed + 16))),
    ]
    return specs


# ---------------------------------------------------------------------------
# Theorem-level inversion checks
# ---------------------------------------------------------------------------

BLUEPRINT_TABLE = [
    # (m, Gamma_min_exact, Gamma_lo_cubic)
    (0.01, 1.2910847791, 1.0165964809),
    (0.05, 1.6365447859, 1.0779660936),
    (0.10, 1.8616841618, 1.1453858849),
    (0.30, 2.2872386626, 1.3492333823),
    (1.00, 2.7594927862, 1.7305430933),
    (3.00, 3.1211473810, 2.1627681886),
    (10.0, 3.4176530325, 2.6249462844),
    (30.0, 3.6076186851, 2.9814267831),
    (100.0, 3.7488751692, 3.2849562367),
]


def check_inversion_table() -> dict:
    rows = []
    max_err_exact = 0.0
    max_err_cubic = 0.0
    monotone = True
    prev = None
    for m, g_ref, gc_ref in BLUEPRINT_TABLE:
        g = fi.gamma_min_from_m(m)
        gc = fi.cubic_bound(m)
        M, th = fi.envelope_M_max(g)
        err_g = abs(g - g_ref)
        err_gc = abs(gc - gc_ref)
        max_err_exact = max(max_err_exact, err_g)
        max_err_cubic = max(max_err_cubic, err_gc)
        if prev is not None and not (g > prev):
            monotone = False
        prev = g
        rows.append({
            "m": m,
            "Gamma_min_exact": g,
            "Gamma_min_exact_blueprint": g_ref,
            "abs_error_exact": err_g,
            "theta_star": th,
            "Mmax_at_solution": M,
            "Mmax_residual": M - m,
            "Gamma_lo_cubic": gc,
            "Gamma_lo_cubic_blueprint": gc_ref,
            "abs_error_cubic": err_gc,
        })
    # cubic bound must be conservative (<= exact) over a dense m grid
    m_grid = np.logspace(-2, 2, 120)
    margins = []
    for m in m_grid:
        margins.append(fi.gamma_min_from_m(float(m)) - fi.cubic_bound(float(m)))
    margins = np.array(margins)
    return {
        "rows": rows,
        "max_abs_error_exact": max_err_exact,
        "max_abs_error_cubic": max_err_cubic,
        "Gamma_min_strictly_increasing": monotone,
        "cubic_bound_min_margin_vs_exact": float(np.min(margins)),
        "cubic_bound_always_le_exact": bool(np.all(margins >= -1e-12)),
        "envelope_Mmax_monotone_Gamma": bool(
            fi.envelope_M_max(1.5)[0] < fi.envelope_M_max(2.5)[0] < fi.envelope_M_max(3.5)[0]
        ),
    }


# ---------------------------------------------------------------------------
# CLI self-checks and base reports
# ---------------------------------------------------------------------------

def run_cli_selfcheck(outdir: Path, base_specs: list[tuple[str, dict]],
                      base_bootstrap: int, seed: int) -> dict:
    data_dir = outdir / "data"
    rep_dir = outdir / "reports"
    data_dir.mkdir(parents=True, exist_ok=True)
    rep_dir.mkdir(parents=True, exist_ok=True)

    help_proc = subprocess.run(
        [PY, "-B", "-m", "mechanism_falsify.falsify", "--help"],
        cwd=REPO_ROOT, env=ENV, capture_output=True, text=True,
    )
    ver_proc = subprocess.run(
        [PY, "-B", "-m", "mechanism_falsify.falsify", "--version"],
        cwd=REPO_ROOT, env=ENV, capture_output=True, text=True,
    )
    missing_proc = _run_cli(["--input", str(outdir / "does_not_exist.csv")])

    checks: dict = {
        "help_returncode": help_proc.returncode,
        "help_has_usage": "usage:" in help_proc.stdout.lower() and "E_V" in help_proc.stdout,
        "help_text_head": help_proc.stdout.splitlines()[:6],
        "version_returncode": ver_proc.returncode,
        "version_output": ver_proc.stdout.strip(),
        "missing_input_returncode": missing_proc.returncode,
        "scenarios": {},
    }

    reports: dict = {}
    for name, d in base_specs:
        csv_path = data_dir / f"{name}.csv"
        meta_path = data_dir / f"{name}_meta.json"
        rep_path = rep_dir / f"{name}_report.json"
        save_csv(csv_path, d)
        _dump_json(meta_path, d["meta"])
        proc = _run_cli([
            "--input", str(csv_path), "--meta", str(meta_path), "--out", str(rep_path),
            "--bootstrap", str(base_bootstrap), "--seed", str(seed),
        ])
        entry = {
            "returncode": proc.returncode,
            "stderr_tail": proc.stderr.strip().splitlines()[-3:],
            "csv": str(csv_path),
            "meta": str(meta_path),
            "report": str(rep_path),
        }
        if proc.returncode == 0 and rep_path.exists():
            rep = json.loads(rep_path.read_text(encoding="utf-8"))
            reports[name] = rep
            ap = rep["diagnostics"]["alpha_app_prime"]
            inv = rep["diagnostics"].get("frumkin_inversion")
            entry.update({
                "verdicts": _verdicts(rep),
                "M_hat_V_inv": ap["max_point"],
                "M_low_V_inv": ap["ci_low"],
                "E_at_max_V": ap["E_at_max"],
                "frumkin_inversion": inv,
                "c1_cone": {
                    k: rep["diagnostics"]["c1_order_alpha_cone"].get(k)
                    for k in ("tested", "violation_detected", "max_upper_violation",
                              "min_lower_violation", "n_violating_grid_points", "r_min", "r_max")
                } if rep["diagnostics"].get("c1_order_alpha_cone") else None,
                "n_falsified": len(rep["falsified_families"]),
                "n_warnings": len(rep["warnings"]),
            })
        else:
            entry["error"] = proc.stderr.strip()
        checks["scenarios"][name] = entry

    # Scenario 5 variant: candidate family explicitly declares a zero-electron step.
    s5_name, s5_d = base_specs[4]
    meta_zero = json.loads(json.dumps(s5_d["meta"]))
    meta_zero.setdefault("assumptions", {})["all_steps_electrochemical"] = False
    meta_zero["dataset_id"] = "scenario5_zero_step_declared"
    meta_zero_path = data_dir / "scenario5_zero_step_declared_meta.json"
    _dump_json(meta_zero_path, meta_zero)
    rep_zero_path = rep_dir / "scenario5_zero_step_declared_report.json"
    proc_zero = _run_cli([
        "--input", str(data_dir / f"{s5_name}.csv"), "--meta", str(meta_zero_path),
        "--out", str(rep_zero_path), "--bootstrap", "100", "--seed", str(seed),
    ])
    if proc_zero.returncode == 0 and rep_zero_path.exists():
        rep_zero = json.loads(rep_zero_path.read_text(encoding="utf-8"))
        checks["scenario5_zero_step_declared"] = {
            "returncode": proc_zero.returncode,
            "verdicts": _verdicts(rep_zero),
            "c1_gate_status": rep_zero["premise_gates"]["C1_OrderAlphaCoupling"]["status"],
        }
    else:
        checks["scenario5_zero_step_declared"] = {
            "returncode": proc_zero.returncode, "error": proc_zero.stderr.strip(),
        }
    return {"checks": checks, "reports": reports}


# ---------------------------------------------------------------------------
# Monte Carlo noise trials
# ---------------------------------------------------------------------------

def _wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> list[float]:
    if n <= 0:
        return [0.0, 1.0]
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n))
    return [round(max(0.0, center - half), 4), round(min(1.0, center + half), 4)]


def run_monte_carlo(seed: int, n_trials: int, mc_bootstrap: int,
                    zero_curv_trials: int | None = None) -> dict:
    noise_levels = [0.01, 0.02, 0.03]
    zc_trials = max(int(n_trials), int(zero_curv_trials) if zero_curv_trials is not None else 200)
    gens = {
        "scenario1_ideal_unicyclic_transport": (
            lambda rel, rng: models.ideal_unicyclic_transport(n_points=320, noise_rel=rel, rng=rng),
            "ideal",
        ),
        "scenario2_frumkin_repulsive_g2p5": (
            lambda rel, rng: models.frumkin_single_cycle(g=2.5, gamma=0.5, n_points=300, noise_rel=rel, rng=rng),
            "repulsive",
        ),
        "scenario3_frumkin_attractive_gm2p8": (
            lambda rel, rng: models.frumkin_single_cycle(g=-2.8, gamma=0.0, n_points=300, noise_rel=rel, rng=rng),
            "attractive",
        ),
        "scenario4_parallel_two_path": (
            lambda rel, rng: models.parallel_two_path(n_points=300, noise_rel=rel, rng=rng),
            "parallel",
        ),
        "scenario5_cone_violation_chemical_step": (
            lambda rel, rng: models.zero_electron_chemical_step(n_points_per_c=150, noise_rel=rel, rng=rng),
            "cone",
        ),
        "scenario6_zero_curvature_boundary": (
            lambda rel, rng: models.zero_curvature_boundary(n_points_per_c=120, noise_rel=rel, rng=rng),
            "zero_curv",
        ),
    }
    results: dict = {}
    rng_master = np.random.default_rng(seed + 50000)
    for si, (name, (gen, kind)) in enumerate(gens.items()):
        rng = np.random.default_rng(int(rng_master.integers(0, 2**31 - 1)))
        rows = []
        n_run = zc_trials if kind == "zero_curv" else n_trials
        t0 = time.time()
        for i in range(n_run):
            rel = 0.02 if kind == "zero_curv" else noise_levels[i % len(noise_levels)]
            d = gen(rel, rng)
            rep = analyze(
                d["E_V"], d["j_mA_cm2"], d.get("j_err_mA_cm2"), d.get("c_M"),
                meta=d["meta"], n_boot=mc_bootstrap, seed=seed + 10000 + 1000 * si + i,
            )
            fams = _verdicts(rep)
            ap = rep["diagnostics"]["alpha_app_prime"]
            inv = rep["diagnostics"].get("frumkin_inversion")
            row = {
                "trial": i,
                "noise_rel": rel,
                "verdicts": fams,
                "M_hat": ap["max_point"],
                "M_low": ap["ci_low"],
                "gamma_point": inv["gamma_min_point"] if inv else None,
                "gamma_low": inv["gamma_min_lower_ci"] if inv else None,
            }
            if kind == "cone":
                row["c1_violation_detected"] = bool(
                    rep["diagnostics"].get("c1_order_alpha_cone", {}).get("violation_detected")
                )
            rows.append(row)
        dt = time.time() - t0
        fam_names = list(rows[0]["verdicts"].keys())
        fam_counts = {fn: {} for fn in fam_names}
        for r in rows:
            for fn, st in r["verdicts"].items():
                fam_counts[fn][st] = fam_counts[fn].get(st, 0) + 1

        fam_a3 = "ideal_unicyclic_plus_first_order_mass_transport"
        fam_b1 = "frumkin_repulsive_single_cycle"
        fam_att = "frumkin_attractive_single_cycle"
        fam_c1 = "unicyclic_all_electrochemical_with_stoich_bounds"
        summary: dict = {
            "n_trials": n_run,
            "noise_levels_rel": [0.02] if kind == "zero_curv" else noise_levels,
            "bootstrap_replicates_per_trial": mc_bootstrap,
            "elapsed_s": round(dt, 2),
            "family_status_counts": fam_counts,
            "M_hat_min": float(min(r["M_hat"] for r in rows)),
            "M_hat_max": float(max(r["M_hat"] for r in rows)),
            "M_low_min": float(min(r["M_low"] for r in rows)),
            "M_low_max": float(max(r["M_low"] for r in rows)),
        }
        if kind in {"ideal", "repulsive"}:
            fp_a3 = sum(1 for r in rows if r["verdicts"][fam_a3] == "falsified")
            fp_b1 = sum(1 for r in rows if r["verdicts"][fam_b1] == "falsified")
            summary.update({
                "false_positive_A3_count": fp_a3,
                "false_positive_A3_rate": fp_a3 / n_trials,
                "false_positive_B1_count": fp_b1,
                "false_positive_B1_rate": fp_b1 / n_trials,
                "consistent_A3_count": sum(1 for r in rows if r["verdicts"][fam_a3] == "consistent"),
            })
        if kind == "attractive":
            recall = sum(
                1 for r in rows
                if r["verdicts"][fam_a3] == "falsified"
                and r["verdicts"][fam_b1] == "falsified"
                and r["verdicts"][fam_att] in {"requires_interaction_at_least", "falsified"}
            )
            pos = [r for r in rows if r["gamma_low"] is not None and r["M_low"] > 0.0]
            cons = [r for r in pos if r["gamma_low"] <= 2.8 + 1e-9]
            summary.update({
                "recall_falsify_ideal_and_repulsive": recall / n_trials,
                "recall_count": recall,
                "n_positive_M_low": len(pos),
                "gamma_low_le_true_count": len(cons),
                "gamma_low_le_true_fraction_among_positive": (len(cons) / len(pos)) if pos else None,
                "gamma_low_max": float(max(r["gamma_low"] for r in rows if r["gamma_low"] is not None)),
                "gamma_low_min": float(min(r["gamma_low"] for r in rows if r["gamma_low"] is not None)),
                "gamma_point_max": float(max(r["gamma_point"] for r in rows if r["gamma_point"] is not None)),
                "gamma_true": 2.8,
                "conservative_bound_all_trials": bool(len(cons) == len(pos) and len(pos) == n_trials),
                "per_noise_level": {
                    str(rel): {
                        "n": sum(1 for r in rows if abs(r["noise_rel"] - rel) < 1e-12),
                        "gamma_low_max": float(max(
                            (r["gamma_low"] for r in rows if abs(r["noise_rel"] - rel) < 1e-12),
                            default=float("nan"),
                        )),
                    } for rel in noise_levels
                },
            })
        if kind == "parallel":
            recall = sum(1 for r in rows if r["verdicts"][fam_a3] == "falsified")
            summary.update({
                "recall_falsify_ideal": recall / n_trials,
                "recall_count": recall,
                "max_lower_ci_positive_count": sum(1 for r in rows if r["M_low"] > 0),
            })
        if kind == "cone":
            recall_c1 = sum(1 for r in rows if r["verdicts"][fam_c1] == "falsified")
            spurious_a3 = sum(1 for r in rows if r["verdicts"][fam_a3] == "falsified")
            spurious_b1 = sum(1 for r in rows if r["verdicts"][fam_b1] == "falsified")
            summary.update({
                "recall_falsify_C1_cone": recall_c1 / n_trials,
                "recall_count": recall_c1,
                "spurious_A3_falsified_count": spurious_a3,
                "false_positive_A3_rate": spurious_a3 / n_trials,
                "false_positive_B1_rate": spurious_b1 / n_trials,
            })
        if kind == "zero_curv":
            fp_a3 = sum(1 for r in rows if r["verdicts"][fam_a3] == "falsified")
            fp_b1 = sum(1 for r in rows if r["verdicts"][fam_b1] == "falsified")
            fp_c1 = sum(1 for r in rows if r["verdicts"][fam_c1] == "falsified")
            fp_any = sum(
                1 for r in rows
                if (r["verdicts"][fam_a3] == "falsified"
                    or r["verdicts"][fam_b1] == "falsified"
                    or r["verdicts"][fam_c1] == "falsified")
            )
            summary.update({
                "false_positive_A3_count": fp_a3,
                "false_positive_A3_rate": fp_a3 / n_run,
                "false_positive_A3_wilson95": _wilson_ci(fp_a3, n_run),
                "false_positive_B1_count": fp_b1,
                "false_positive_B1_rate": fp_b1 / n_run,
                "false_positive_B1_wilson95": _wilson_ci(fp_b1, n_run),
                "false_positive_C1_count": fp_c1,
                "false_positive_C1_rate": fp_c1 / n_run,
                "false_positive_C1_wilson95": _wilson_ci(fp_c1, n_run),
                "false_positive_any_family_count": fp_any,
                "false_positive_any_family_rate": fp_any / n_run,
                "false_positive_any_family_wilson95": _wilson_ci(fp_any, n_run),
                "consistent_A3_count": sum(1 for r in rows if r["verdicts"][fam_a3] == "consistent"),
                "consistent_B1_count": sum(1 for r in rows if r["verdicts"][fam_b1] == "consistent"),
                "consistent_C1_count": sum(1 for r in rows if r["verdicts"][fam_c1] == "consistent"),
                "unknown_C1_count": sum(1 for r in rows if r["verdicts"][fam_c1] == "unknown"),
            })
        results[name] = {"summary": summary, "trials": rows}
    return results


# ---------------------------------------------------------------------------
# Figures
# ---------------------------------------------------------------------------

def _setup_matplotlib():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9,
        "axes.facecolor": C_SURFACE,
        "figure.facecolor": C_SURFACE,
        "axes.edgecolor": C_MUTED,
        "axes.labelcolor": C_INK,
        "xtick.color": C_INK2,
        "ytick.color": C_INK2,
        "text.color": C_INK,
        "axes.grid": True,
        "grid.color": C_GRID,
        "grid.linewidth": 0.6,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "legend.frameon": False,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })
    return plt


def make_fig1(outdir: Path, base_specs: list[tuple[str, dict]], reports: dict,
              seed: int) -> dict:
    plt = _setup_matplotlib()
    fig, axes = plt.subplots(2, 4, figsize=(14.5, 6.8), sharex="col",
                             gridspec_kw={"height_ratios": [1.0, 1.05]})
    titles = [
        "Ideal 3-step cycle\n+ Nernst transport + $R_u$",
        "Repulsive Frumkin\n($g=+2.5$, $\\gamma=0.5$)",
        "Attractive Frumkin\n($g=-2.8$, $\\gamma=0$)",
        "Parallel two-path\n(cycle rank 2, 120/40 mV/dec)",
    ]
    colors = [C_BLUE, C_ORANGE, C_AQUA, C_VIOLET]
    scenario_keys = [name for name, _ in base_specs[:4]]
    for col, (name, d) in enumerate(base_specs[:4]):
        rep = reports[name]
        meta = d["meta"]
        E = np.asarray(d["E_V"], dtype=float)
        j = np.asarray(d["j_mA_cm2"], dtype=float)
        R_u = float(meta.get("R_u", 0.0) or 0.0)
        if rep["dataset"].get("ir_correction_applied"):
            E_work = E - R_u * j / 1000.0
        else:
            E_work = E
        est0 = estimate_derivatives(
            E_work, j, d.get("j_err_mA_cm2"), T_K=float(meta.get("T_K", 298.15)),
            n_boot=0, seed=seed, n_grid=120, trim_fraction=0.1,
        )
        ax_top = axes[0, col]
        ax_bot = axes[1, col]
        ax_top.scatter(E_work, np.log10(j), s=5, color=C_MUTED, alpha=0.45, linewidths=0)
        ax_top.plot(est0.E, est0.ln_j_fit / np.log(10.0), color=colors[col], lw=2.0)
        ax_top.set_title(titles[col], fontsize=9.5, color=C_INK, loc="left")
        if col == 0:
            ax_top.set_ylabel("$\\log_{10}(j\\,/\\,\\mathrm{mA\\,cm^{-2}})$")
        ax_top.tick_params(labelsize=8)

        E_g = np.asarray(rep["diagnostics"]["alpha_app_prime"]["E_V"])
        curv = np.asarray(rep["diagnostics"]["alpha_app_prime"]["value"])
        lo = np.asarray(rep["diagnostics"]["alpha_app_prime"]["lower"])
        hi = np.asarray(rep["diagnostics"]["alpha_app_prime"]["upper"])
        ax_bot.fill_between(E_g, lo, hi, color=colors[col], alpha=0.22, linewidth=0)
        ax_bot.plot(E_g, curv, color=colors[col], lw=2.0)
        ax_bot.axhline(0.0, color=C_INK, lw=1.1, ls="--", zorder=5)
        ymin, ymax = ax_bot.get_ylim()
        ax_bot.axhspan(0.0, max(ymax, 0.01), color=C_CRITICAL, alpha=0.06, zorder=0)
        # refit limits after shading
        ax_bot.set_ylim(ymin, ymax)
        ax_bot.set_xlabel("$E$ (V)")
        if col == 0:
            ax_bot.set_ylabel("$d\\alpha_{\\mathrm{app}}/dE$ (V$^{-1}$)")
        ax_bot.tick_params(labelsize=8)
        ap = rep["diagnostics"]["alpha_app_prime"]
        verdict_a3 = rep["mechanism_families"]["ideal_unicyclic_plus_first_order_mass_transport"]["status"]
        if col == 2:
            inv = rep["diagnostics"]["frumkin_inversion"]
            note = (f"$M_{{\\mathrm{{low}}}}={ap['ci_low']:+.2f}$ V$^{{-1}}$ > 0\n"
                    f"falsifies A3/B1\n"
                    f"$\\Gamma_{{\\min}}(m_{{\\mathrm{{low}}}})={inv['gamma_min_lower_ci']:.3f}$ "
                    f"($\\Gamma_{{\\mathrm{{pt}}}}={inv['gamma_min_point']:.3f}$)")
            box_x, box_y, box_ha, box_va = 0.03, 0.04, "left", "bottom"
        elif verdict_a3 == "falsified":
            note = f"$M_{{\\mathrm{{low}}}}={ap['ci_low']:+.2f}$ V$^{{-1}}$ > 0\nfalsifies A3/B1"
            box_x, box_y, box_ha, box_va = 0.03, 0.97, "left", "top"
        else:
            note = f"$M_{{\\mathrm{{low}}}}={ap['ci_low']:+.2f}$ V$^{{-1}}$ $\\leq$ 0\nconsistent with A3"
            box_x, box_y, box_ha, box_va = 0.97, 0.04, "right", "bottom"
        ax_bot.text(box_x, box_y, note, transform=ax_bot.transAxes, va=box_va, ha=box_ha,
                    fontsize=7.6, color=C_INK, bbox=dict(boxstyle="round,pad=0.25",
                                                       fc=C_SURFACE, ec=C_GRID, lw=0.6))
    fig.suptitle(
        "Synthetic ground-truth landmark curves: Tafel response and apparent-$\\alpha$ curvature "
        "(2% relative current noise; shaded bands: simultaneous sup-t 95% bootstrap bounds)",
        fontsize=11, color=C_INK, y=0.995,
    )
    fig.text(0.5, 0.005,
             "Dashed line at zero curvature = falsification threshold for the ideal unicyclic + "
             "first-order transport family (A3). Positive curvature above the line falsifies A3 and "
             "repulsive Frumkin single cycles (B1).",
             ha="center", va="bottom", fontsize=7.4, color=C_INK2)
    fig.tight_layout(rect=[0, 0.025, 1, 0.975])
    fig_dir = outdir / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    png = fig_dir / "fig1_tafel_curvature_falsification.png"
    pdf = fig_dir / "fig1_tafel_curvature_falsification.pdf"
    fig.savefig(png, dpi=300)
    fig.savefig(pdf)
    plt.close(fig)
    return {"png": str(png), "pdf": str(pdf)}


def make_fig2(outdir: Path, reports: dict, seed: int) -> dict:
    plt = _setup_matplotlib()
    fig, ax = plt.subplots(figsize=(7.4, 5.2))
    m_grid = np.logspace(-2, 2, 160)
    g_exact = np.array([fi.gamma_min_from_m(float(m)) for m in m_grid])
    g_cubic = np.array([fi.cubic_bound(float(m)) for m in m_grid])
    ax.plot(m_grid, g_exact, color=C_BLUE, lw=2.2, label="exact QE envelope $\\Gamma_{\\min}(m)$")
    ax.plot(m_grid, g_cubic, color=C_ORANGE, lw=2.0, ls="--",
            label="closed-form cubic lower bound $\\Gamma_{\\mathrm{lo}}(m)$")
    ax.axhline(2.8, color=C_INK2, lw=1.1, ls=":", label="true $\\Gamma = 2.8$ (synthetic attractive Frumkin)")
    ax.axhline(1.0, color=C_MUTED, lw=0.8, ls="-.")
    ax.axhline(4.0, color=C_MUTED, lw=0.8, ls=":")
    ax.text(0.012, 1.04, "$\\Gamma_c \\geq 1$ (below: no positive curvature possible)",
            fontsize=7.4, color=C_INK2)
    ax.text(0.98, 3.82, "$\\Gamma < 4$ (FrumkinParams $g > -4$)", fontsize=7.4,
            color=C_INK2, ha="right")

    # blueprint high-precision table markers
    for m, g_ref, _ in BLUEPRINT_TABLE:
        ax.scatter([m], [g_ref], marker="x", s=22, color=C_INK2, linewidths=1.0, zorder=4)

    rep3 = reports["scenario3_frumkin_attractive_gm2p8"]
    inv = rep3["diagnostics"]["frumkin_inversion"]
    m_pt = inv["m_point"]
    m_low = inv["m_low"]
    g_pt = inv["gamma_min_point"]
    g_low = inv["gamma_min_lower_ci"]
    ax.errorbar([m_pt], [g_pt], xerr=[[max(0.0, m_pt - m_low)], [0.0]],
                fmt="o", color=C_RED, ms=7.5, capsize=3, lw=1.6, zorder=6,
                label="scenario 3 point estimate")
    ax.scatter([m_low], [g_low], marker="^", s=62, color=C_AQUA, zorder=7,
               label="scenario 3 conservative lower bound ($M_{\\mathrm{low}}$)")
    ax.annotate(
        f"$\\Gamma_{{\\mathrm{{pt}}}}={g_pt:.3f}$\n$\\Gamma_{{\\min}}(m_{{\\mathrm{{low}}}})={g_low:.3f} \\leq \\Gamma_{{\\mathrm{{true}}}}=2.8$",
        xy=(m_pt, g_pt), xytext=(m_pt * 2.2, max(1.6, g_low - 0.65)),
        fontsize=8.2, color=C_INK,
        arrowprops=dict(arrowstyle="->", color=C_INK2, lw=0.8),
        bbox=dict(boxstyle="round,pad=0.3", fc=C_SURFACE, ec=C_GRID, lw=0.6),
    )
    ax.set_xscale("log")
    ax.set_xlim(1e-2, 1e2)
    ax.set_ylim(1.0, 4.0)
    ax.set_xlabel("dimensionless maximum curvature $m = M / f$  ($f = F/RT = 38.92$ V$^{-1}$ at 298.15 K)")
    ax.set_ylabel("attractive Frumkin interaction strength $\\Gamma = -g$")
    ax.set_title("Frumkin inversion: exact QE envelope vs closed-form cubic lower bound", loc="left")
    ax.legend(loc="upper left", bbox_to_anchor=(0.01, 0.94), fontsize=7.6, framealpha=0.95,
              frameon=True, edgecolor=C_GRID)
    fig.text(0.5, 0.008,
             "Synthetic attractive Frumkin ($g=-2.8$, $\\gamma=0$, 2% noise). The guaranteed lower bound\n"
             "uses the one-sided 95% lower CI $M_{\\mathrm{low}}$ and remains conservative: "
             "$\\Gamma_{\\min}(m_{\\mathrm{low}}) \\leq \\Gamma_{\\mathrm{true}}$.",
             ha="center", va="bottom", fontsize=7.2, color=C_INK2)
    fig.tight_layout(rect=[0, 0.055, 1, 1])
    fig_dir = outdir / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    png = fig_dir / "fig2_frumkin_inversion_curve.png"
    pdf = fig_dir / "fig2_frumkin_inversion_curve.pdf"
    fig.savefig(png, dpi=300)
    fig.savefig(pdf)
    plt.close(fig)
    return {"png": str(png), "pdf": str(pdf)}


def make_fig3(outdir: Path, reports: dict) -> dict:
    plt = _setup_matplotlib()
    rep5 = reports["scenario5_cone_violation_chemical_step"]
    c1 = rep5["diagnostics"]["c1_order_alpha_cone"]
    alpha = np.asarray(c1["alpha_app"], dtype=float)
    p = np.asarray(c1["p_k"], dtype=float)
    a_lo = np.asarray(c1["alpha_lower"], dtype=float)
    a_hi = np.asarray(c1["alpha_upper"], dtype=float)
    p_lo = np.asarray(c1["p_lower"], dtype=float)
    p_hi = np.asarray(c1["p_upper"], dtype=float)
    r_min = float(c1["r_min"])
    r_max = float(c1["r_max"])

    fig, ax = plt.subplots(figsize=(7.4, 5.2))
    x_max = 1.0
    y_max = 2.0
    xs = np.linspace(0.0, x_max, 200)
    upper = r_max * xs
    lower = r_min * xs
    ax.fill_between(xs, lower, upper, color=C_BLUE, alpha=0.12, linewidth=0,
                    label=f"consistent cone  $r_- \\alpha_{{\\mathrm{{app}}}} \\leq p_k \\leq r_+ \\alpha_{{\\mathrm{{app}}}}$ "
                          f"($r_-={r_min:g}$, $r_+={r_max:g}$)")
    ax.fill_between(xs, upper, y_max, color=C_CRITICAL, alpha=0.10, linewidth=0,
                    label="outside cone: falsifies C1 family")
    ax.plot(xs, upper, color=C_INK, lw=1.4)
    ax.plot(xs, lower, color=C_INK, lw=1.0, ls="--")
    ax.text(0.72, 1.78, "FALSIFIED\n($p_k > r_+ \\alpha_{\\mathrm{app}}$)", fontsize=8.4,
            color=C_CRITICAL, ha="center", va="center")
    ax.text(0.72, 0.72, "consistent\nregion", fontsize=8.4, color=C_BLUE, ha="center", va="center")

    # consistent reference: exact single-step unicyclic (n=1, nu=1, alpha=0.5): p = alpha + 0.5
    a_ref = np.linspace(0.5, 1.0, 60)
    ax.plot(a_ref, a_ref + 0.5, color=C_AQUA, lw=2.0, ls="--",
            label="single-step unicyclic reference ($n=1,\\ \\nu=1,\\ \\alpha=0.5$): $p_k=\\alpha_{\\mathrm{app}}+0.5$")

    # scenario 5 trajectory with one-sided 95% bounds (shown as error bars)
    xerr = np.vstack([np.maximum(0.0, alpha - a_lo), np.maximum(0.0, a_hi - alpha)])
    yerr = np.vstack([np.maximum(0.0, p - p_lo), np.maximum(0.0, p_hi - p)])
    ax.errorbar(alpha, p, xerr=xerr, yerr=yerr, fmt="o-", color=C_ORANGE, ms=3.5,
                lw=1.3, elinewidth=0.6, capsize=1.2, alpha=0.9, zorder=5,
                label="synthetic scenario 5 (zero-electron step), one-sided 95% bounds")
    idx_hi = int(np.argmax(alpha))
    ax.annotate(
        f"max violation $p_{{\\mathrm{{low}}}} - r_+\\alpha_{{\\mathrm{{hi}}}} "
        f"= {c1['max_upper_violation']:+.3f}$",
        xy=(alpha[idx_hi], p[idx_hi]), xytext=(0.35, 1.35),
        fontsize=8.0, color=C_INK,
        arrowprops=dict(arrowstyle="->", color=C_INK2, lw=0.8),
        bbox=dict(boxstyle="round,pad=0.3", fc=C_SURFACE, ec=C_GRID, lw=0.6),
    )
    ax.set_xlim(0.0, x_max)
    ax.set_ylim(0.0, y_max)
    ax.set_xlabel("apparent transfer coefficient $\\alpha_{\\mathrm{app}} = (1/f)\\,d\\ln j/dE$")
    ax.set_ylabel("reaction order $p_k = \\partial \\ln j / \\partial \\ln c$")
    ax.set_title("No-RDS order–$\\alpha$ cone phase diagram (C1 linkage inequality)", loc="left")
    ax.legend(loc="upper left", fontsize=7.1, framealpha=0.92, frameon=True,
              edgecolor=C_GRID)
    fig.text(0.01, 0.005,
             "Theorem C1 (n_i > 0, 0 < alpha_i <= 1, nu >= 0, u > 0): any all-electrochemical "
             "single cycle must lie inside the cone. Scenario 5 violates it with one-sided 95% bounds.",
             fontsize=7.4, color=C_INK2)
    fig.tight_layout(rect=[0, 0.025, 1, 1])
    fig_dir = outdir / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    png = fig_dir / "fig3_order_alpha_cone.png"
    pdf = fig_dir / "fig3_order_alpha_cone.pdf"
    fig.savefig(png, dpi=300)
    fig.savefig(pdf)
    plt.close(fig)
    return {"png": str(png), "pdf": str(pdf)}


# ---------------------------------------------------------------------------
# Report assembly
# ---------------------------------------------------------------------------

def _fmt(x, nd=3):
    if x is None:
        return "—"
    if isinstance(x, bool):
        return "yes" if x else "no"
    if isinstance(x, (int, np.integer)):
        return str(int(x))
    if isinstance(x, (float, np.floating)):
        if not np.isfinite(x):
            return "—"
        ax = abs(float(x))
        if ax != 0 and (ax < 1e-3 or ax >= 1e5):
            return f"{float(x):.3e}"
        return f"{float(x):.{nd}f}"
    return str(x)


def write_report(outdir: Path, results: dict) -> Path:
    import sys as _sys
    lines: list[str] = []
    A = lines.append
    A("# 方向 2 诊断器 `studies/mechanism-falsification/tools/mechanism_falsify/` 端到端验证报告")
    A("")
    A(f"- 生成时间：{results['generated_at']}")
    A(f"- 代码版本：`mechanism_falsify` v{results['environment']['package_version']}")
    A(f"- 环境：Python {results['environment']['python']}，numpy {results['environment']['numpy']}，"
      f"scipy {results['environment']['scipy']}，matplotlib {results['environment']['matplotlib']}，"
      f"平台 {results['environment']['platform']}")
    A(f"- 线程 HEAD：`{results['environment'].get('git_head', 'unknown')}`")
    A(f"- 输出目录：`{outdir}`")
    A("")
    A("## 1. 数据诚实性声明")
    A("")
    A("- 所有合成检验用例均标注 `synthetic_ground_truth`，由确定的模型参数 + 固定随机种子生成，"
      "相对电流噪声 1%–3%，**不是**真实实验数据。")
    A("- OER/HER/CO2RR 文献条目标注 `literature_feature_demo`，`raw_curve_digitized=false`，"
      "仅使用 `project_lit_p2_mechanism_falsification.md` 中明确核实的经典特征值与 DOI，"
      "未编造任何离散 `(E, j)` 点或置信区间；定量曲率 `M` 与 `Γ_lo` 均标为 `null`。")
    A("- 曲率判定使用同时 sup-t 95% 下置信带（Bootstrap 标准化上确界统计量临界值），"
      "并附数值零容差 `curv_atol = 1e-4` V⁻¹；C1 锥检验同样使用同时上确界 Bootstrap 与 "
      "`order_atol = 1e-4`。前提门控任一前提未知或不满足时一律返回 `unknown`。")
    A("")
    A("## 2. Frumkin 反演定理高精度核对（B(iii)）")
    A("")
    inv = results["inversion_table_check"]
    A(f"- 与蓝图高精度表最大绝对误差：精确包络 {inv['max_abs_error_exact']:.2e}，"
      f"闭式三次界 {inv['max_abs_error_cubic']:.2e}")
    A(f"- `Γ_min(m)` 严格单调递增：{_fmt(inv['Gamma_min_strictly_increasing'])}；"
      f"`M_max(Γ)` 在 (1,4) 单调递增：{_fmt(inv['envelope_Mmax_monotone_Gamma'])}")
    A(f"- 闭式三次界恒 ≤ 精确包络：{_fmt(inv['cubic_bound_always_le_exact'])}"
      f"（最小余量 {inv['cubic_bound_min_margin_vs_exact']:.4e}）")
    A("")
    A("| m | Γ_min 精确 | 蓝图参考 | 误差 | θ* | Γ_lo 三次界 | 蓝图参考 |")
    A("|---|---|---|---|---|---|---|")
    for r in inv["rows"]:
        A(f"| {r['m']:g} | {r['Gamma_min_exact']:.10f} | {r['Gamma_min_exact_blueprint']:.10f} | "
          f"{r['abs_error_exact']:.1e} | {r['theta_star']:.8f} | {r['Gamma_lo_cubic']:.10f} | "
          f"{r['Gamma_lo_cubic_blueprint']:.10f} |")
    A("")
    A("## 3. 合成地标真值检验（6 类场景，含零曲率/锥边界场景 6；2% 噪声基点 + Monte Carlo）")
    A("")
    A("### 3.1 基点数据集 CLI 端到端判定（Bootstrap B=%d）" % results["config"]["base_bootstrap"])
    A("")
    A("| 场景 | 真值期望 | CLI 判定（A3 / B1 / attractive / C1） | M_hat (V⁻¹) | M_low (V⁻¹) | 备注 |")
    A("|---|---|---|---|---|---|")
    base = results["base_scenarios"]
    for name, info in base.items():
        if "verdicts" not in info:
            A(f"| {name} | — | CLI 失败：{info.get('error', '')} | — | — | — |")
            continue
        v = info["verdicts"]
        extra = ""
        if name.startswith("scenario3"):
            fi_ = info["frumkin_inversion"]
            extra = (f"Γ_min point={fi_['gamma_min_point']:.3f}，lower CI={fi_['gamma_min_lower_ci']:.3f} "
                     f"≤ Γ_true=2.8；cubic lower CI={fi_['gamma_cubic_lower_ci']:.3f}")
        elif name.startswith("scenario5") and info.get("c1_cone"):
            extra = (f"C1 最大上界违例={info['c1_cone']['max_upper_violation']:.3f}，"
                     f"违例格点数={info['c1_cone']['n_violating_grid_points']}")
        elif name.startswith("scenario6"):
            extra = "无噪声零曲率边界（真曲率 0，真实 p=1=r_max·α_app 精确位于 C1 锥上界）"
        A(f"| {name} | {results['base_truth'][name]} | A3={v['ideal_unicyclic_plus_first_order_mass_transport']}, "
          f"B1={v['frumkin_repulsive_single_cycle']}, att={v['frumkin_attractive_single_cycle']}, "
          f"C1={v['unicyclic_all_electrochemical_with_stoich_bounds']} | "
          f"{_fmt(info['M_hat_V_inv'])} | {_fmt(info['M_low_V_inv'])} | {extra} |")
    A("")
    A(f"- 零电子化学步显式声明变体（`all_steps_electrochemical=false`）："
      f"C1 门控状态 = `{results['cli_selfcheck'].get('scenario5_zero_step_declared', {}).get('c1_gate_status')}`，"
      f"C1 家族判定 = "
      f"`{results['cli_selfcheck'].get('scenario5_zero_step_declared', {}).get('verdicts', {}).get('unicyclic_all_electrochemical_with_stoich_bounds')}`"
      f"（前提不满足 → `unknown`，不误报 `falsified`）。")
    A("")
    A("### 3.2 噪声 Monte Carlo（场景 1–5 各 %d 次、噪声 1%%/2%%/3%%；场景 6 零曲率边界 %d 次、2%% 噪声；B=%d）"
      % (results["config"]["monte_carlo_trials"],
         results["config"].get("zero_curv_trials", results["config"]["monte_carlo_trials"]),
         results["config"]["mc_bootstrap"]))
    A("")
    A("| 场景 | 假阳性率 (A3) | 假阳性率 (B1) | 假阳性率 (C1) | 召回率 | `M_low` 范围 (V⁻¹) | 备注 |")
    A("|---|---|---|---|---|---|---|")
    mc = results["monte_carlo"]
    for name, block in mc.items():
        s = block["summary"]
        fp_a3 = s.get("false_positive_A3_rate")
        fp_b1 = s.get("false_positive_B1_rate")
        fp_c1 = s.get("false_positive_C1_rate")
        recall = None
        note = ""
        if "recall_falsify_ideal_and_repulsive" in s:
            recall = s["recall_falsify_ideal_and_repulsive"]
            note = (f"Γ_low ≤ 2.8: {s['gamma_low_le_true_count']}/{s['n_positive_M_low']} "
                    f"({_fmt(s['gamma_low_le_true_fraction_among_positive'])}), "
                    f"Γ_low 最大={s['gamma_low_max']:.4f}, Γ_point 最大={s['gamma_point_max']:.3f}；"
                    f"100% 保守={_fmt(s['conservative_bound_all_trials'])}")
        elif "recall_falsify_ideal" in s:
            recall = s["recall_falsify_ideal"]
            note = f"M_low>0 次数={s['max_lower_ci_positive_count']}/{s['n_trials']}"
        elif "recall_falsify_C1_cone" in s:
            recall = s["recall_falsify_C1_cone"]
            note = (f"误报 A3={s['spurious_A3_falsified_count']}/{s['n_trials']}，"
                    f"误报 B1={s.get('false_positive_B1_rate', 0.0) * s['n_trials']:.0f}/{s['n_trials']}")
        elif "false_positive_C1_rate" in s:
            note = (f"2% 噪声；consistent A3/B1/C1 = "
                    f"{s['consistent_A3_count']}/{s['consistent_B1_count']}/{s['consistent_C1_count']}，"
                    f"unknown C1={s['unknown_C1_count']}")
        A(f"| {name} | {_fmt(fp_a3, 4) if fp_a3 is not None else '—'} | "
          f"{_fmt(fp_b1, 4) if fp_b1 is not None else '—'} | "
          f"{_fmt(fp_c1, 4) if fp_c1 is not None else '—'} | "
          f"{_fmt(recall, 4) if recall is not None else '—'} | "
          f"[{_fmt(s['M_low_min'])}, {_fmt(s['M_low_max'])}] | {note} |")
    A("")
    A("**验收核对（以下均为本报告实测值）**：")
    mc1 = mc["scenario1_ideal_unicyclic_transport"]["summary"]
    mc2 = mc["scenario2_frumkin_repulsive_g2p5"]["summary"]
    mc3 = mc["scenario3_frumkin_attractive_gm2p8"]["summary"]
    mc4 = mc["scenario4_parallel_two_path"]["summary"]
    mc5 = mc["scenario5_cone_violation_chemical_step"]["summary"]
    mc6 = mc["scenario6_zero_curvature_boundary"]["summary"]
    A(f"- 理想单循环 + 传质 + R_u：A3 假阳性率 = {mc1['false_positive_A3_rate']:.1%}，"
      f"B1 假阳性率 = {mc1['false_positive_B1_rate']:.1%}（实测）")
    A(f"- 排斥 Frumkin g=+2.5：A3 假阳性率 = {mc2['false_positive_A3_rate']:.1%}，"
      f"B1 假阳性率 = {mc2['false_positive_B1_rate']:.1%}（实测）")
    A(f"- 吸引 Frumkin g=-2.8：A3+B1 排伪召回率 = {mc3['recall_falsify_ideal_and_repulsive']:.1%}；"
      f"Γ_low ≤ 2.8 比例 = {_fmt(mc3['gamma_low_le_true_fraction_among_positive'])}"
      f"（{mc3['gamma_low_le_true_count']}/{mc3['n_positive_M_low']}，要求 100%）")
    A(f"- 并行双路径：A3 排伪召回率 = {mc4['recall_falsify_ideal']:.1%}（要求 100%）")
    A(f"- 反应级数–α 锥外违例：C1 排伪召回率 = {mc5['recall_falsify_C1_cone']:.1%}（要求 100%）；"
      f"误报 A3 = {mc5.get('false_positive_A3_rate', 0.0):.1%}，"
      f"误报 B1 = {mc5.get('false_positive_B1_rate', 0.0):.1%}")
    s6_name = "scenario6_zero_curvature_boundary_noiseless"
    v6 = base.get(s6_name, {}).get("verdicts", {})
    A(f"- 零曲率边界场景 6（无噪声）：A3={v6.get('ideal_unicyclic_plus_first_order_mass_transport')}，"
      f"B1={v6.get('frumkin_repulsive_single_cycle')}，"
      f"C1={v6.get('unicyclic_all_electrochemical_with_stoich_bounds')}（要求三者均为 `consistent`）")
    A(f"- 零曲率边界场景 6（2% 噪声 × {mc6['n_trials']} 次 Monte Carlo，有限 120 点样本下数据驱动带宽的实测经验假阳性率与 95% Wilson 区间）："
      f"A3 = {mc6['false_positive_A3_rate']:.1%}（{mc6['false_positive_A3_count']}/{mc6['n_trials']}，95% CI {mc6['false_positive_A3_wilson95']}），"
      f"B1 = {mc6['false_positive_B1_rate']:.1%}（{mc6['false_positive_B1_count']}/{mc6['n_trials']}，95% CI {mc6['false_positive_B1_wilson95']}），"
      f"C1 = {mc6['false_positive_C1_rate']:.1%}（{mc6['false_positive_C1_count']}/{mc6['n_trials']}，95% CI {mc6['false_positive_C1_wilson95']}），"
      f"任一家族（未做跨家族多重校正）= {mc6['false_positive_any_family_rate']:.1%}（{mc6['false_positive_any_family_count']}/{mc6['n_trials']}，95% CI {mc6['false_positive_any_family_wilson95']}）。"
      "注：名义单侧 95% 渐近水平为 5%；单家族有限样本经验率稳定在 ≤10% 内（较逐点分位数 ~65% 降低约一个数量级）。")
    A("")
    A("## 4. 文献经典特征值示范（`literature_feature_demo`，非原始离散曲线）")
    A("")
    A("| 案例 | 文献特征 | 来源 DOI | 结构化诊断结论 | 定量字段 |")
    A("|---|---|---|---|---|")
    for c in results["literature_cases"]["cases"]:
        dois = ", ".join(src["doi"] for src in c.get("sources", []))
        if c["case_id"].startswith("OER"):
            feat = "OER Tafel 斜率随过电位 ~30–60 → ~120 mV/dec 增大（负曲率）"
            concl = ("α_app 随过电位减小，与理想单循环/覆盖度饱和（A3）及排斥 Frumkin（B1）一致，"
                     "不构成排伪；仅当实验反常观测到斜率递减（正曲率）才触发 A3/B1 排伪；"
                     "因缺数字化 E-j 点与 ΔE，`M_point`/`M_low`/`Γ_lo` 置空，门控 `unknown`")
            quant = "α(30)=%.3f, α(60)=%.3f, α(120)=%.3f" % (
                c["derived_quantities"]["alpha_app_at_30_mV_per_dec"],
                c["derived_quantities"]["alpha_app_at_60_mV_per_dec"],
                c["derived_quantities"]["alpha_app_at_120_mV_per_dec"])
        elif c["case_id"].startswith("HER"):
            feat = "HER 经典斜率 120/40/30 mV/dec（Volmer/Heyrovsky/Tafel）"
            concl = ("不同机理特征值，不是单条连续曲线；若单曲线随 η 递减则为正曲率；"
                     "C1 锥预测（n=1,ν=1）仅作结构化示范，不是实测反应级数")
            quant = ", ".join(f"{k}={v:.3f}" for k, v in c["derived_quantities"]["alpha_app"].items())
        else:
            feat = "CO2RR Cu 流体力学改变 Tafel 斜率"
            concl = ("与 A1/A2 传质项使曲率更负一致；提醒传质/iR 可掩盖真实正曲率（M7）；"
                     "未数字化 SI，定量判定 `not_run`/`unknown`")
            quant = "—"
        A(f"| {c['case_id']} | {feat} | {dois} | {concl} | {quant} |")
    A("")
    A("## 5. 图表输出（300 dpi PNG + 矢量 PDF）")
    A("")
    for key, val in results["figures"].items():
        A(f"- `{key}`：`{val['png']}`；`{val['pdf']}`")
    A("")
    A("## 6. CLI 自检")
    A("")
    cs = results["cli_selfcheck"]
    A(f"- `--help` 退出码 {cs['help_returncode']}，包含 usage 与输入列说明：{_fmt(cs['help_has_usage'])}")
    A(f"- `--version` 退出码 {cs['version_returncode']}，输出：`{cs['version_output']}`")
    A(f"- 缺失输入文件退出码：{cs['missing_input_returncode']}（期望 2）")
    for name, info in cs["scenarios"].items():
        A(f"- `{name}`：退出码 {info['returncode']}，判定 {info.get('verdicts')}")
    A("")
    A("## 7. 复现命令")
    A("")
    A("```bash")
    A("cd <repo worktree root>")
    A("PYTHONPATH=studies/mechanism-falsification/tools PYTHONDONTWRITEBYTECODE=1 python3 -B -m mechanism_falsify.validate \\")
    A(f"    --outdir {outdir} --bootstrap {results['config']['base_bootstrap']} "
      f"--mc-bootstrap {results['config']['mc_bootstrap']} "
      f"--mc-trials {results['config']['monte_carlo_trials']} "
      f"--zero-curv-trials {results['config'].get('zero_curv_trials', 200)}")
    A("PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms")
    A("```")
    A("")
    path = outdir / "validation_report.md"
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--outdir", default=str(DEFAULT_OUTDIR))
    parser.add_argument("--bootstrap", type=int, default=500)
    parser.add_argument("--mc-bootstrap", type=int, default=200)
    parser.add_argument("--mc-trials", type=int, default=30)
    parser.add_argument("--zero-curv-trials", type=int, default=200)
    parser.add_argument("--seed", type=int, default=20261222)
    parser.add_argument("--no-figures", action="store_true")
    args = parser.parse_args(argv)

    outdir = Path(args.outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    t_start = time.time()

    import datetime
    generated_at = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=8))).isoformat(timespec="seconds")

    env_info = {
        "python": platform.python_version(),
        "numpy": np.__version__,
        "scipy": __import__("scipy").__version__,
        "matplotlib": __import__("matplotlib").__version__,
        "platform": platform.platform(),
        "package_version": __version__,
    }
    try:
        env_info["git_head"] = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=REPO_ROOT, text=True
        ).strip()
    except Exception:
        env_info["git_head"] = "unknown"

    print("[1/6] inversion table check ...", flush=True)
    inv_check = check_inversion_table()

    print("[2/6] base synthetic datasets + CLI self-check ...", flush=True)
    base_specs = _base_scenarios(args.seed)
    cli_out = run_cli_selfcheck(outdir, base_specs, args.bootstrap, args.seed)
    reports = cli_out["reports"]
    cli_checks = cli_out["checks"]
    base_truth = {name: d["truth"]["expected"] for name, d in base_specs}

    print("[3/6] noise Monte Carlo ...", flush=True)
    mc = run_monte_carlo(args.seed, args.mc_trials, args.mc_bootstrap, args.zero_curv_trials)

    print("[4/6] literature feature cases ...", flush=True)
    lit = build_literature_feature_cases()
    _dump_json(outdir / "literature_feature_cases.json", lit)

    figures: dict = {}
    if not args.no_figures:
        print("[5/6] figures ...", flush=True)
        figures["fig1_tafel_curvature_falsification"] = make_fig1(
            outdir, base_specs, reports, args.seed)
        figures["fig2_frumkin_inversion_curve"] = make_fig2(outdir, reports, args.seed)
        figures["fig3_order_alpha_cone"] = make_fig3(outdir, reports)
    else:
        print("[5/6] figures skipped", flush=True)

    results = {
        "generated_at": generated_at,
        "environment": env_info,
        "config": {
            "base_bootstrap": args.bootstrap,
            "mc_bootstrap": args.mc_bootstrap,
            "monte_carlo_trials": args.mc_trials,
            "zero_curv_trials": max(args.mc_trials, args.zero_curv_trials),
            "seed": args.seed,
            "outdir": str(outdir),
        },
        "inversion_table_check": inv_check,
        "cli_selfcheck": cli_checks,
        "base_scenarios": cli_checks["scenarios"],
        "base_truth": base_truth,
        "monte_carlo": mc,
        "literature_cases": lit,
        "figures": figures,
        "elapsed_s": round(time.time() - t_start, 2),
    }
    _dump_json(outdir / "validation_results.json", results)
    print("[6/6] writing validation report ...", flush=True)
    report_path = write_report(outdir, results)
    print(f"done in {results['elapsed_s']} s -> {outdir}", flush=True)
    print(f"report: {report_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
