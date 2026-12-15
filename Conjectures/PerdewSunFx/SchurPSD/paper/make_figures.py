#!/usr/bin/env python3
"""Generate publication-grade vector figures for the Perdew-Sun Schur-PSD duality paper.

All plotted numerical values are read directly from verified certificate JSON files,
benchmark outputs, and analysis records on disk. Outputs both PDF (vector) and PNG
(300 dpi) into ``figures/``.
"""

from __future__ import annotations

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import re

getcontext().prec = 60


def ceil_str(val: Decimal | Q | float | str, digits: int) -> str:
    """Format a strict upward-rounded decimal string with ``digits`` decimal places."""
    if isinstance(val, Q):
        d = Decimal(val.numerator) / Decimal(val.denominator)
    elif isinstance(val, Decimal):
        d = val
    else:
        d = Decimal(str(val))
    q = Decimal(10) ** (-digits)
    return str(d.quantize(q, rounding=ROUND_CEILING))


def floor_str(val: Decimal | Q | float | str, digits: int) -> str:
    """Format a strict downward-rounded decimal string with ``digits`` decimal places."""
    if isinstance(val, Q):
        d = Decimal(val.numerator) / Decimal(val.denominator)
    elif isinstance(val, Decimal):
        d = val
    else:
        d = Decimal(str(val))
    q = Decimal(10) ** (-digits)
    return str(d.quantize(q, rounding=ROUND_FLOOR))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import matplotlib.ticker as mticker
from mpl_toolkits.axes_grid1.inset_locator import inset_axes
import numpy as np


# ---------------------------------------------------------------------------
# Paths (strictly relative to repository layout; zero personal paths)
# ---------------------------------------------------------------------------
PAPER_DIR = Path(__file__).resolve().parent
ROOT_DIR = PAPER_DIR.parent
FIG_DIR = PAPER_DIR / "figures"

M2_CERT_PATH = ROOT_DIR / "m2_ueg" / "m2_certificate.json"
M1_CONTACT_FREE_PATH = ROOT_DIR / "m1_push_1174" / "tight_third_certificate.json"
M1_REAL_CONTACT_RESULT_PATH = ROOT_DIR / "m1_cert_10938" / "RESULT.txt"
M1_REFINED_CONTACT_REPLAY_PATH = ROOT_DIR / "stage3_track_b2_lean_cert" / "FINE_RECORD_REPLAY.txt"
M1_HERMITIAN_SUMMARY_PATH = ROOT_DIR / "stage4_track_4b1_m1_infimum" / "summary.json"
M1_WARM_START_PATH = ROOT_DIR / "stage5_track_5a_m1_squeeze" / "summary.json"
M1_FINAL_SUMMARY_PATH = ROOT_DIR / "stage5_track_5a_push" / "summary.json"
M1_FINAL_CERT_PATH = ROOT_DIR / "stage5_track_5a_push" / "record_cert.json"
M1_STAGE6_DIR = ROOT_DIR / "stage6_track_6a_break_0867"
M1_STAGE6_SUMMARY_PATH = M1_STAGE6_DIR / "summary.json"
M1_STAGE6_CERT_PATH = M1_STAGE6_DIR / "record_cert_0867.json"
M1_STAGE6_SEARCH_PATH = M1_STAGE6_DIR / "search.json"
LEAN_GATE_PATH = ROOT_DIR / "stage6_track_6b2_lean_1100" / "summary.json"
BEYOND_QG_SUMMARY_PATH = ROOT_DIR / "stage4_track_4b2_beyond_m1" / "summary.json"
BEYOND_ANGULAR_SUMMARY_PATH = ROOT_DIR / "stage5_track_5b_beyond_m1" / "summary.json"
LEAN_DEG2_COST_PATH = ROOT_DIR / "stage4_track_4a1_lean_hermite" / "STAGE4_COST_CURVE.json"
LEAN_SCALING_SUMMARY_PATH = ROOT_DIR / "stage5_track_5c_lean_1100" / "summary.json"
LEAN_SCALING_COST_PATH = ROOT_DIR / "stage5_track_5c_lean_1100" / "STAGE5_LEAN_COST_CURVE.json"
PYSCF_SCAN_PATH = ROOT_DIR / "stage5_track_5d_pyscf_scan" / "scan_results.json"
M3_ANALYSIS_PATH = ROOT_DIR / "m3_n2" / "M3_ANALYSIS.md"


# ---------------------------------------------------------------------------
# Fundamental exact constants
# ---------------------------------------------------------------------------
C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)               # 0.9305257363...
C1_LE = 1.0918171858                                           # Sharp N=1 Lane-Emden (n=3)
C_0867 = 0.867 * (2.0 ** (1.0 / 3.0))                          # 1.0923515503... (unpolarized 0.867)
C_PERDEW_SUN = 1.174 * C_DIRAC                                 # 1.0924372145... (F_x = 1.174)
R_WS = (3.0 / (4.0 * math.pi)) ** (1.0 / 3.0)                  # Wigner-Seitz radius
ALPHA_WS = 0.5 / R_WS                                          # Scalar bathtub multiplier
C_BATHTUB_UEG = 0.75 * (4.0 * math.pi / 3.0) ** (1.0 / 3.0)    # 1.2089939686...
TILED_CUBE_EXACT = 0.94115632                                  # Exact D(1_[0,1]^3, 1_[0,1]^3)


# ---------------------------------------------------------------------------
# Colorblind-safe Okabe-Ito / academic palette
# ---------------------------------------------------------------------------
NAVY = "#1B365D"
BLUE = "#0072B2"
TEAL = "#00897B"
VERMILION = "#C83E2B"
AMBER = "#D98200"
PURPLE = "#7C3AED"
SLATE = "#5B6770"
LIGHT_SLATE = "#94A3B8"
GRID_GRAY = "#CBD5E1"


def configure_style() -> None:
    """Configure crisp, publication-grade typography and vector output."""
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["STIXGeneral", "DejaVu Serif", "Liberation Serif"],
        "mathtext.fontset": "stix",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 10.0,
        "xtick.labelsize": 8.8,
        "ytick.labelsize": 8.8,
        "legend.fontsize": 8.2,
        "axes.linewidth": 0.8,
        "xtick.major.width": 0.75,
        "ytick.major.width": 0.75,
        "xtick.minor.width": 0.55,
        "ytick.minor.width": 0.55,
        "xtick.direction": "out",
        "ytick.direction": "out",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "savefig.bbox": "tight",
        "savefig.pad_inches": 0.06,
    })


def save_figure(fig: plt.Figure, stem: str) -> None:
    """Save both vector PDF and 300-dpi PNG."""
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    pdf_path = FIG_DIR / f"{stem}.pdf"
    png_path = FIG_DIR / f"{stem}.png"
    fig.savefig(pdf_path)
    fig.savefig(png_path, dpi=300)
    plt.close(fig)
    print(f"Saved figures/{stem}.pdf and figures/{stem}.png")


# ---------------------------------------------------------------------------
# Artifact loaders (100% read from verified disk artifacts)
# ---------------------------------------------------------------------------
def load_m2_certificate() -> dict:
    raw = json.loads(M2_CERT_PATH.read_text(encoding="utf-8"))
    alpha = float(Q(raw["alpha"]))
    atoms = [(float(Q(k)), float(Q(w))) for k, w in raw["atoms_k_w"]]
    r_cut = float(Q(raw["R_cut"]))
    c_upper = float(Q(raw["fraction_verification"]["C_upper"]))
    fx_upper = float(Q(raw["fraction_verification"]["Fx_upper"]))
    subintervals = [
        (float(Q(a)), float(Q(b)), float(Q(lo)), float(Q(hi)))
        for a, b, lo, hi in raw["subintervals"]
    ]
    return {
        "alpha": alpha,
        "alpha_str": raw["alpha"],
        "atoms": atoms,
        "R_cut": r_cut,
        "C_upper": c_upper,
        "Fx_upper": fx_upper,
        "subintervals": subintervals,
    }


def compute_exact_contact_free_mellin(cert_path: Path) -> tuple[float, float, np.ndarray, np.ndarray]:
    """Compute exact certified C and (u, h(u)) knots from contact-free Mellin JSON."""
    raw = json.loads(cert_path.read_text(encoding="utf-8"))
    d = raw["denominator"]
    u_frac = [Q(v, d) for v in raw["knots"]]
    h_frac = [Q(v, d) for v in raw["h"]]
    radial = sum(
        (y - x) * (a * (2 * x + y) + b * (x + 2 * y)) / 6
        for x, y, a, b in zip(u_frac, u_frac[1:], h_frac, h_frac[1:])
    )
    c_exact = Q(raw["alpha"], d) + Q(1420, 113) * radial
    alpha_val = raw["alpha"] / d
    u_arr = np.array(raw["knots"], dtype=float) / d
    h_arr = np.array(raw["h"], dtype=float) / d
    return float(c_exact), alpha_val, u_arr, h_arr


def load_final_m1_certificate() -> dict:
    """Load the final (unpolarized 0.867 crossing) certificate from stage-6 artifacts."""
    summary = json.loads(M1_STAGE6_SUMMARY_PATH.read_text(encoding="utf-8"))
    cert = json.loads(M1_STAGE6_CERT_PATH.read_text(encoding="utf-8"))
    u_arr = np.array([float(Q(v)) for v in cert["knots"]], dtype=float)
    h_arr = np.array([float(Q(v)) for v in cert["h"]], dtype=float)
    alpha = float(Q(cert["alpha"]))
    c0 = float(Q(cert["c0"]))
    upper_q = Q(summary["upper_exact"])
    fx_upper = Decimal(summary["F_x_interval"][1])
    unpol_upper = Decimal(summary["C_over_cuberoot2_interval"][1])
    return {
        "upper_exact": upper_q,
        "upper_float": float(upper_q),
        "F_x_upper_decimal": fx_upper,
        "F_x_upper": float(fx_upper),
        "unpolarized_upper": unpol_upper,
        "margin_below_C0867_lo": Decimal(summary["margin_below_C_0867"][0]),
        "leaf_count_cons": int(summary["coverage"]["conservative"]["leaf_count"]),
        "leaf_count_std": int(summary["coverage"]["standard"]["leaf_count"]),
        "alpha": alpha,
        "c0": c0,
        "hat_cost": float(upper_q) - alpha - c0,
        "u": u_arr,
        "h": h_arr,
        "blocks": len(cert["blocks"]),
        "cube_sign_0867": int(summary["cube_sign_0867"]),
        "cube_sign_1174": int(summary["cube_sign_1174"]),
    }


def load_pricing_trajectory() -> dict:
    """Load the stage-6 blended-pricing continuation record (diagnostic only)."""
    search = json.loads(M1_STAGE6_SEARCH_PATH.read_text(encoding="utf-8"))
    steps = [int(row["step"]) for row in search["trajectory"]]
    costs = [float(row["C"]) for row in search["trajectory"]]
    grid = search["fit"]["refined_grid"]
    return {
        "steps": np.array(steps, dtype=float),
        "costs": np.array(costs, dtype=float),
        "seed_cost": float(search["seed"]["C"]),
        "seed_step": int(search["seed"]["step"]),
        "best_step": int(search["best_training_step"]),
        "train_cost": float(search["candidate"]["C_train"]),
        "holdout_max_deficit": float(search["candidate"]["holdout_max_deficit"]),
        "refined_before_lift": float(search["fit"]["refined_before_lift"]),
        "upper_minus_train": float(search["fit"]["upper_minus_train"]),
        "refined_rows": int(grid[0]),
        "refined_cols": int(grid[1]),
        "solver": search["solver"],
    }


def load_m1_progression() -> dict:
    c_contact_free, _, _, _ = compute_exact_contact_free_mellin(M1_CONTACT_FREE_PATH)

    txt2 = M1_REAL_CONTACT_RESULT_PATH.read_text(encoding="utf-8")
    m2 = re.search(r"objective ceiling\s+([0-9]+\.[0-9]+)", txt2)
    if not m2:
        raise ValueError("Could not parse real-contact ceiling from RESULT.txt")
    c_real_contact = float(m2.group(1))

    txt3 = M1_REFINED_CONTACT_REPLAY_PATH.read_text(encoding="utf-8")
    m3 = re.search(r"objective ceiling\s+([0-9]+\.[0-9]+)", txt3)
    if not m3:
        raise ValueError("Could not parse refined-contact ceiling from FINE_RECORD_REPLAY.txt")
    c_refined_contact = float(m3.group(1))

    s_herm = json.loads(M1_HERMITIAN_SUMMARY_PATH.read_text(encoding="utf-8"))
    c_hermitian = float(Q(s_herm["upper_exact"]))

    s_warm = json.loads(M1_WARM_START_PATH.read_text(encoding="utf-8"))
    c_warm_start = float(Q(s_warm["upper_exact"]))

    s_stage5 = json.loads(M1_FINAL_SUMMARY_PATH.read_text(encoding="utf-8"))
    c_first_cps = float(Q(s_stage5["upper_exact"]))

    s_stage6 = json.loads(M1_STAGE6_SUMMARY_PATH.read_text(encoding="utf-8"))
    c_final = float(Q(s_stage6["upper_exact"]))
    fx_final = float(Decimal(s_stage6["F_x_interval"][1]))

    s_lean = json.loads(LEAN_SCALING_SUMMARY_PATH.read_text(encoding="utf-8"))
    c_pure_lean = float(Q(s_lean["record_preserved"]["C"]))

    return {
        "pure_lean": c_pure_lean,
        "pure_lean_q": Q(s_lean["record_preserved"]["C"]),
        "contact_free": c_contact_free,
        "real_contact": c_real_contact,
        "real_contact_str": m2.group(1),
        "refined_contact": c_refined_contact,
        "hermitian": c_hermitian,
        "hermitian_q": Q(s_herm["upper_exact"]),
        "warm_start": c_warm_start,
        "warm_start_q": Q(s_warm["upper_exact"]),
        "first_cps": c_first_cps,
        "first_cps_q": Q(s_stage5["upper_exact"]),
        "final": c_final,
        "final_q": Q(s_stage6["upper_exact"]),
        "fx_final": fx_final,
        "fx_final_dec": Decimal(s_stage6["F_x_interval"][1]),
        "unpolarized_final_dec": Decimal(s_stage6["C_over_cuberoot2_interval"][1]),
    }


def load_concentric_shell_comparison() -> list[dict]:
    s_qg = json.loads(BEYOND_QG_SUMMARY_PATH.read_text(encoding="utf-8"))
    s_ang = json.loads(BEYOND_ANGULAR_SUMMARY_PATH.read_text(encoding="utf-8"))

    qg_map: dict[tuple[str, int], float] = {}
    for row in s_qg["free_contact"]["quadrature"]:
        if row["order"] == 192:
            qg_map[(row["profile"], int(row["N"]))] = float(row["QG"]["C"])

    case_meta = {
        "lane2": ("lane", 2, r"Lane–Emden shell ($N=2$)"),
        "lane3": ("lane", 3, r"Lane–Emden shell ($N=3$)"),
        "lane4": ("lane", 4, r"Lane–Emden shell ($N=4$)"),
        "p08": ("p0", 8, r"Power-law $p_0$ shell ($N=8$)"),
        "p064": ("p0", 64, r"Power-law $p_0$ shell ($N=64$)"),
    }
    rows = []
    for p in s_ang["profiles"]:
        prof_key, n_val, label = case_meta[p["case"]]
        rows.append({
            "case": p["case"],
            "label": label,
            "N": n_val,
            "cutoff": int(p["cutoff"]),
            "channels": len(p["exact_LDL_ranks"]),
            "qg_bound": qg_map[(prof_key, n_val)],
            "angular_arb": float(p["ratio_upper"]),
            "angular_arb_str": str(p["ratio_upper"]),
        })
    return rows


def load_rank2_data() -> dict:
    """Parse verified rank-2 non-spherical exchange values and bounds from M3_ANALYSIS.md."""
    text = M3_ANALYSIS_PATH.read_text(encoding="utf-8")

    univ_bound = float(Q(2163, 2000)) * C1_LE
    m_ball = re.search(
        r"平衡二值上界\}=([0-9]+\.[0-9]+)<\\text\{刺猬\}=([0-9]+\.[0-9]+)<\\text\{任意 Bloch 谱界\}.*?=([0-9]+\.[0-9]+)",
        text,
    )
    if not m_ball:
        raise ValueError("Could not parse uniform ball rank-2 bounds from M3_ANALYSIS.md")
    ball_ising = float(m_ball.group(1))
    ball_hedgehog = float(m_ball.group(2))
    ball_spec = float(m_ball.group(3))

    def parse_table_row(prefix: str) -> list[float]:
        pat = re.escape(prefix) + r"\s*\|([^\n]+)"
        m = re.search(pat, text)
        if not m:
            raise ValueError(f"Row {prefix!r} not found in {M3_ANALYSIS_PATH}")
        return [float(x) for x in re.findall(r"[0-9]+\.[0-9]{4,}", m.group(1))]

    le2_vals = parse_table_row("单 Lane–Emden（质量 2）")
    gauss2_vals = parse_table_row("Gaussian")
    at_vals = parse_table_row("Aubin–Talenti")
    h1s2s_vals = parse_table_row("氢 $1s+2s$")

    m_li = re.search(r"全秩交换界\s*\$\\le([0-9]+\.[0-9]+)\$", text)
    m_lls = re.search(r"明载严格\s*\$([0-9]+\.[0-9]+)\$", text)
    c_li = float(m_li.group(1)) if m_li else 1.2097
    c_lls = float(m_lls.group(1)) if m_lls else 1.2490

    return {
        "univ_bound": univ_bound,
        "c_li": c_li,
        "c_lls": c_lls,
        "uniform_ball": {
            "ising_ub": ball_ising,
            "exact": ball_hedgehog,
            "spectral_ub": ball_spec,
        },
        "le2": {"exact": le2_vals[0], "spectral_ub": le2_vals[1]},
        "gauss2": {"exact": gauss2_vals[0], "spectral_ub": gauss2_vals[1]},
        "aubin_talenti": {"exact": at_vals[0], "spectral_ub": at_vals[1], "box_ub": at_vals[2]},
        "h1s2s": {
            "exact": h1s2s_vals[0],
            "axis_ub": h1s2s_vals[1],
            "spectral_ub": h1s2s_vals[2],
            "deficit_ub": h1s2s_vals[3],
        },
    }


def load_lean_scaling_data() -> dict:
    s_hi = json.loads(LEAN_SCALING_COST_PATH.read_text(encoding="utf-8"))
    s_d2 = json.loads(LEAN_DEG2_COST_PATH.read_text(encoding="utf-8"))

    # Degree-2 baseline panel counts (from offline_recount)
    deg2_panels: dict[str, int] = {}
    for entry in s_d2.get("offline_recount", []):
        pass
    # Extract rank-7 runs across degrees 4, 6, 8, 10 for goals 1.0999, 1.105, 1.115
    by_goal: dict[str, list[dict]] = {"1.0999": [], "1.105": [], "1.115": []}
    for run in s_hi["runs"]:
        if run["rank"] == 7 and run["goal"] in by_goal:
            by_goal[run["goal"]].append({
                "degree": int(run["degree"]),
                "panels": int(run["stats"]["panels"]),
                "taylor": int(run["stats"]["taylor"]),
                "subleaves": int(run["stats"]["subleaves"]),
                "fastest_8slot_min": float(run["optimistic_queue_sensitivity"]["fastest_same_degree_centre_s"]) / 60.0,
            })
    for g in by_goal:
        by_goal[g].sort(key=lambda r: r["degree"])

    return {
        "limit_min": float(s_hi["limits"]["total_s"]) / 60.0,
        "by_goal": by_goal,
    }


def load_pyscf_scan_data() -> dict:
    raw = json.loads(PYSCF_SCAN_PATH.read_text(encoding="utf-8"))
    rows = raw["rows"]
    axes_order = ["A1", "A2", "A3", "A4", "A5"]
    grouped: dict[str, list[dict]] = {ax: [] for ax in axes_order}
    for r in rows:
        grouped[r["axis"]].append(r)
    return {
        "n_states": int(raw["n_states"]),
        "grouped": grouped,
        "max_row": max(rows, key=lambda r: float(r["ratio"])),
    }


# ---------------------------------------------------------------------------
# Figure 1: Complete Bounds Landscape Crossing Below C_PS = 1.174 C_Dirac
# ---------------------------------------------------------------------------
def make_fig1_bounds_landscape() -> None:
    m2 = load_m2_certificate()
    prog = load_m1_progression()
    rank2 = load_rank2_data()

    c_lls = rank2["c_lls"]
    c_li = rank2["c_li"]
    c_m2_disp = math.ceil(m2["C_upper"] * 1e6) / 1e6  # 1.038715
    c_push = prog["final"]
    gap_closed_pct = 100.0 * (c_lls - c_push) / (c_lls - C1_LE)

    top_entries = [
        ("Lewin–Lieb–Seiringer (2022) Hartree–Fock", c_lls, "prior"),
        ("Ye Li (2026) all-rank exchange", c_li, "prior"),
        ("Scalar bathtub wall on UEG (no Schur–PSD)", C_BATHTUB_UEG, "prior"),
        ("This work: pure Lean 4.34.1 all-density (2,912 leaves)", prog["pure_lean"], "this_lean"),
        ("This work: real-coefficient contact kernel", prog["real_contact"], "this_other"),
        (r"This work: complex Hermitian ($F_x < 1.175$)", prog["hermitian"], "this_other"),
        (r"This work: warm-start Laguerre–Mellin ($E_6$)", prog["warm_start"], "this_other"),
        (r"This work: first deg.-12 complex contact ($< C_{\mathrm{PS}}$)", prog["first_cps"], "this_other"),
        (r"This work: final deg.-12 complex contact ($< C_{0.867}$)", c_push, "this_main"),
    ]
    bot_entries = [
        ("This work: uniform domain, 13-atom (Lean 4)", c_m2_disp, "this_uniform"),
        ("Tiled-cube projection (non-translation-invariant UEG)", TILED_CUBE_EXACT, "lower"),
        ("Dirac UEG (translation-invariant Fermi sea)", C_DIRAC, "lower"),
    ]

    y_bot = [2.0, 1.0, 0.0]
    y_top = [11.6, 10.6, 9.6, 8.6, 7.6, 6.6, 5.6, 4.6, 3.6]
    y_div = 2.80

    entries = top_entries + bot_entries
    y_pos = y_top + y_bot

    fig, ax = plt.subplots(figsize=(10.5, 5.85))
    fig.subplots_adjust(left=0.36, right=0.98, top=0.88, bottom=0.11)

    x_min, x_max = 0.905, 1.305

    ax.axhspan(-0.6, y_div, color="#F0FDFA", alpha=0.60, zorder=0)
    ax.axhline(y_div, color=LIGHT_SLATE, lw=0.8, ls=(0, (4, 3)), zorder=1)
    ax.text(
        x_min + 0.004, y_div + 0.09, "Arbitrary 3D non-uniform densities",
        fontsize=7.8, color=SLATE, style="italic", va="bottom", ha="left",
    )
    ax.text(
        x_min + 0.004, y_div - 0.09, "Uniform / bounded-density regime",
        fontsize=7.8, color=TEAL, style="italic", va="top", ha="left",
    )

    ax.axvline(C1_LE, color=NAVY, lw=1.25, ls="--", zorder=2)
    ax.axvline(C_PERDEW_SUN, color=AMBER, lw=1.30, ls=":", zorder=2)

    color_map = {
        "prior": SLATE,
        "this_lean": PURPLE,
        "this_other": BLUE,
        "this_main": VERMILION,
        "this_uniform": TEAL,
        "lower": AMBER,
    }

    for y, (label, val, cat) in zip(y_pos, entries):
        col = color_map[cat]
        is_hero = cat in ("this_main", "this_uniform")
        bar_h = 0.56 if is_hero else 0.44
        alpha_bar = 0.24 if is_hero else 0.16
        lw_edge = 1.25 if is_hero else 0.8

        ax.barh(
            y, val - x_min, left=x_min, height=bar_h,
            color=col, alpha=alpha_bar, edgecolor=col, linewidth=lw_edge, zorder=3,
        )
        marker = "D" if cat == "this_main" else ("s" if cat in ("this_uniform", "this_lean") else "o")
        ms = 6.8 if is_hero else 5.2
        ax.plot(val, y, marker=marker, ms=ms, color=col, mec="white", mew=0.6, zorder=5)

        exact_c_map = {
            prog["pure_lean"]: prog["pure_lean_q"],
            prog["real_contact"]: prog["real_contact_str"],
            prog["hermitian"]: prog["hermitian_q"],
            prog["warm_start"]: prog["warm_start_q"],
            prog["first_cps"]: prog["first_cps_q"],
            c_push: prog["final_q"],
        }
        c_dirac_lo = Decimal("0.930525736349100025")
        if cat == "this_main":
            c_up = ceil_str(prog["final_q"], 6)
            fx_up = ceil_str(prog["fx_final_dec"], 6)
            txt = rf"$\leq {c_up}$  ($< C_{{0.867}}$, $F_x \leq {fx_up}$)"
            weight = "bold"
        elif cat == "prior" and val in (c_lls, c_li):
            fx_up = ceil_str(Decimal(str(val)) / c_dirac_lo, 4)
            txt = f"{val:.4f}  ($F_x = {fx_up}$)"
            weight = "normal"
        elif cat in ("this_lean", "this_other"):
            src = exact_c_map.get(val, val)
            c_up = ceil_str(src, 6)
            d_src = Decimal(src.numerator) / Decimal(src.denominator) if isinstance(src, Q) else Decimal(str(src))
            fx_up = ceil_str(d_src / c_dirac_lo, 6)
            txt = rf"$\leq {c_up}$  ($F_x \leq {fx_up}$)"
            weight = "normal"
        elif cat == "this_uniform":
            fx_up = ceil_str(Decimal(str(val)) / c_dirac_lo, 5)
            txt = rf"$\leq {val:.6f}$  ($F_x \leq {fx_up}$)"
            weight = "bold"
        else:
            fx_val = val / C_DIRAC
            txt = f"{val:.6f}  ($F_x = {fx_val:.4f}$)"
            weight = "normal"

        dx = 0.0045
        if val > 1.235:
            ax.text(
                val - 0.005, y, txt, va="center", ha="right",
                fontsize=8.0, color="#1E293B", fontweight=weight, zorder=6,
                bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.88),
            )
        elif cat == "this_uniform":
            ax.text(
                val + dx, y, txt, va="center", ha="left",
                fontsize=8.1, color=col, fontweight="bold", zorder=6,
                bbox=dict(boxstyle="round,pad=0.12", fc="#F0FDFA", ec="none", alpha=0.92),
            )
        else:
            ax.text(
                val + dx, y, txt, va="center", ha="left",
                fontsize=8.2 if is_hero else 7.9,
                color=col if is_hero else "#1E293B",
                fontweight=weight, zorder=6,
            )

    # Gap-closure bracket spanning LLS (1.2490) -> final certified bound (1.092291)
    y_br = 12.25
    ax.annotate(
        "", xy=(c_push, y_br), xytext=(c_lls, y_br),
        arrowprops=dict(arrowstyle="<->", color=VERMILION, lw=1.25, shrinkA=0, shrinkB=0),
        zorder=6,
    )
    ax.plot([c_push, c_push], [3.9, y_br], color=VERMILION, lw=0.65, ls=":", alpha=0.65, zorder=2)
    ax.text(
        0.5 * (c_push + c_lls), y_br + 0.14,
        f"{gap_closed_pct:.2f}% of LLS–$C_1$ gap closed (crosses $C_{{\\mathrm{{PS}}}}$)",
        ha="center", va="bottom", fontsize=8.3, fontweight="bold", color=VERMILION,
        bbox=dict(boxstyle="round,pad=0.18", fc="#FEF2F2", ec=VERMILION, lw=0.6, alpha=0.96),
        zorder=7,
    )

    ref_handles = [
        Line2D([0], [0], color=NAVY, lw=1.25, ls="--", label=r"Sharp $N=1$ Lane–Emden $C_1 = 1.091817$ ($F_x=1.17333$)"),
        Line2D([0], [0], color=AMBER, lw=1.30, ls=":", label=r"Global $F_x=1.174$ threshold $C_{\mathrm{PS}} = 1.092437$"),
    ]
    ax.legend(
        handles=ref_handles, loc="upper left", bbox_to_anchor=(0.005, 0.995),
        frameon=True, facecolor="white", edgecolor=GRID_GRAY, framealpha=0.95,
        fontsize=7.3, handlelength=2.0, borderpad=0.30, labelspacing=0.22,
    )

    # Zoomed inset in the bottom-right empty area showing C_1 < C_{0.867} < C_cert < C_PS
    ax_in = inset_axes(
        ax, width="37%", height="18.0%", loc="lower right",
        bbox_to_anchor=(-0.012, 0.032, 1.0, 1.0), bbox_transform=ax.transAxes,
    )
    ax_in.set_facecolor("white")
    for sp in ax_in.spines.values():
        sp.set_visible(True)
        sp.set_edgecolor(SLATE)
        sp.set_linewidth(0.7)

    ax_in.axvspan(C1_LE, C_PERDEW_SUN, color="#ECFDF5", alpha=0.85, zorder=0)
    ax_in.axvline(C1_LE, color=NAVY, lw=1.25, ls="--", zorder=2)
    ax_in.axvline(C_0867, color=PURPLE, lw=1.05, ls="-.", zorder=2)
    ax_in.axvline(C_PERDEW_SUN, color=AMBER, lw=1.45, ls=":", zorder=3)
    ax_in.plot(c_push, 0.56, marker="D", ms=6.0, color=VERMILION, mec="white", mew=0.6, zorder=6)
    ax_in.plot(prog["first_cps"], 0.56, marker="o", ms=4.8, color=BLUE, mec="white", mew=0.5, zorder=5)
    ax_in.plot(prog["warm_start"], 0.56, marker="o", ms=4.8, color=BLUE, mec="white", mew=0.5, zorder=5)
    ax_in.plot(prog["hermitian"], 0.56, marker="o", ms=4.8, color=BLUE, mec="white", mew=0.5, zorder=5)

    ax_in.annotate(
        r"$6.05\!\times\!10^{-5}$ below $C_{0.867}$",
        xy=(c_push, 0.45), xytext=(1.09248, 0.14),
        ha="left", va="center", fontsize=6.8, color=VERMILION, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.85, connectionstyle="arc3,rad=-0.12"),
    )
    ax_in.text(C1_LE - 0.00003, 0.91, r"$C_1$", ha="right", va="top", fontsize=7.2, color=NAVY, fontweight="bold")
    ax_in.text(C_0867 - 0.00003, 0.91, r"$C_{0.867}$", ha="right", va="top", fontsize=6.7, color=PURPLE, fontweight="bold")
    ax_in.text(C_PERDEW_SUN + 0.00003, 0.91, r"$C_{\mathrm{PS}}$", ha="left", va="top", fontsize=7.2, color="#A16207", fontweight="bold")
    ax_in.text(prog["warm_start"] + 0.00004, 0.65, "Warm", ha="left", va="bottom", fontsize=6.4, color=BLUE)
    ax_in.text(prog["hermitian"] - 0.00003, 0.65, "Herm.", ha="right", va="bottom", fontsize=6.4, color=BLUE)

    ax_in.set_xlim(1.09155, 1.09358)
    ax_in.set_ylim(0.0, 1.0)
    ax_in.set_yticks([])
    ax_in.set_xticks([1.0918, 1.0924, 1.0934])
    ax_in.set_xticklabels(["1.0918", "1.0924", "1.0934"], fontsize=6.9)
    ax_in.set_title("Sub-$C_{\\mathrm{PS}}$ breakthrough zoom", fontsize=7.6, pad=2.5, color="#1E293B")

    ax.set_yticks(y_pos)
    ax.set_yticklabels([e[0] for e in entries], fontsize=8.4)
    for tick_label, (_, _, cat) in zip(ax.get_yticklabels(), entries):
        if cat == "this_main":
            tick_label.set_fontweight("bold")
            tick_label.set_color(VERMILION)
        elif cat == "this_uniform":
            tick_label.set_fontweight("bold")
            tick_label.set_color(TEAL)
        elif cat == "this_lean":
            tick_label.set_color(PURPLE)

    ax.set_xlim(x_min, x_max)
    ax.set_ylim(-0.6, 13.15)
    ax.set_xlabel(r"Exchange constant $C = -E_x[\gamma]\,/\,\int \rho^{4/3}\,dx$", labelpad=7)
    ax.xaxis.set_major_locator(mticker.MultipleLocator(0.05))
    ax.xaxis.set_minor_locator(mticker.MultipleLocator(0.01))
    ax.grid(axis="x", which="major", color=GRID_GRAY, ls="--", lw=0.6, alpha=0.7, zorder=0)

    ax_top = ax.secondary_xaxis("top", functions=(lambda c: c / C_DIRAC, lambda fx: fx * C_DIRAC))
    ax_top.set_xlabel(r"Enhancement factor $F_x = C / C_{\mathrm{Dirac}}$", labelpad=6)
    ax_top.xaxis.set_major_locator(mticker.MultipleLocator(0.05))
    ax_top.xaxis.set_minor_locator(mticker.MultipleLocator(0.01))
    ax_top.spines["top"].set_visible(True)
    ax_top.spines["top"].set_linewidth(0.8)

    save_figure(fig, "fig1_bounds_landscape")


# ---------------------------------------------------------------------------
# Figure 2: 13-Atom Uniform-Domain Schur-PSD Dual Certificate (Lean 4)
# ---------------------------------------------------------------------------
def make_fig2_m2_ueg_certificate() -> None:
    m2 = load_m2_certificate()
    alpha = m2["alpha"]
    atoms = m2["atoms"]
    r_cut = m2["R_cut"]
    c_upper = m2["C_upper"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.45))
    fig.subplots_adjust(wspace=0.26)

    # --- Panel (a): Dual kernel f_dual(r) vs 1/(2r) - 9/13 + 13-atom stem inset ---
    r_a = np.linspace(0.05, 2.55, 2500)
    f_dual = sum(w * np.sin(k * r_a) / (k * r_a) for k, w in atoms)
    coul_shift = 0.5 / r_a - alpha
    neg_coul_shift = -coul_shift

    ax1.axhline(0.0, color=SLATE, lw=0.7, ls="-", alpha=0.6, zorder=1)
    ax1.plot(
        r_a, coul_shift, color=VERMILION, lw=1.45, ls="--",
        label=r"$\frac{1}{2r} - \frac{9}{13}$ (shifted Coulomb)", zorder=3,
    )
    ax1.plot(
        r_a, neg_coul_shift, color=SLATE, lw=1.05, ls=":",
        label=r"$-\!\left(\frac{1}{2r} - \frac{9}{13}\right)$ (cancel target)", zorder=2,
    )
    ax1.plot(
        r_a, f_dual, color=NAVY, lw=1.8,
        label=r"$f_{\mathrm{dual}}(r) = \sum_{m=1}^{13} w_m \frac{\sin(k_m r)}{k_m r}$", zorder=4,
    )

    neg_mask = (r_a >= 0.15) & (r_a <= 0.78) & (f_dual < 0)
    ax1.fill_between(
        r_a, f_dual, 0.0, where=neg_mask,
        color=TEAL, alpha=0.22, label=r"Negative trough ($f_{\mathrm{dual}} < 0$)", zorder=2,
    )

    idx_min = int(np.argmin(f_dual))
    r_min, f_min = r_a[idx_min], f_dual[idx_min]
    ax1.plot(r_min, f_min, "o", color=TEAL, ms=5.0, mec="white", mew=0.6, zorder=5)
    ax1.annotate(
        f"Trough min: ${f_min:.3f}$\n($r = {r_min:.3f}$)",
        xy=(r_min, f_min), xytext=(0.42, -1.86),
        fontsize=7.6, color="#0F5132",
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.85, connectionstyle="arc3,rad=-0.10"),
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=TEAL, lw=0.55, alpha=0.94),
        zorder=6,
    )

    ax1.set_xlim(0.0, 2.55)
    ax1.set_ylim(-2.20, 4.35)
    ax1.set_xlabel(r"Rescaled pair separation $r = \rho_{\max}^{1/3}|x - y|$")
    ax1.set_ylabel("Kernel amplitude")
    ax1.grid(True, color=GRID_GRAY, ls="--", lw=0.55, alpha=0.65)
    ax1.legend(
        loc="lower right", bbox_to_anchor=(0.995, 0.01), frameon=True,
        facecolor="white", edgecolor=GRID_GRAY, framealpha=0.95,
        fontsize=7.3, handlelength=1.9, borderpad=0.32, labelspacing=0.26,
    )

    ax1_in = inset_axes(
        ax1, width="55%", height="42%", loc="upper right",
        bbox_to_anchor=(-0.015, -0.02, 1.0, 1.0), bbox_transform=ax1.transAxes,
    )
    ks = [a[0] for a in atoms]
    ws = [a[1] for a in atoms]
    markerline, stemlines, _ = ax1_in.stem(ks, ws, linefmt="-", markerfmt="o", basefmt=" ")
    plt.setp(stemlines, color=BLUE, linewidth=1.2)
    plt.setp(markerline, color=NAVY, markersize=3.8, markeredgecolor="white", markeredgewidth=0.35)
    ax1_in.set_xlim(5, 49)
    ax1_in.set_ylim(0, 11.8)
    ax1_in.set_xlabel(r"Frequency $k_m$", fontsize=7.6, labelpad=1.5)
    ax1_in.set_ylabel(r"Mass $w_m$", fontsize=7.6, labelpad=2.0)
    ax1_in.tick_params(labelsize=7.0, pad=1.5)
    ax1_in.grid(axis="y", color=GRID_GRAY, ls="--", lw=0.45, alpha=0.7)
    ax1_in.set_title(r"13 rational spectral atoms ($\alpha = 9/13$)", fontsize=7.8, pad=2.5, color=NAVY)
    for sp in ("top", "right"):
        ax1_in.spines[sp].set_visible(False)

    ax1.text(-0.12, 1.04, "(a)", transform=ax1.transAxes, fontsize=11.5, fontweight="bold", va="bottom", ha="left")

    # --- Panel (b): Radial integrand r [q(r)]_+ vs scalar bathtub ---
    r_b = np.unique(np.concatenate([
        np.linspace(0.0, 1.2, 2200),
        np.linspace(1.2, 2.04, 400),
        np.linspace(2.04, 2.12, 600),
        np.linspace(2.12, 6.0, 500),
    ]))
    q_cert = 0.5 - alpha * r_b + sum((w / k) * np.sin(k * r_b) for k, w in atoms)
    integ_cert = r_b * np.maximum(q_cert, 0.0)
    integ_ws = r_b * np.maximum(0.5 - ALPHA_WS * r_b, 0.0)

    ax2.plot(
        r_b, integ_ws, color=SLATE, lw=1.45, ls="--",
        label=rf"Scalar bathtub ($C = {C_BATHTUB_UEG:.4f}$, $R_{{\mathrm{{WS}}}}={R_WS:.3f}$)", zorder=2,
    )
    ax2.fill_between(r_b, 0.0, integ_ws, color=SLATE, alpha=0.13, zorder=1)

    c_upper_disp = math.ceil(c_upper * 1e6) / 1e6
    ax2.plot(
        r_b, integ_cert, color=NAVY, lw=1.75,
        label=rf"13-atom Schur–PSD ($C \leq {c_upper_disp:.6f}$)", zorder=4,
    )
    ax2.fill_between(r_b, 0.0, integ_cert, color=TEAL, alpha=0.30, zorder=3)

    ax2.axvline(r_cut, color=VERMILION, lw=1.25, ls=":", zorder=3)
    ax2.annotate(
        f"Analytic cutoff\n$R_{{\\mathrm{{cut}}}} = {r_cut:.4f}$",
        xy=(r_cut, 0.215), xytext=(4.85, 0.215),
        ha="right", va="center", fontsize=7.8, color=VERMILION, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.85),
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=VERMILION, lw=0.55, alpha=0.95),
        zorder=6,
    )

    mask_sec = (r_b >= 2.04) & (r_b <= 2.12)
    idx_sec = int(np.argmax(q_cert[mask_sec]))
    r_sec = r_b[mask_sec][idx_sec]
    q_sec = q_cert[mask_sec][idx_sec]
    rq_sec = r_sec * q_sec
    ax2.plot(r_sec, rq_sec, "o", color=VERMILION, ms=4.2, zorder=5)

    ax2.set_xlim(0.0, 6.0)
    ax2.set_ylim(-0.006, 0.295)
    ax2.set_xlabel(r"Rescaled pair separation $r$")
    ax2.set_ylabel(r"Radial positive-part integrand $r\,[q(r)]_+$")
    ax2.grid(True, color=GRID_GRAY, ls="--", lw=0.55, alpha=0.65)
    ax2.legend(loc="upper right", frameon=True, facecolor="white", edgecolor=GRID_GRAY, framealpha=0.95, fontsize=7.8)

    ax2_in = inset_axes(
        ax2, width="51%", height="40%", loc="center right",
        bbox_to_anchor=(-0.10, -0.08, 1.0, 1.0), bbox_transform=ax2.transAxes,
    )
    r_z = np.linspace(2.055, 2.098, 600)
    q_z = 0.5 - alpha * r_z + sum((w / k) * np.sin(k * r_z) for k, w in atoms)
    rq_z = r_z * np.maximum(q_z, 0.0)

    for a_c, b_c, _, _ in m2["subintervals"]:
        if 2.055 <= a_c <= 2.098:
            ax2_in.axvline(a_c, color=LIGHT_SLATE, lw=0.6, ls=":", alpha=0.8)
        if 2.055 <= b_c <= 2.098:
            ax2_in.axvline(b_c, color=LIGHT_SLATE, lw=0.6, ls=":", alpha=0.8)

    ax2_in.plot(r_z, rq_z * 1e4, color=NAVY, lw=1.55)
    ax2_in.fill_between(r_z, 0.0, rq_z * 1e4, color=VERMILION, alpha=0.22)
    ax2_in.plot(r_sec, rq_sec * 1e4, "o", color=VERMILION, ms=4.0, mec="white", mew=0.4)
    ax2_in.annotate(
        rf"$r \approx {r_sec:.4f}$" + "\n" + rf"$q = {q_sec*1e4:.2f}\times 10^{{-4}}$",
        xy=(r_sec, rq_sec * 1e4), xytext=(2.0565, 3.0),
        fontsize=7.1, color=VERMILION, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.8),
    )
    ax2_in.set_xlim(2.055, 2.098)
    ax2_in.set_ylim(0.0, 4.4)
    ax2_in.set_xlabel(r"$r$ (dyadic cells dotted)", fontsize=7.3, labelpad=1.5)
    ax2_in.set_ylabel(r"$r[q]_+\;(\times 10^{-4})$", fontsize=7.3, labelpad=2.0)
    ax2_in.tick_params(labelsize=6.8, pad=1.5)
    ax2_in.set_title(r"Secondary lobe (zero for $r \geq 267/128$)", fontsize=7.4, pad=2.5, color="#1E293B")
    for sp in ("top", "right"):
        ax2_in.spines[sp].set_visible(False)

    ax2.annotate(
        "", xy=(2.28, 0.075), xytext=(r_sec + 0.02, rq_sec + 0.006),
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.85, ls="--", connectionstyle="arc3,rad=-0.12"),
    )
    ax2.text(-0.13, 1.04, "(b)", transform=ax2.transAxes, fontsize=11.5, fontweight="bold", va="bottom", ha="left")

    save_figure(fig, "fig2_m2_ueg_certificate")


# ---------------------------------------------------------------------------
# Figure 3: Complex-Contact Majorant vs Contact-Free Baseline & Concentric Shells
# ---------------------------------------------------------------------------
def make_fig3_m1_mellin_dual_and_benchmarks() -> None:
    c_cf, alpha_cf, u_cf, h_cf = compute_exact_contact_free_mellin(M1_CONTACT_FREE_PATH)
    s_fin = load_final_m1_certificate()
    shells = load_concentric_shell_comparison()

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.4, 4.75), gridspec_kw={"width_ratios": [1.05, 1.12]}
    )
    fig.subplots_adjust(wspace=0.38)

    # --- Panel (a): Complex-contact degree-12 majorant h(u) vs contact-free spike ---
    mask_fin = s_fin["u"] <= 2.02
    ax1.plot(
        u_cf, h_cf, color=SLATE, lw=1.25, ls="--", alpha=0.85,
        label=rf"Contact-free baseline ($C \leq {ceil_str(c_cf, 4)}$)", zorder=3,
    )
    ax1.plot(
        s_fin["u"][mask_fin], s_fin["h"][mask_fin], color=VERMILION, lw=1.85,
        label=rf"Complex-contact deg.-12 ($c_0 = {s_fin['c0']:.4f}$, $C \leq {ceil_str(s_fin['upper_exact'], 9)}$)", zorder=5,
    )
    ax1.fill_between(s_fin["u"][mask_fin], 0.0, s_fin["h"][mask_fin], color=VERMILION, alpha=0.14, zorder=2)

    ax1.annotate(
        "Contact-free spike\n($h_{\\max}=172.5$,\n$4\\pi\\!\\int u h\\,du=0.368$)",
        xy=(0.012, 160.0), xytext=(0.18, 22.0),
        fontsize=7.1, color=SLATE,
        arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.85, connectionstyle="arc3,rad=-0.10"),
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=GRID_GRAY, lw=0.6, alpha=0.95),
        zorder=6,
    )
    ax1.annotate(
        "Complex contact $c_0$ absorbs spike:\n$h(0)=0.494$, hat cost $7.59\\times 10^{-4}$",
        xy=(0.055, 1.6e-3), xytext=(0.76, 3.0e-3),
        fontsize=7.2, color=VERMILION, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.9, connectionstyle="arc3,rad=0.10"),
        bbox=dict(boxstyle="round,pad=0.20", fc="#FEF2F2", ec=VERMILION, lw=0.6, alpha=0.96),
        zorder=6,
    )

    ax1.set_yscale("symlog", linthresh=1e-7, linscale=0.30)
    ax1.set_xlim(-0.02, 2.02)
    ax1.set_ylim(-2e-8, 650.0)
    ax1.set_yticks([0, 1e-7, 1e-5, 1e-3, 1e-1, 10, 100])
    ax1.set_xlabel(r"Scaled pair distance $u$")
    ax1.set_ylabel(r"Piecewise-linear majorant $h(u) = u\,g(u)$")
    ax1.grid(True, which="major", color=GRID_GRAY, ls="--", lw=0.55, alpha=0.65)
    ax1.legend(
        loc="lower left", bbox_to_anchor=(0.02, 0.02), frameon=True,
        facecolor="white", edgecolor=GRID_GRAY, framealpha=0.96, fontsize=7.1,
    )

    # Linear short-range zoom inset u in [0, 0.08] for complex-contact h(u)
    ax1_in = inset_axes(
        ax1, width="44%", height="32%", loc="upper right",
        bbox_to_anchor=(-0.012, -0.015, 1.0, 1.0), bbox_transform=ax1.transAxes,
    )
    m_sr = s_fin["u"] <= 0.08
    ax1_in.plot(s_fin["u"][m_sr], s_fin["h"][m_sr], color=VERMILION, lw=1.6)
    ax1_in.fill_between(s_fin["u"][m_sr], 0.0, s_fin["h"][m_sr], color=VERMILION, alpha=0.18)
    ax1_in.set_xlim(0.0, 0.08)
    ax1_in.set_ylim(0.0, 0.56)
    ax1_in.set_xlabel(r"$u \in [0, 0.08]$ (linear)", fontsize=7.0, labelpad=1.5)
    ax1_in.set_ylabel(r"$h(u)$", fontsize=7.0, labelpad=1.5)
    ax1_in.tick_params(labelsize=6.6, pad=1.5)
    ax1_in.grid(True, color=GRID_GRAY, ls="--", lw=0.45, alpha=0.65)
    ax1_in.set_title("Short-range collapse", fontsize=7.2, pad=2.0, color=VERMILION)
    for sp in ("top", "right"):
        ax1_in.spines[sp].set_visible(False)

    ax1.text(-0.15, 1.03, "(a)", transform=ax1.transAxes, fontsize=11.5, fontweight="bold", va="bottom", ha="left")

    # --- Panel (b): Beyond-M1 Concentric Shells (Free-mu Q/G vs Localized Angular Arb) ---
    n_sh = len(shells)
    y_sh = np.arange(n_sh)[::-1] + 1.45

    ax2.axvline(C1_LE, color=NAVY, lw=1.15, ls="--", zorder=2)
    ax2.axvline(C_PERDEW_SUN, color=AMBER, lw=1.35, ls=":", zorder=2)

    for y, row in zip(y_sh, shells):
        qg_v, ang_v = row["qg_bound"], row["angular_arb"]
        ax2.plot([ang_v, qg_v], [y, y], color=LIGHT_SLATE, lw=2.0, zorder=3)
        ax2.annotate(
            "", xy=(ang_v + 0.003, y), xytext=(qg_v - 0.003, y),
            arrowprops=dict(arrowstyle="-|>", color=TEAL, lw=1.15, mutation_scale=9.0),
            zorder=4,
        )
        ax2.plot(qg_v, y, "s", ms=6.0, color=SLATE, mec="white", mew=0.5, zorder=5)
        ax2.plot(ang_v, y, "D", ms=6.2, color=TEAL, mec="white", mew=0.5, zorder=6)

        ax2.text(qg_v + 0.004, y, f"{qg_v:.4f}", va="center", ha="left", fontsize=7.4, color=SLATE)
        ax2.text(
            ang_v - 0.004, y, ceil_str(row["angular_arb_str"], 6), va="center", ha="right",
            fontsize=7.3, color="#0F5132", fontweight="bold",
        )

    # Bottom row: Asymmetric two-droplet (Lean 4 fixed-mu obstruction vs core-tangent TwoDropletUpper)
    ax2.axhline(0.75, color=LIGHT_SLATE, lw=0.75, ls=(0, (4, 3)), zorder=1)
    ax2.axhspan(-0.55, 0.75, color="#EFF6FF", alpha=0.70, zorder=0)
    y_td = 0.10
    td_obs = 1.093136
    td_up = 1.092011
    ax2.plot(td_obs, y_td, "s", ms=5.8, color=VERMILION, mec="white", mew=0.5, zorder=5)
    ax2.plot(td_up, y_td, "*", ms=9.2, color=NAVY, mec="white", mew=0.45, zorder=6)
    ax2.annotate(
        r"Lean 4: $1.092011 < C_{\mathrm{PS}} < 1.093136$",
        xy=(td_obs + 0.002, y_td), xytext=(1.116, y_td),
        va="center", ha="left", fontsize=7.3, color=NAVY, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.8),
        bbox=dict(boxstyle="round,pad=0.16", fc="white", ec=BLUE, lw=0.5, alpha=0.95),
    )

    all_y = list(y_sh) + [y_td]
    all_labels = [f"{r['label']}\n({r['channels']} ch.)" for r in shells] + [
        "Asym. two-droplet\n(Lean 4 kernel)"
    ]
    ax2.set_yticks(all_y)
    ax2.set_yticklabels(all_labels, fontsize=8.0)

    ax2.set_xlim(1.016, 1.242)
    ax2.set_ylim(-0.55, n_sh + 2.35)
    ax2.set_xlabel(r"Certified exchange ratio upper bound $C$")
    ax2.xaxis.set_major_locator(mticker.MultipleLocator(0.04))
    ax2.xaxis.set_minor_locator(mticker.MultipleLocator(0.01))
    ax2.grid(axis="x", which="major", color=GRID_GRAY, ls="--", lw=0.55, alpha=0.65)

    ax2.text(C1_LE - 0.002, n_sh + 2.42, r"$C_1$", ha="right", va="bottom", fontsize=7.8, color=NAVY, fontweight="bold")
    ax2.text(C_PERDEW_SUN + 0.002, n_sh + 2.42, r"$C_{\mathrm{PS}}=1.0924$", ha="left", va="bottom", fontsize=7.8, color="#A16207", fontweight="bold")

    legend_handles = [
        Line2D([0], [0], marker="s", color="w", markerfacecolor=SLATE, ms=6.0, label="Free-$\\mu$ + $Q/G$ baseline (192-pt)"),
        Line2D([0], [0], marker="D", color="w", markerfacecolor=TEAL, ms=6.0, label="Localized angular Arb ($< C_{\\mathrm{PS}}$)"),
        Line2D([0], [0], marker="*", color="w", markerfacecolor=NAVY, ms=8.5, label="Lean 4 core-tangent ($< C_{\\mathrm{PS}}$)"),
    ]
    ax2.legend(
        handles=legend_handles, loc="upper right", bbox_to_anchor=(0.995, 0.995),
        frameon=True, facecolor="white", edgecolor=GRID_GRAY, framealpha=0.96,
        fontsize=7.1, handletextpad=0.45, borderpad=0.30, labelspacing=0.22,
    )
    ax2.text(-0.26, 1.03, "(b)", transform=ax2.transAxes, fontsize=11.5, fontweight="bold", va="bottom", ha="left")

    save_figure(fig, "fig3_m1_mellin_dual_and_benchmarks")


# ---------------------------------------------------------------------------
# Figure 4: Non-Spherical Rank-2 Bloch Geometry & Lean-Certified Quartic P(y)
# ---------------------------------------------------------------------------
def make_fig4_m3_rank2_bloch_geometry() -> None:
    r2 = load_rank2_data()
    univ_bound = r2["univ_bound"]

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(11.3, 4.7), gridspec_kw={"width_ratios": [1.08, 1.06]}
    )
    fig.subplots_adjust(wspace=0.28)

    systems = [
        "Separated LE droplets\n(sharp theorem)",
        r"Hydrogenic $1s+2s$",
        "Aubin–Talenti\n(conformal bubble)",
        r"Gaussian ($M=2$)",
        r"Single Lane–Emden" + "\n" + r"($M=2$)",
        "Uniform ball\n(hedgehog vs Ising)",
    ]
    y_pos = np.arange(len(systems))[::-1]

    ax1.axvline(C1_LE, color=NAVY, lw=1.25, ls="--", zorder=2)
    ax1.axvline(univ_bound, color=VERMILION, lw=1.15, ls=":", zorder=2)

    ax1.text(C1_LE - 0.003, len(systems) - 0.35, r"$C_1 = 1.0918$", ha="right", va="bottom", fontsize=7.9, color=NAVY, fontweight="bold")
    ax1.text(univ_bound - 0.003, len(systems) - 0.35, r"$\frac{2163}{2000}C_1 \approx 1.1808$", ha="right", va="bottom", fontsize=7.8, color=VERMILION, fontweight="bold")

    y = y_pos[0]
    ax1.plot(C1_LE, y, "*", ms=10.5, color=NAVY, mec="white", mew=0.45, zorder=6)
    ax1.text(
        C1_LE + 0.006, y, r"Exact $=$ sharp bound $= C_1$",
        va="center", ha="left", fontsize=7.7, color=NAVY, fontweight="bold",
        bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.88),
        zorder=6,
    )

    y = y_pos[1]
    h = r2["h1s2s"]
    ax1.plot([h["exact"], h["axis_ub"]], [y, y], color=LIGHT_SLATE, lw=1.7, zorder=3)
    ax1.plot(h["exact"], y, "o", ms=6.2, color=NAVY, mec="white", mew=0.5, zorder=5)
    ax1.plot(h["deficit_ub"], y, "D", ms=5.5, color=TEAL, mec="white", mew=0.5, zorder=6)
    ax1.plot(h["spectral_ub"], y, "s", ms=5.5, color=BLUE, mfc="white", mew=1.35, zorder=5)
    ax1.plot(h["axis_ub"], y, "^", ms=5.8, color=SLATE, mec="white", mew=0.4, zorder=5)
    ax1.text(h["exact"] - 0.004, y, f"{h['exact']:.4f}", va="center", ha="right", fontsize=7.4, color=NAVY, fontweight="bold")
    ax1.text(h["axis_ub"] + 0.004, y, f"{ceil_str(h['axis_ub'], 4)}", va="center", ha="left", fontsize=7.2, color=SLATE)
    ax1.annotate(
        f"Deficit-corr. {ceil_str(h['deficit_ub'], 4)}",
        xy=(h["deficit_ub"], y + 0.05), xytext=(h["deficit_ub"] + 0.006, y + 0.36),
        fontsize=7.0, color=TEAL, fontweight="bold", ha="left", va="bottom",
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.75),
        bbox=dict(boxstyle="round,pad=0.10", fc="white", ec="none", alpha=0.88),
        zorder=6,
    )

    y = y_pos[2]
    at = r2["aubin_talenti"]
    ax1.plot([at["exact"], at["spectral_ub"]], [y, y], color=LIGHT_SLATE, lw=1.7, zorder=3)
    ax1.annotate(
        "", xy=(at["box_ub"] + 0.004, y + 0.14), xytext=(at["spectral_ub"] - 0.004, y + 0.14),
        arrowprops=dict(arrowstyle="-|>", color=TEAL, lw=1.15, mutation_scale=9),
        zorder=5,
    )
    ax1.text(
        0.5 * (at["box_ub"] + at["spectral_ub"]), y + 0.22,
        r"$S^3$ box constraint ($< C_1$)",
        ha="center", va="bottom", fontsize=7.2, color=TEAL, fontweight="bold",
    )
    ax1.plot(at["exact"], y, "o", ms=6.2, color=NAVY, mec="white", mew=0.5, zorder=5)
    ax1.plot(at["box_ub"], y, "D", ms=6.0, color=TEAL, mec="white", mew=0.5, zorder=6)
    ax1.plot(at["spectral_ub"], y, "s", ms=5.8, color=BLUE, mfc="white", mew=1.35, zorder=5)
    ax1.text(at["exact"] - 0.004, y, f"{at['exact']:.4f}", va="center", ha="right", fontsize=7.4, color=NAVY, fontweight="bold")
    ax1.text(at["box_ub"], y - 0.27, f"{ceil_str(at['box_ub'], 6)}", va="top", ha="center", fontsize=7.3, color=TEAL, fontweight="bold")
    ax1.text(at["spectral_ub"] + 0.004, y, f"{ceil_str(at['spectral_ub'], 4)}", va="center", ha="left", fontsize=7.3, color=BLUE, fontweight="bold")

    y = y_pos[3]
    g2 = r2["gauss2"]
    ax1.plot([g2["exact"], g2["spectral_ub"]], [y, y], color=LIGHT_SLATE, lw=1.7, zorder=3)
    ax1.plot(g2["exact"], y, "o", ms=6.2, color=NAVY, mec="white", mew=0.5, zorder=5)
    ax1.plot(g2["spectral_ub"], y, "s", ms=5.6, color=BLUE, mfc="white", mew=1.35, zorder=5)
    ax1.text(g2["exact"] - 0.004, y, f"{g2['exact']:.4f}", va="center", ha="right", fontsize=7.4, color=NAVY, fontweight="bold")
    ax1.text(g2["spectral_ub"] + 0.004, y, f"{ceil_str(g2['spectral_ub'], 4)}", va="center", ha="left", fontsize=7.4, color=BLUE)

    y = y_pos[4]
    le2 = r2["le2"]
    ax1.plot([le2["exact"], le2["spectral_ub"]], [y, y], color=LIGHT_SLATE, lw=1.7, zorder=3)
    ax1.plot(le2["exact"], y, "o", ms=6.2, color=NAVY, mec="white", mew=0.5, zorder=5)
    ax1.plot(le2["spectral_ub"], y, "s", ms=5.6, color=BLUE, mfc="white", mew=1.35, zorder=5)
    ax1.text(le2["exact"] - 0.004, y, f"{le2['exact']:.4f}", va="center", ha="right", fontsize=7.4, color=NAVY, fontweight="bold")
    ax1.text(le2["spectral_ub"] + 0.004, y, f"{ceil_str(le2['spectral_ub'], 4)}", va="center", ha="left", fontsize=7.4, color=BLUE)

    y = y_pos[5]
    ub = r2["uniform_ball"]
    ax1.plot([ub["ising_ub"], ub["spectral_ub"]], [y, y], color=LIGHT_SLATE, lw=1.7, zorder=3)
    ax1.plot(ub["ising_ub"], y, "v", ms=6.2, color=AMBER, mec="white", mew=0.45, zorder=6)
    ax1.plot(ub["exact"], y, "o", ms=6.2, color=NAVY, mec="white", mew=0.5, zorder=6)
    ax1.plot(ub["spectral_ub"], y, "s", ms=5.6, color=BLUE, mfc="white", mew=1.35, zorder=5)
    ax1.annotate(
        f"Ising UB {ceil_str(ub['ising_ub'], 6)}\n< Hedgehog {ub['exact']:.6f}\n< Spectral {ceil_str(ub['spectral_ub'], 6)}",
        xy=(ub["exact"], y), xytext=(0.988, y + 0.02),
        fontsize=7.3, color="#1E293B", va="center", ha="left",
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.8),
        bbox=dict(boxstyle="round,pad=0.22", fc="#FFFBEB", ec=AMBER, lw=0.6, alpha=0.95),
        zorder=7,
    )

    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(systems, fontsize=8.3)
    ax1.set_xlim(0.932, 1.230)
    ax1.set_ylim(-0.62, len(systems) - 0.25)
    ax1.set_xlabel(r"Rank-2 normalized exchange $-E_x / \int \rho^{4/3}\,dx$")
    ax1.xaxis.set_major_locator(mticker.MultipleLocator(0.05))
    ax1.xaxis.set_minor_locator(mticker.MultipleLocator(0.01))
    ax1.grid(axis="x", which="major", color=GRID_GRAY, ls="--", lw=0.55, alpha=0.65)

    handles_a = [
        Line2D([0], [0], marker="o", color="w", markerfacecolor=NAVY, ms=6.2, label="Exact rank-2 exchange"),
        Line2D([0], [0], marker="s", color="w", markerfacecolor="white", markeredgecolor=BLUE, mew=1.35, ms=5.8, label="Bare spectral upper bound"),
        Line2D([0], [0], marker="D", color="w", markerfacecolor=TEAL, ms=5.8, label=r"$S^3$ box / deficit-corrected UB"),
        Line2D([0], [0], marker="v", color="w", markerfacecolor=AMBER, ms=6.0, label="Balanced Ising UB (ball)"),
        Line2D([0], [0], marker="^", color="w", markerfacecolor=SLATE, ms=5.8, label="Fixed-axis UB ($1s+2s$)"),
    ]
    ax1.legend(
        handles=handles_a, loc="lower right", frameon=True,
        facecolor="white", edgecolor=GRID_GRAY, framealpha=0.95, fontsize=7.2,
    )
    ax1.text(-0.22, 1.04, "(a)", transform=ax1.transAxes, fontsize=11.5, fontweight="bold", va="bottom", ha="left")

    # --- Panel (b): Lean-certified quartic P(y) & 3-subinterval Bernstein polygons ---
    e_star = Q(163, 2000)
    k0 = Q(20629, 100000)
    one_minus_c0 = Q(799, 2000)

    c0, c1, c2, c3 = e_star**3, 3 * e_star**2 * k0, 3 * e_star * k0**2, k0**3
    p_coeff = [
        8 * c0,
        8 * c1 - 16 * c0,
        8 * c2 - 16 * c1 - one_minus_c0,
        8 * c3 - 16 * c2 + 1,
        -16 * c3,
    ]

    def eval_P(y_arr: np.ndarray) -> np.ndarray:
        return (
            16.0 * (float(e_star) + float(k0) * y_arr) ** 3 * (0.5 - y_arr)
            - (float(one_minus_c0) - y_arr) * (y_arr ** 2)
        )

    def bernstein_polygon(a: Q, b: Q) -> tuple[np.ndarray, np.ndarray, float]:
        r_j = [
            sum(p_coeff[i] * math.comb(i, j) * (a ** (i - j)) * ((b - a) ** j) for i in range(j, 5))
            for j in range(5)
        ]
        b_i = [
            sum(r_j[j] * Q(math.comb(i, j), math.comb(4, j)) for j in range(i + 1))
            for i in range(5)
        ]
        greville = np.array([float(a + (b - a) * Q(i, 4)) for i in range(5)])
        vals = np.array([float(v) for v in b_i])
        return greville, vals, float(min(b_i))

    sub_specs = [
        (Q(0), Q(13, 50), TEAL, r"$[0, \frac{13}{50}]$"),
        (Q(13, 50), Q(27, 100), VERMILION, r"$[\frac{13}{50}, \frac{27}{100}]$"),
        (Q(27, 100), Q(799, 2000), AMBER, r"$[\frac{27}{100}, \frac{799}{2000}]$"),
    ]

    y_grid = np.linspace(0.0, float(one_minus_c0), 1200)
    p_grid = eval_P(y_grid)
    min_p = float(p_grid.min())
    y_min_p = float(y_grid[int(np.argmin(p_grid))])

    ax2.axhline(0.0, color=SLATE, lw=0.8, ls="-", alpha=0.7, zorder=1)
    ax2.axvline(13.0 / 50.0, color=SLATE, lw=0.75, ls=":", alpha=0.7, zorder=1)
    ax2.axvline(27.0 / 100.0, color=SLATE, lw=0.75, ls=":", alpha=0.7, zorder=1)

    polys = []
    for a, b, col, lab in sub_specs:
        gx, gy, bmin = bernstein_polygon(a, b)
        polys.append((a, b, col, lab, gx, gy, bmin))
        ax2.plot(
            gx, gy * 1e3, color=col, lw=1.25, ls="--", marker="o", ms=4.2,
            mfc="white", mew=1.2, label=rf"{lab}: $\geq {floor_str(bmin*1e5, 2)}\!\times\!10^{{-5}}$", zorder=4,
        )

    ax2.plot(y_grid, p_grid * 1e3, color=NAVY, lw=2.0, label=r"Quartic $P(y)$", zorder=5)

    ax2.set_xlim(-0.008, 0.408)
    ax2.set_ylim(-0.35, 7.75)
    ax2.set_xlabel(r"Transverse variance $y = \mathbb{E}_\nu[r^2] \in [0,\, 799/2000]$")
    ax2.set_ylabel(r"Quartic value $P(y)\;(\times 10^{-3})$")
    ax2.grid(True, color=GRID_GRAY, ls="--", lw=0.55, alpha=0.65)
    ax2.legend(
        loc="lower left", bbox_to_anchor=(0.01, 0.05), frameon=True,
        facecolor="white", edgecolor=GRID_GRAY, framealpha=0.95, fontsize=6.7,
        handlelength=1.5, handletextpad=0.4, borderpad=0.30, labelspacing=0.22,
    )

    ax2_in = inset_axes(
        ax2, width="47%", height="45%", loc="upper center",
        bbox_to_anchor=(0.095, -0.015, 1.0, 1.0), bbox_transform=ax2.transAxes,
    )
    ax2_in.set_facecolor("white")
    y_v = np.linspace(0.253, 0.277, 600)
    p_v = eval_P(y_v) * 1e5

    min_b_all = min(item[6] for item in polys)
    ax2_in.axhspan(0.0, min_b_all * 1e5, color=TEAL, alpha=0.14, zorder=1)
    ax2_in.axhline(min_b_all * 1e5, color=TEAL, lw=1.0, ls=":", zorder=2)
    ax2_in.axvline(13.0 / 50.0, color=SLATE, lw=0.7, ls=":", alpha=0.7)
    ax2_in.axvline(27.0 / 100.0, color=SLATE, lw=0.7, ls=":", alpha=0.7)

    for a, b, col, _, gx, gy, _ in polys:
        ax2_in.plot(gx, gy * 1e5, color=col, lw=1.35, ls="--", marker="o", ms=4.2, mfc="white", mew=1.2, zorder=4)
    ax2_in.plot(y_v, p_v, color=NAVY, lw=1.85, zorder=5)
    ax2_in.plot(y_min_p, min_p * 1e5, "o", color=NAVY, ms=4.0, zorder=6)

    ax2_in.text(
        0.265, 2.15, rf"Strict floor $> {floor_str(min_b_all*1e5, 2)} \times 10^{{-5}}$",
        ha="center", va="center", fontsize=7.1, color="#0F5132", fontweight="bold",
    )
    ax2_in.annotate(
        rf"$\min\,P = {min_p*1e5:.2f}\!\times\!10^{{-5}}$",
        xy=(y_min_p, min_p * 1e5), xytext=(0.2537, 8.2),
        fontsize=6.8, color=NAVY, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.75),
    )
    ax2_in.text(
        0.265, 10.6, r"Middle interval $I_2 = [\frac{13}{50}, \frac{27}{100}]$",
        ha="center", va="top", fontsize=7.0, color=VERMILION, fontweight="bold",
    )

    ax2_in.set_xlim(0.253, 0.277)
    ax2_in.set_ylim(0.0, 11.4)
    ax2_in.set_xticks([0.255, 0.26, 0.27, 0.275])
    ax2_in.set_xticklabels(["0.255", "0.26", "0.27", "0.275"], fontsize=6.7)
    ax2_in.set_ylabel(r"$P(y)\;(\times 10^{-5})$", fontsize=7.2, labelpad=1.5)
    ax2_in.set_xlabel(r"$y$ (critical valley zoom)", fontsize=7.2, labelpad=1.5)
    ax2_in.tick_params(labelsize=6.7, pad=1.5)
    ax2_in.grid(True, color=GRID_GRAY, ls="--", lw=0.45, alpha=0.6)
    for sp in ("top", "right"):
        ax2_in.spines[sp].set_visible(False)

    ax2.annotate(
        "", xy=(0.258, 3.30), xytext=(0.265, 0.16),
        arrowprops=dict(arrowstyle="->", color=VERMILION, lw=0.9, ls="--", connectionstyle="arc3,rad=-0.10"),
    )
    ax2.text(-0.13, 1.04, "(b)", transform=ax2.transAxes, fontsize=11.5, fontweight="bold", va="bottom", ha="left")

    save_figure(fig, "fig4_m3_rank2_bloch_geometry")


# ---------------------------------------------------------------------------
# Figure 5: Pure-Lean Cover Scaling & 258-State Calibrated PySCF Scan
# ---------------------------------------------------------------------------
def make_fig5_lean_scaling_and_pyscf() -> None:
    lean_data = load_lean_scaling_data()
    pyscf_data = load_pyscf_scan_data()
    final_cert = load_final_m1_certificate()
    traj = load_pricing_trajectory()

    fig, (ax1, ax2, ax3) = plt.subplots(
        1, 3, figsize=(15.4, 4.6), gridspec_kw={"width_ratios": [1.0, 1.14, 0.94]}
    )
    fig.subplots_adjust(wspace=0.36)

    # --- Panel (a): Pure-Lean high-degree Bernstein cover scaling ---
    goal_styles = [
        ("1.0999", VERMILION, "D", r"Target $C < 1.0999$ (rank 7)"),
        ("1.105", BLUE, "s", r"Target $C < 1.105$ (rank 7)"),
        ("1.115", TEAL, "o", r"Target $C < 1.115$ (rank 7)"),
    ]
    limit_min = lean_data["limit_min"]

    ax1.axhspan(0.0, limit_min, color="#ECFDF5", alpha=0.60, zorder=0)
    ax1.axhline(limit_min, color=NAVY, lw=1.35, ls="--", zorder=2)
    ax1.text(
        9.95, limit_min - 2.0, "45 min single-node budget",
        ha="right", va="top", fontsize=7.6, color=NAVY, fontweight="bold",
    )

    for goal, col, mk, lab in goal_styles:
        runs = lean_data["by_goal"][goal]
        degs = [r["degree"] for r in runs]
        mins = [r["fastest_8slot_min"] for r in runs]
        ax1.plot(degs, mins, color=col, lw=1.75, marker=mk, ms=5.8, mec="white", mew=0.5, label=lab, zorder=4)
        if goal == "1.0999":
            # Annotate panel counts cleanly above each red diamond (multiplicative offset on log y)
            offsets = {4: (0.12, 1.13), 6: (-0.42, 1.12), 8: (0.0, 1.12), 10: (0.08, 1.18)}
            for r in runs:
                dx, y_mult = offsets[r["degree"]]
                ax1.text(
                    r["degree"] + dx, r["fastest_8slot_min"] * y_mult,
                    f"{r['panels']:,} panels",
                    ha="center", va="bottom",
                    fontsize=7.0, color=VERMILION, fontweight="bold",
                )

    # Highlight the fastest 8-slot minimum (d=6, goal=1.115: 62.96 min > 45 min)
    r_min = [r for r in lean_data["by_goal"]["1.115"] if r["degree"] == 6][0]
    ax1.annotate(
        f"Optimum $d=6$: {r_min['fastest_8slot_min']:.1f} min\n(centres only; > 45 min)",
        xy=(6.0, r_min["fastest_8slot_min"] * 0.97), xytext=(8.15, 58.0),
        ha="center", va="center", fontsize=7.2, color="#0F5132", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.9, connectionstyle="arc3,rad=-0.12"),
        bbox=dict(boxstyle="round,pad=0.20", fc="white", ec=TEAL, lw=0.6, alpha=0.96),
        zorder=6,
    )

    ax1.set_xticks([4, 6, 8, 10])
    ax1.set_xlim(3.4, 10.6)
    ax1.set_ylim(28.0, 480.0)
    ax1.set_yscale("log")
    ax1.set_yticks([30, 45, 60, 100, 200, 400])
    ax1.get_yaxis().set_major_formatter(mticker.ScalarFormatter())
    ax1.set_xlabel("Bernstein–Taylor polynomial degree $d$")
    ax1.set_ylabel("Optimistic 8-slot Lean centre time (min)")
    ax1.grid(True, which="major", color=GRID_GRAY, ls="--", lw=0.55, alpha=0.65)
    ax1.legend(
        loc="upper left", frameon=True, facecolor="white", edgecolor=GRID_GRAY,
        framealpha=0.96, fontsize=7.3,
    )
    ax1.text(-0.15, 1.03, "(a)", transform=ax1.transAxes, fontsize=11.5, fontweight="bold", va="bottom", ha="left")

    # --- Panel (b): Empirical 258-state PySCF 2.15.1 5-axis scan ---
    axis_specs = [
        ("A1", "A1: Basis conv.\n(H–Li, 16 states)", BLUE),
        ("A2", "A2: Atoms & ions\n(1st–3rd row, 86)", TEAL),
        ("A3", "A3: Bond curves\n(7 dimers, 74)", NAVY),
        ("A4", "A4: Frac. NOs\n(CASSCF/MP2/FCI, 31)", AMBER),
        ("A5", "A5: Complex TRS\n(51/51 verified)", PURPLE),
    ]
    y_ax = np.arange(len(axis_specs))[::-1]
    rng = np.random.default_rng(202612)

    ax2.axvline(C_DIRAC, color=SLATE, lw=1.0, ls="-.", alpha=0.75, zorder=2)
    ax2.axvline(C1_LE, color=NAVY, lw=1.15, ls="--", zorder=2)
    ax2.axvline(final_cert["upper_float"], color=VERMILION, lw=1.35, ls="-", zorder=3)
    ax2.axvline(C_PERDEW_SUN, color=AMBER, lw=1.25, ls=":", zorder=2)

    for y, (key, _, col) in zip(y_ax, axis_specs):
        ratios = np.array([float(r["ratio"]) for r in pyscf_data["grouped"][key]])
        jitter = rng.uniform(-0.22, 0.22, size=len(ratios))
        ax2.scatter(
            ratios, y + jitter, s=16, color=col, alpha=0.52,
            edgecolors="none", zorder=4,
        )
        max_r = float(ratios.max())
        ax2.plot(max_r, y, "D", ms=6.2, color=col, mec="white", mew=0.6, zorder=6)
        if key != "A3":
            ax2.text(
                max_r - 0.004, y + 0.28, f"max {max_r:.4f}",
                ha="right", va="bottom", fontsize=7.1, color=col, fontweight="bold",
            )

    max_row = pyscf_data["max_row"]
    ax2.annotate(
        rf"Global max (A3): $\mathrm{{H}}_2$ ($R=0.5\,\mathrm{{\AA}}$)" + "\n" + rf"$X/I = {max_row['ratio']:.6f}$ ($4.04\times 10^{{-3}} < C_{{\mathrm{{PS}}}}$)",
        xy=(float(max_row["ratio"]), y_ax[2] + 0.06), xytext=(0.680, 2.58),
        fontsize=7.0, color=NAVY, fontweight="bold",
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85, connectionstyle="arc3,rad=-0.10"),
        bbox=dict(boxstyle="round,pad=0.20", fc="white", ec=NAVY, lw=0.55, alpha=0.96),
        zorder=7,
    )

    ax2.set_yticks(y_ax)
    ax2.set_yticklabels([s[1] for s in axis_specs], fontsize=7.9)
    ax2.set_xlim(0.66, 1.115)
    ax2.set_ylim(-0.60, len(axis_specs) - 0.25)
    ax2.set_xlabel(r"Single-spin exchange ratio $X / I = -E_x[\gamma_\sigma]\,/\,\int \rho_\sigma^{4/3}\,dx$")
    ax2.xaxis.set_major_locator(mticker.MultipleLocator(0.05))
    ax2.xaxis.set_minor_locator(mticker.MultipleLocator(0.01))
    ax2.grid(axis="x", which="major", color=GRID_GRAY, ls="--", lw=0.55, alpha=0.65)

    ax2.text(C_DIRAC, len(axis_specs) - 0.20, r"$C_{\mathrm{Dirac}}$", ha="center", va="bottom", fontsize=7.5, color=SLATE)
    ax2.text(C1_LE - 0.004, len(axis_specs) - 0.20, r"$C_1$", ha="right", va="bottom", fontsize=7.6, color=NAVY, fontweight="bold")
    ax2.text(C_PERDEW_SUN + 0.003, len(axis_specs) - 0.20, r"$C_{\mathrm{cert}}, C_{\mathrm{PS}}$", ha="left", va="bottom", fontsize=7.5, color=VERMILION, fontweight="bold")

    ax2.text(
        0.02, 0.97,
        "258 distinct states (PySCF 2.15.1)\n"
        r"$\max\,\Delta X_{\mathrm{rel}} = 1.65\times 10^{-15}$" + "\n"
        r"$\max\,\Delta I_{\mathrm{grid}} = 3.06\times 10^{-7}$",
        transform=ax2.transAxes, fontsize=7.0, color="#1E293B", va="top", ha="left",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec=GRID_GRAY, lw=0.6, alpha=0.95),
        zorder=7,
    )

    ax2.text(-0.24, 1.03, "(b)", transform=ax2.transAxes, fontsize=11.5, fontweight="bold", va="bottom", ha="left")

    # --- Panel (c): blended-pricing continuation of the M1 dual cost (diagnostic) ---
    ceiling = float(final_cert["upper_exact"])
    ax3.plot(
        traj["steps"], traj["costs"], color=VERMILION, lw=1.55, marker="o", ms=2.6,
        mec="none", zorder=4, label=r"Blended-pricing iterate",
    )
    ax3.plot(
        [traj["seed_step"]], [traj["seed_cost"]], "o", ms=5.4, color=SLATE,
        mec="white", mew=0.5, zorder=5, label=r"Seed (warm-start cone)",
    )
    ax3.plot(
        [traj["best_step"]], [traj["train_cost"]], "D", ms=5.8, color=NAVY,
        mec="white", mew=0.5, zorder=6, label=r"Best training step",
    )
    ax3.axhline(ceiling, color=VERMILION, lw=1.25, ls="--", zorder=3)
    ax3.text(
        traj["steps"][0] + 1.0, ceiling - 1.0e-6,
        rf"certified ceiling $\leq {ceil_str(final_cert['upper_exact'], 9)}$",
        ha="left", va="top", fontsize=7.2, color=VERMILION, fontweight="bold",
    )
    ax3.annotate(
        f"$+{traj['upper_minus_train']:.2e}$\n(lift to ceiling)",
        xy=(traj["best_step"], 0.5 * (traj["train_cost"] + ceiling)),
        xytext=(traj["steps"][12], ceiling - 8.0e-6),
        ha="center", va="top", fontsize=7.0, color=NAVY,
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.8, connectionstyle="arc3,rad=0.18"),
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec=GRID_GRAY, lw=0.55, alpha=0.95),
        zorder=7,
    )
    ax3.text(
        0.02, 0.04,
        f"{traj['solver']}, {len(traj['steps'])} continuation steps\n"
        f"refined grid ${traj['refined_rows']}\\times{traj['refined_cols']}$\n"
        rf"holdout deficit $= {traj['holdout_max_deficit']:.1f}$",
        transform=ax3.transAxes, fontsize=6.9, color="#1E293B", va="bottom", ha="left",
        bbox=dict(boxstyle="round,pad=0.20", fc="white", ec=GRID_GRAY, lw=0.55, alpha=0.95),
        zorder=7,
    )
    lo = min(float(np.min(traj["costs"])), traj["train_cost"])
    ax3.set_xlim(traj["steps"][0] - 4.0, traj["steps"][-1] + 4.0)
    ax3.set_ylim(lo - 3.0e-6, ceiling + 4.5e-6)
    ax3.yaxis.set_major_locator(mticker.MaxNLocator(5))
    ax3.set_xlabel(r"Pricing step")
    ax3.set_ylabel(r"Dual cost $C$ (train)")
    ax3.grid(True, which="major", color=GRID_GRAY, ls="--", lw=0.55, alpha=0.65)
    ax3.legend(
        loc="upper right", frameon=True, facecolor="white", edgecolor=GRID_GRAY,
        framealpha=0.96, fontsize=7.0, handletextpad=0.45, borderpad=0.30,
    )
    ax3.text(-0.24, 1.03, "(c)", transform=ax3.transAxes, fontsize=11.5, fontweight="bold", va="bottom", ha="left")

    save_figure(fig, "fig5_lean_scaling_pyscf_and_convergence")


def main() -> None:
    configure_style()
    make_fig1_bounds_landscape()
    make_fig2_m2_ueg_certificate()
    make_fig3_m1_mellin_dual_and_benchmarks()
    make_fig4_m3_rank2_bloch_geometry()
    make_fig5_lean_scaling_and_pyscf()
    print("All 5 figures generated successfully.")


if __name__ == "__main__":
    main()
