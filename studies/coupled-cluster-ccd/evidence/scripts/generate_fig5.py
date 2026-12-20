"""
generate_fig5.py --
Generate Figure 5 (fig5_global_hermite_tube.pdf):
  (a) Exact rational Sturm sequence & 140-digit coefficient-only Hermite quadratic form
      signature (n_+, n_-, sig = n_+ - n_-) on the deflated 7D spin-flip-even resolvent
      (deg 12-14) of STO-3G linear H4 across R = 1.50..4.00 a0 (ZERO circular root-finding!).
  (b) 26-step unbroken re-centered nonsingular-tube continuation across the Purvis-Bartlett
      BeH2 C2v avoided crossing (z = 2.50..3.15 a0), extending certification to ||t*|| = 2.74
      with max step ratio 0.802011 < 0.8021 < 1 and min sigma_min(Df_{k+1}(t_k)) = 0.0542 (0.0606 at t_{k+1}).
"""
from __future__ import annotations
import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BASE_DIR = Path(__file__).resolve().parents[1]
DATA_DIR = BASE_DIR / "data"
FIG_DIR = BASE_DIR / "paper" / "figures"

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.0,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "axes.linewidth": 0.85,
    "savefig.bbox": "tight",
    "pdf.fonttype": 42,
})

with open(DATA_DIR / "exact_linear_h4_sturm_hermite.json", encoding="utf-8") as f:
    hrows = json.load(f)
with open(DATA_DIR / "beh2_certified_tube.json", encoding="utf-8") as f:
    tube = json.load(f)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.8, 3.95))
fig.subplots_adjust(wspace=0.38)

# Panel A: Exact rational Sturm + coefficient-only Hermite inertia on 7D spin-flip-even linear H4
Rs = np.array([r["R"] for r in hrows])
npos = np.array([r["hermite_n_pos"] for r in hrows])
nneg = np.array([r["hermite_n_neg"] for r in hrows])
sig = np.array([r["hermite_sig"] for r in hrows])

ax1.axvspan(2.50, 3.50, color="#fde0dd", alpha=0.55, label=r"Discriminant dip ($6 \to 4 \to 6$ real roots)")
ax1.plot(Rs, npos, "o-", color="#0b5394", lw=1.8, ms=4.8, label=r"Positive inertia $n_+(H_F)$")
ax1.plot(Rs, nneg, "s--", color="#b2182b", lw=1.8, ms=4.8, label=r"Negative inertia $n_-(H_F)$")
ax1.plot(Rs, sig, "D-", color="#1b7837", lw=2.3, ms=5.2, label=r"Exact real roots $\mathrm{sig}(H_F) = \mathrm{Sturm}(F)$")
ax1.annotate(r"4 real, 10 complex" "\n" r"($R=3.00\,a_0$, $\deg F=14$)",
             xy=(3.00, 4.0), xytext=(1.75, 1.5),
             arrowprops=dict(arrowstyle="->", color="#b2182b", lw=1.0), fontsize=8.0, color="#b2182b")
ax1.set_xlim(1.38, 4.12)
ax1.set_ylim(0, 15.8)
ax1.set_xlabel(r"Linear $\mathrm{H}_4$ bond spacing $R\ (a_0)$")
ax1.set_ylabel(r"Eigenvalue count / exact real-root count")
ax1.set_title(r"(a) Exact Sturm & Hermite Count (7D Linear $\mathrm{H}_4$)")
ax1.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.3)
ax1.grid(alpha=0.22, lw=0.5)

# Panel B: 26-step unbroken nonsingular chain across BeH2 avoided crossing
zs = np.array([s["z"] for s in tube])
tnorm = np.array([s["norm_t"] for s in tube])
srat = np.array([s["step_ratio"] for s in tube])

ax2.axvspan(2.68, 3.15, color="#d9f0d3", alpha=0.45)
l1, = ax2.plot(zs, srat, "o-", color="#0b5394", lw=2.0, ms=3.8, label=r"Step ratio $\beta_{\mathrm{step}}/\beta_{\mathrm{crit}} < 0.8021 < 1$")
l_thr = ax2.axhline(1.0, color="#b2182b", lw=1.1, ls="--", label="Step certification threshold (= 1)")
ax2.set_xlabel(r"$\mathrm{BeH}_2$ insertion coordinate $z\ (a_0)$")
ax2.set_ylabel(r"Re-centered step ratio $\beta_{\mathrm{step}}/\beta_{\mathrm{crit}}$", color="#0b5394")
ax2.tick_params(axis="y", labelcolor="#0b5394")
ax2.set_ylim(0, 1.18)
ax2.set_xlim(2.48, 3.17)
ax2.grid(alpha=0.22, lw=0.5)

ax2b = ax2.twinx()
l2, = ax2b.plot(zs, tnorm, "s--", color="#d95f02", lw=1.7, ms=3.5, label=r"Certified chain $\|t^*(z)\|$ ($0.14 \to 2.74$)")
ax2b.set_ylabel(r"Branch amplitude norm $\|t^*(z)\|$", color="#d95f02")
ax2b.tick_params(axis="y", labelcolor="#d95f02")
ax2b.set_ylim(0, 3.05)
ax2.set_title(r"(b) 26-Step Re-Centered Chain Across $\mathrm{BeH}_2$ Crossing")

lines = [l1, l2, l_thr]
labels = [ln.get_label() for ln in lines]
ax2.legend(lines, labels, loc="upper left", frameon=True, framealpha=0.92, fontsize=7.4)

out = FIG_DIR / "fig5_global_hermite_tube.pdf"
fig.savefig(out)
plt.close(fig)
print(f"Saved {out}")
