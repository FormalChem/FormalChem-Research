#!/usr/bin/env python3
"""Exact Clar-cover (ZZ) polynomial coefficients for the comb family.

Everything is computed in exact integer arithmetic from the definitions in the
manuscript:
  * Definition of armStates (f_0, u_0) = (1+t, 1), t = X+1, with
      excluded = (1+2t)((1+2t) f + (t+t^2) u),
      selected = t(1+t)((1+t) f + t u),
      f' = selected + excluded, u' = excluded;
  * Theorem zzPoly_comb: ZZ(comb_k; X) = f_k^3 + (X+1) u_k^3.
The script asserts the exact top-three coefficient identities
  c_{9k+3} = 1,  c_{9k+2} = 45*2^k - 9k - 39,  c_{9k+1} >= (5*2^k - 4)^3
from Theorem combTransfer_tail before plotting.
"""
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import sympy as sp

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "templates"))
from formalchem_figstyle import (  # noqa: E402
    apply_formalchem_style, savefig_clean, COLORS, PALETTE,
)

apply_formalchem_style()
X = sp.symbols("X")


def arm_states(k: int):
    t = X + 1
    f, u = sp.expand(1 + t), sp.Integer(1)
    for _ in range(k):
        excluded = sp.expand((1 + 2 * t) * ((1 + 2 * t) * f + (t + t ** 2) * u))
        selected = sp.expand(t * (1 + t) * ((1 + t) * f + t * u))
        f, u = sp.expand(selected + excluded), excluded
    return f, u


def zz_coeffs(k: int):
    f, u = arm_states(k)
    poly = sp.Poly(sp.expand(f ** 3 + (X + 1) * u ** 3), X)
    c = [int(v) for v in poly.all_coeffs()[::-1]]
    m = 9 * k + 2
    assert poly.degree() == 9 * k + 3
    assert c[m + 1] == 1
    assert c[m] == 45 * 2 ** k - 9 * k - 39
    assert c[m - 1] >= (5 * 2 ** k - 4) ** 3
    return c


KMAX = 10
ratios, bounds = [], []
for k in range(KMAX + 1):
    c = zz_coeffs(k)
    m = 9 * k + 2
    rho = sp.Rational(c[m - 1] * c[m + 1], c[m] ** 2)
    ratios.append(float(rho))
    bounds.append(2 ** k / 2025.0)

c4 = zz_coeffs(4)
deg4 = len(c4) - 1
assert deg4 == 39
assert c4[37] == 592378 and c4[38] == 645 and c4[39] == 1

fig, axes = plt.subplots(1, 2, figsize=(6.9, 2.75))

# Panel (a): exact coefficient sequence of ZZ(comb_4; X)
ax = axes[0]
js = list(range(deg4 + 1))
ax.semilogy(js, c4, color=PALETTE[0], linewidth=1.2, marker="o", markersize=2.6,
            zorder=3)
ax.axvspan(19, deg4 + 0.4, color=COLORS["teal"], alpha=0.07, zorder=0)
ax.text(23.0, 3.0e21, "right-half antitonic\n($j\\geq 19$)", fontsize=7.6,
        color=COLORS["teal"], va="top",
        bbox=dict(boxstyle="round,pad=0.18", facecolor="white", edgecolor="none", alpha=0.85))
for j, dy in [(37, 18), (38, 5), (39, 5)]:
    ax.annotate(f"$c_{{{j}}}={c4[j]}$", (j, c4[j]), textcoords="offset points",
                xytext=(-4, dy), ha="right", fontsize=7.4, color=COLORS["navy"],
                bbox=dict(boxstyle="round,pad=0.12", facecolor="white", edgecolor="none", alpha=0.85))
ax.set_xlim(-0.8, deg4 + 0.6)
ax.set_ylim(0.45, 2e23)
ax.set_xlabel(r"degree $j$")
ax.set_ylabel(r"coefficient $c_j$")
ax.set_title(r"(a) Exact coefficients of $\mathrm{ZZ}(\mathrm{comb}_4;\mathrm{X})$",
             loc="left", fontsize=9.4)
ax.text(0.03, 0.06, r"$c_{37}c_{39}=592{,}378 > c_{38}^2=416{,}025$" "\n"
        r"log-concavity fails at $m=38$",
        transform=ax.transAxes, fontsize=7.6, color=COLORS["coral"], va="bottom")

# Panel (b): exact defect ratio vs lower bound
ax = axes[1]
ks = list(range(KMAX + 1))
ax.semilogy(ks, ratios, color=PALETTE[0], linewidth=1.2, marker="o", markersize=3.4,
            label=r"exact $\rho_k=c_{9k+1}c_{9k+3}/c_{9k+2}^2$", zorder=3)
ax.semilogy(ks, bounds, color=PALETTE[1], linewidth=1.1, linestyle="--",
            label=r"proven lower bound $2^k/2025$", zorder=2)
ax.axhline(1.0, color=COLORS["coral"], linewidth=0.9, linestyle=":",
           label=r"log-concavity threshold $\rho_k=1$")
ax.annotate(r"$\rho_4=\frac{592378}{416025}\approx1.424$", (4, ratios[4]),
            textcoords="offset points", xytext=(4, -18), ha="left", fontsize=7.5,
            color=COLORS["navy"])
ax.set_xlim(-0.3, KMAX + 0.3)
ax.set_ylim(3e-4, 2e2)
ax.set_xticks(ks)
ax.set_xlabel(r"family parameter $k$")
ax.set_ylabel(r"defect ratio $\rho_k$ (log scale)")
ax.set_title(r"(b) Exact log-concavity defect ratio $\rho_k$", loc="left",
             fontsize=9.4)
ax.legend(loc="upper left", fontsize=7.0, frameon=True, facecolor="white",
          framealpha=0.92, edgecolor="none")

fig.subplots_adjust(wspace=0.32)
out = Path(__file__).resolve().parent / "fig_comb_exact.pdf"
savefig_clean(fig, out)
plt.close(fig)
print(f"wrote {out} ({out.stat().st_size} bytes)")
print("ratios:", [f"{r:.6g}" for r in ratios])
