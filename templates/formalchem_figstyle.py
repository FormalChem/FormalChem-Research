"""Shared publication-quality Matplotlib style for the FormalChem Research Series.

The colour palette matches ``templates/formalchem-paper.sty`` exactly
(fcNavy, fcTeal, fcAmber, fcCoral, fcSlate, fcTint, fcRule).

Typical use::

    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from formalchem_figstyle import apply_formalchem_style, savefig_clean, PALETTE

    apply_formalchem_style()
    fig, ax = plt.subplots(figsize=(3.4, 2.4))
    ax.plot(x, y, color=PALETTE[0], label=r"$m(\\tau)$")
    ax.set_xlabel(r"$\\tau$")
    ax.legend()
    savefig_clean(fig, "figure.pdf")
"""

from __future__ import annotations

from pathlib import Path

import matplotlib

# Use a non-interactive backend unless the caller already selected one.
if matplotlib.get_backend().lower() not in {"agg", "pdf", "ps", "svg", "cairo"}:
    try:
        matplotlib.use("Agg")
    except Exception:
        pass

import matplotlib.pyplot as plt  # noqa: E402

# ---------------------------------------------------------------------------
# Palette (hex values identical to formalchem-paper.sty)
# ---------------------------------------------------------------------------
NAVY = "#1B365D"
TEAL = "#1D6F8A"
AMBER = "#B45309"
CORAL = "#B91C1C"
SLATE = "#475569"
TINT = "#F4F7FA"
RULE = "#CBD5E1"

COLORS = {
    "navy": NAVY,
    "teal": TEAL,
    "amber": AMBER,
    "coral": CORAL,
    "slate": SLATE,
    "tint": TINT,
    "rule": RULE,
}

# Colour-blind-friendly series order: the five series colours of the LaTeX
# palette first, followed by complementary hues with similar perceptual weight.
PALETTE = [
    NAVY,
    TEAL,
    AMBER,
    CORAL,
    SLATE,
    "#5B21B6",  # violet
    "#0F766E",  # deep green-teal
    "#9D174D",  # raspberry
]


def apply_formalchem_style() -> None:
    """Apply the FormalChem Research Series Matplotlib rcParams."""
    plt.rcParams.update(
        {
            # Typography: crisp sans-serif text with STIX math.
            "font.family": "sans-serif",
            "font.sans-serif": [
                "DejaVu Sans",
                "Liberation Sans",
                "Arial",
                "Helvetica",
            ],
            "mathtext.fontset": "stix",
            "font.size": 9.0,
            "axes.labelsize": 9.5,
            "axes.titlesize": 10.0,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "legend.fontsize": 8.5,
            "legend.title_fontsize": 9.0,
            "figure.titlesize": 10.0,
            # Embedded TrueType fonts in PDF/PS output.
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "pdf.compression": 6,
            # Axes: remove top/right spines, keep restrained left/bottom spines.
            "axes.spines.top": False,
            "axes.spines.right": False,
            "axes.edgecolor": SLATE,
            "axes.linewidth": 0.6,
            "axes.labelcolor": NAVY,
            "axes.titlecolor": NAVY,
            "axes.axisbelow": True,
            "axes.prop_cycle": matplotlib.cycler(color=PALETTE),
            # Ticks.
            "xtick.color": SLATE,
            "ytick.color": SLATE,
            "xtick.labelcolor": SLATE,
            "ytick.labelcolor": SLATE,
            "xtick.direction": "out",
            "ytick.direction": "out",
            "xtick.major.width": 0.6,
            "ytick.major.width": 0.6,
            "xtick.major.size": 3.0,
            "ytick.major.size": 3.0,
            "xtick.minor.width": 0.4,
            "ytick.minor.width": 0.4,
            "xtick.minor.size": 1.8,
            "ytick.minor.size": 1.8,
            # Grid: fine, pale grey, behind data.
            "axes.grid": True,
            "grid.color": RULE,
            "grid.linewidth": 0.4,
            "grid.alpha": 0.75,
            "grid.linestyle": "-",
            # Lines and markers.
            "lines.linewidth": 1.1,
            "lines.markersize": 3.6,
            "lines.markeredgewidth": 0.6,
            "patch.linewidth": 0.6,
            "errorbar.capsize": 2.5,
            # Legend.
            "legend.frameon": False,
            "legend.handlelength": 1.6,
            "legend.borderaxespad": 0.5,
            "legend.labelspacing": 0.3,
            # Figure and saving.
            "figure.dpi": 150,
            "savefig.dpi": 300,
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.05,
            "savefig.transparent": False,
            "savefig.facecolor": "white",
            "figure.facecolor": "white",
            "axes.facecolor": "white",
        }
    )


def savefig_clean(fig, path, **kwargs):
    """Save *fig* as a tight, vector-clean file and return the output path.

    PDF output is the default for publication (``pdf.fonttype=42`` embeds
    TrueType subsets); PNG is also supported when the filename ends in ``.png``.
    """
    out = Path(path)
    out.parent.mkdir(parents=True, exist_ok=True)
    fmt = out.suffix.lstrip(".").lower() or "pdf"
    opts = {
        "bbox_inches": "tight",
        "pad_inches": 0.05,
        "format": fmt,
    }
    if fmt == "pdf":
        opts.setdefault("metadata", {"Creator": "FormalChem Research Series"})
    opts.update(kwargs)
    fig.savefig(out, **opts)
    return out


def _self_test() -> None:
    import tempfile

    import numpy as np

    apply_formalchem_style()
    x = np.linspace(0.0, 4.0, 200)
    fig, ax = plt.subplots(figsize=(3.4, 2.4))
    for i, (label, y) in enumerate(
        [
            (r"$e^{-x}$", np.exp(-x)),
            (r"$x e^{-x}$", x * np.exp(-x)),
            (r"$1/(1+x^2)$", 1.0 / (1.0 + x**2)),
        ]
    ):
        ax.plot(x, y, color=PALETTE[i], label=label)
    ax.set_xlabel(r"$x$")
    ax.set_ylabel(r"$f(x)$")
    ax.legend(loc="upper right")
    ax.set_title("FormalChem figure style")
    with tempfile.TemporaryDirectory() as tmp:
        pdf = savefig_clean(fig, Path(tmp) / "selftest.pdf")
        assert pdf.exists() and pdf.stat().st_size > 1000
        print(f"formalchem_figstyle self-test OK: {pdf.stat().st_size} bytes")
    plt.close(fig)


if __name__ == "__main__":
    _self_test()
