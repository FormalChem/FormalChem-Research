# A Machine-Verified Sufficient Criterion for Strict Convexity of the General n-Component NRTL Gibbs Energy of Mixing, with a Paper-Level Closed-Form Reduction to Tabulated Parameters

A machine-verified sufficient criterion for strict convexity of the general $n$-component NRTL Gibbs energy of mixing. A closed-form $O(n^2)$ criterion, explicit in tabulated parameters, rules out phase splits for any $n$. The kernel-verified implication runs from the per-entry curvature predicate `NRTLConvexityBound` together with $2(1+d)b<1$ to strict convexity; the passage from the closed-form column oscillations $(d,b)$ to that predicate is a paper-level endpoint-convexity argument, not formalized in general (it is instantiated inside the kernel only for the symmetric family).

- **Domain (chemlib):** `Thermodynamics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/PhaseEqThermo/`](../../lean/Conjectures/PhaseEqThermo/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The criterion is sufficient and not necessary; a kernel-checked ternary three-liquid witness shows it does not reach every strictly convex case. The Lean suite has 105 public theorems across five modules, plus a $160$-bit interval certificate outside Lean.

## Verify

```bash
lake build Conjectures.PhaseEqThermo.Main
```

## Contents

- `paper/` — 16-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — two certificate JSON files under `evidence/certificates/` (`regular_llle_analysis.json`, `nrtl_llle_cert.json`); superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`lean/Conjectures/PhaseEqThermo/`](../../lean/Conjectures/PhaseEqThermo/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
