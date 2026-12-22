# A Machine-Verified Sufficient Criterion for Strict Convexity of the General n-Component NRTL Gibbs Energy of Mixing

A machine-verified sufficient criterion for strict convexity of the general $n$-component NRTL Gibbs energy of mixing. A closed-form $O(n^2)$ criterion, explicit in tabulated parameters, rules out phase splits for any $n$.

- **Domain (chemlib):** `Thermodynamics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/PhaseEqThermo/`](../../lean/Conjectures/PhaseEqThermo/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The criterion is sufficient and not necessary; a kernel-checked ternary three-liquid witness shows it does not reach every strictly convex case. The Lean suite has 106 public theorems across five modules, plus a $160$-bit interval certificate outside Lean.

## Verify

```bash
lake build Conjectures.PhaseEqThermo.Main
```

## Contents

- `paper/` — 15-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — certificate JSON files and superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/Conjectures/PhaseEqThermo/`](../../lean/Conjectures/PhaseEqThermo/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
