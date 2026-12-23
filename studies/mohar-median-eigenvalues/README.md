# Resolution of Mohar's Median Eigenvalue Conjecture, Disproof of the Average-Degree Variant, and Quantitative Spectral Gaps

Resolution of Mohar's median eigenvalue conjecture, disproof of the average-degree variant, and quantitative spectral gaps. The main theorem establishes $|\lambda_h|, |\lambda_\ell| \le \sqrt{d-1}$ for every graph of maximum degree $\le d$ and every integer $d \ge 2$.

- **Domain (chemlib):** `Structure`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/Mohar/`](../../lean/Conjectures/Mohar/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The $d = 11$ gap is conditional on no projective plane of order 10, and Acharya-Jiang-Zhang Conjecture 6.2 is bounded rather than settled. Several analytic and exact-rational corollaries are proved outside Lean and documented in the paper. For the 78-vertex girth-6 degree-8 moment no-go, the existence of the graph, its girth, and its trace tuple are supplied by external computation; Lean verifies the moment-matching measures and polynomial obstruction on that stored tuple.

## Verify

```bash
lake build Conjectures.Mohar.General.MoharAllD Conjectures.Mohar.General.MoharTheorem Conjectures.Mohar.D4.Main Conjectures.Mohar.Extensions.Conjecture64Disproof Conjectures.Mohar.Extensions.Conjecture64Connected Conjectures.Mohar.Extensions.Conjecture62Girth Conjectures.Mohar.Extensions.Conjecture62Extensions Conjectures.Mohar.Extensions.NonProjectivePlaneGaps
```

## Contents

- `paper/` — 23-page manuscript source, bibliography and compiled `main.pdf`.

## Page guide (23-page PDF)

| Content | Page |
|---|---|
| Section 1 (introduction and main theorems) | 2–5 |
| Section 2 (proof of Mohar's conjecture, Pillars A–D); Table 1 | 5–10 |
| Section 3 (average-degree Conjecture 6.4); Tables 2, Figure 1 | 10–13 |
| Section 4 (quantitative gaps, Bruck–Ryser, sixth-moment defect); Table 3 | 13–16 |
| Section 5 (Conjecture 6.2 structural bounds) | 16–19 |
| Section 6 (Lean 4 formalization and traceability); Figure 2, Tables 4–5 | 19–22 |
| Section 7 (open problems); References | 22–23 |
- `evidence/` — superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/Conjectures/Mohar/`](../../lean/Conjectures/Mohar/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
