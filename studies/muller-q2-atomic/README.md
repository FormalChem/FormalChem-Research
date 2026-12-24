# A Conditional Single-Nucleus Counterexample to the Müller Lower-Bound Conjecture at Physical Spin q = 2, Two-Sided Continuum Failure of CHF, and the Sharp He-like Exponent α_c = 1/2

Assuming the explicitly listed endpoints for the $Z^0$ second-order Sturmian quantities (Regions I–II), which come from an external directed-interval computation not distributed with this repository, the closed-shell Neon-like atom ($N=10$, one nucleus) satisfies $\mathcal{E}_M(10,Z) - E_{\mathrm{ex}}(10,Z) \ge 0.00648425391896808\ldots$ Ha for every integer $Z \ge 933{,}035{,}176{,}847$. Under this hypothesis the Müller lower-bound conjecture fails at physical spin $q = 2$. The 18-step continuum operator chain is proved in full in the paper.

Companion results: CHF is neither an upper nor a lower bound in the continuum. For two-electron single-nucleus He-like atoms ($N=2$, $M_{\mathrm{nuc}}=1$), the power-functional critical exponent is $\alpha_c = 1/2$, and this threshold is sharp. This is consistent with the $N=10$ result, where $\alpha = 1/2$ (the Müller functional) violates the lower bound.

In Lean 4, the main theorem is a kernel-checked implication from explicit continuum interface hypotheses and rational endpoint hypotheses. Its non-vacuity witness is a degenerate model: it shows only that the interfaces are logically consistent, not that the physical atom has been constructed (see Section 7 of the paper and the Lean directory README).

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Lean Cert + Analytic Paper
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/MullerQ2Atomic/`](../../lean/Conjectures/MullerQ2Atomic/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The finite-dimensional inequality layer is kernel-checked in Lean 4 (149 theorems across four modules). The continuum operator chain is proved analytically in the paper and is not itself formalized. The 105-digit Sturmian endpoints enter Lean as literal rationals; no Lean proposition links them to the Sturmian computation, which is an external, undistributed input.

## Verify

```bash
lake build Conjectures.MullerQ2Atomic.Main
```

## Contents

- `paper/` — 31-page manuscript source, section sources and compiled `main.pdf`.

(No `evidence/` directory is distributed in this checkout: the interval certificate `sturmian_o1_certified.json`, the `sturmian.py` / `verify_finite_z_chain.py` scripts, and the superseded `paper_archive/` drafts are not included here.)

## See also

Lean sources: [`lean/Conjectures/MullerQ2Atomic/`](../../lean/Conjectures/MullerQ2Atomic/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
