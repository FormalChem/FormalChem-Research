# The Muller Lower-Bound Conjecture Fails for Physical Spin q = 2: A Certified Single-Nucleus Atomic Counterexample

The Müller lower-bound conjecture fails for physical spin $q = 2$. An explicit closed-shell Neon-like counterexample satisfies $\mathcal{E}_M(10,Z) - E_{\mathrm{ex}}(10,Z) > 0$ for every integer $Z \ge 933{,}035{,}176{,}847$, giving a two-sided continuum disproof of CHF and the sharp exponent $\alpha_c = 1/2$ (the Lean 4 theorems are conditional on explicit continuum interface hypotheses; see Section 7 of the paper and the Lean directory README).

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Lean Cert + Analytic Paper
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/MullerQ2Atomic/`](../../lean/Conjectures/MullerQ2Atomic/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The finite-dimensional inequality layer is kernel-checked in Lean 4 (149 theorems across four modules). The continuum operator chain is proved analytically in the paper and is not itself formalized.

## Verify

```bash
lake build Conjectures.MullerQ2Atomic.Main
```

## Contents

- `paper/` — 24-page manuscript source, section sources and compiled `main.pdf`.

(No `evidence/` directory is distributed in this checkout: the interval certificate `sturmian_o1_certified.json`, the `sturmian.py` / `verify_finite_z_chain.py` scripts, and the superseded `paper_archive/` drafts are not included here.)

## See also

Lean sources: [`lean/Conjectures/MullerQ2Atomic/`](../../lean/Conjectures/MullerQ2Atomic/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
