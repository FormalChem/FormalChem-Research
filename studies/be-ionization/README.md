# An Improved Rigorous Ionization Bound for Beryllium (N_c(4) <= 6) via a Zero-Box Constant-Screen Proof

An improved rigorous ionization bound for beryllium, $N_c(4) \le 6$, via a zero-box constant-screen proof and machine-checked certificates in Lean 4. The argument improves Lieb's 1984 bound with a single $N$-uniform constant-screen removal and a $+49/200$ Ha occupation margin.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Lean Cert + Analytic Paper
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/BeIonization/`](../../lean/Conjectures/BeIonization/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The four headline Lean theorems are verified relative to an explicit five-field spectral interface whose analytic content is proved in the paper; satisfiability of the interface (a `Nonempty AtomicSpectralModel` witness) is not proved in Lean, and the Lean toolchain is `leanprover/lean4:v4.36.0`. Exact-rational certificate data are archived under `evidence/cert/`.

## Verify

```bash
lake build Conjectures.BeIonization.Main
```

## Contents

- `paper/` — 25-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — rational certificates (`cert/`) and superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/Conjectures/BeIonization/`](../../lean/Conjectures/BeIonization/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
