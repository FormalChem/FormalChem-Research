# Tristability and Five Positive Steady States in the Full ERK Dual-Site Phosphorylation Network: Disproof of Conjecture 5.10

Tristability and five positive steady states in the full ERK dual-site phosphorylation network: disproof of Conjecture 5.10 and a complete Lean 4 formalization. An explicit rate vector gives five positive steady states, three of them stable.

- **Domain (chemlib):** `Kinetics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/CatalysisHopfERK/`](../../lean/Conjectures/CatalysisHopfERK/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Proven upper bounds show the exact maximum is $(5,3)$; the $k_{\mathrm{on}} = 0$ sub-network meets its predicted $(3,2)$. The ERK development comprises 37 modules with 11 exported main theorems. The three saddle spectra are kernel-proved `IndexOne`: exactly one eigenvalue has positive real part, no eigenvalue lies on the imaginary axis, and eight have negative real part, all counted with algebraic multiplicity. The Lean kernel proves the steady-state counts, stability upper bounds, Hurwitz stability of the designated stable states, and these three saddle indices (paper Section 6.3).

## Verify

```bash
lake build Conjectures.CatalysisHopfERK.Main
```

## Contents

- `paper/` — 15-page manuscript source, figure and table sources, bibliography and compiled `main.pdf`.
- No `evidence/` directory is distributed; superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`lean/Conjectures/CatalysisHopfERK/`](../../lean/Conjectures/CatalysisHopfERK/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
