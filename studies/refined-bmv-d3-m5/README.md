# Unconditional Resolution of the Refined Bessis-Moussa-Villani Lower-Bound Conjecture at d = 3, m = 5 for All Orders n >= 1

Unconditional resolution of the refined Bessis-Moussa-Villani lower-bound conjecture at $d = 3$, $m = 5$ for all orders $n \ge 1$ and the quintic continuum limit. The proof spans 5,100 Lean 4.36.0 modules with 36,844 kernel environment constants and 42/42 boundary charts closed.

- **Domain (chemlib):** `StatisticalMechanics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** `workspaces/Phase7D3M5AllN/` (archived in tag `v3.0-pre-overhaul-archive`; see [`workspaces/Phase7D3M5AllN.ARCHIVE.md`](workspaces/Phase7D3M5AllN.ARCHIVE.md)) · companion [`lean/Conjectures/RefinedBMV/`](../../lean/Conjectures/RefinedBMV/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

`ConjectureE 3 n 5`, `ConjectureL 3 n 5`, and `ConjectureL 3 5 n` are proved for every integer $n \ge 1$, together with the continuum limit `0 ≤ continuousDefect 5 H B`. General $(d,m)$ regimes beyond $(3,5)$ remain open. The root-Lake companion modules under `lean/Conjectures/RefinedBMV/` are independent and not imported by `workspaces/Phase7D3M5AllN/`; they contain none of Theorem 2.3 (aside from the $n=1$ unconditional theorem $(E_{1,m})$ `refinedBMV_E1m_psd` and rank-one `rankOne_E`, they contain conditional/asymptotic results such as `d3_m5_unconditional_of_sigma_ge_prod` conditional on `diagProd ≤ sigma`). The `verify.py` output field `nonstandard=0` is a literal; the actual guarantee is the `throwError` abort.

## Verify

In-tree root-Lake companion modules (independent of the archived workspace):

```bash
lake build Conjectures.RefinedBMV.AllMPhaseMonotonicity Conjectures.RefinedBMV.Phase7AsymptoticAndD3M5.D3M5
```

`workspaces/Phase7D3M5AllN/` (5,101 files, 33 MB) is archived in the tag
`v3.0-pre-overhaul-archive`; see [`workspaces/Phase7D3M5AllN.ARCHIVE.md`](workspaces/Phase7D3M5AllN.ARCHIVE.md).
Restore it before running the full all-`n` verification:

```bash
git checkout v3.0-pre-overhaul-archive -- studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN && git restore --staged studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN
python3 -B studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/verify.py .lake/packages
```

`scripts/verify.py refined-bmv-d3-m5` validates the complete 5,101-file set
before starting and refuses a missing or partial restore; `--in-tree-only` runs
only the in-tree `lake build` command.

## Contents

- `paper/` — 18-page manuscript source, bibliography and compiled `main.pdf`.
- `workspaces/Phase7D3M5AllN/` — the 5,100-module all-$n$ development and its `verify.py` runner (5,101 files, 33 MB); archived in the tag `v3.0-pre-overhaul-archive` with sibling pointer `workspaces/Phase7D3M5AllN.ARCHIVE.md`.
- `evidence/` — contains `phase6_design/probes/certificate_dagger4_false.json` (the `dagger4` witness); superseded drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Root-Lake companion modules: [`lean/Conjectures/RefinedBMV/`](../../lean/Conjectures/RefinedBMV/). These are **not** imported by `workspaces/Phase7D3M5AllN/`; they contain none of the four statements of Theorem 2.3, and aside from the two unconditional subcases (`refinedBMV_E1m_psd` for $n=1$ and `rankOne_E` for rank-one `B = σ vv*` with `m≥2` and `Even m ∨ 0 ≤ σ`), their remaining results are conditional or asymptotic. In particular `d3_m5_unconditional_of_sigma_ge_prod` is conditional on `diagProd ≤ sigma`, and `conjectureE_eventually_of_leading_pos` is eventual with five premises (`0<M` greatest eigenvalue, `2≤m`, `0<leading`, Hermitian/PSD coupling).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
