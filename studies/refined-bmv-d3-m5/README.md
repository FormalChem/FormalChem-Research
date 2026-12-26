# Unconditional Resolution of the Refined Bessis-Moussa-Villani Lower-Bound Conjecture at d = 3, m = 5 for All Orders n >= 1

Unconditional resolution of the refined Bessis-Moussa-Villani lower-bound conjecture at $d = 3$, $m = 5$ for all orders $n \ge 1$ and the quintic continuum limit. The proof spans 2,318 native Lean 4.36.0 modules (130,222 lines; 17,957 theorem and lemma declarations; 4,620 audited public declarations) and closes 42/42 boundary charts.

- **Domain (chemlib):** `StatisticalMechanics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (18 pages) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/RefinedBMV/`](../../lean/FormalChemResearch/RefinedBMV/) (entry points [`Main.lean`](../../lean/FormalChemResearch/RefinedBMV/Main.lean) and [`Audit.lean`](../../lean/FormalChemResearch/RefinedBMV/Audit.lean))
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

`ConjectureE 3 n 5`, `ConjectureL 3 n 5`, and `ConjectureL 3 5 n` are proved for every integer $n \ge 1$, together with the continuum limit `0 ≤ continuousDefect 5 H B`. General $(d,m)$ regimes beyond $(3,5)$ remain open.

The four headline declarations live in `Main.lean` (`refinedBMV_E_d3_m5`, `refinedBMV_L_d3_m5`, `refinedBMV_L_d3_swap`, `refinedBMV_continuum_d3_m5`), all derived from `quintic_all` in `Charts/Assembly.lean`. All 2,318 modules are part of the root library on Lean 4.36.0, Mathlib v4.36.0, `chemlib@v0.29.0`, and `FormalChem@v0.6.3`; no archived workspace needs to be restored. `Audit.lean` audits 4,620 public declarations: every one uses only the standard axioms `{propext, Classical.choice, Quot.sound}` (156 are axiom-free).

## Verify

```bash
lake build FormalChemResearch.RefinedBMV.Main FormalChemResearch.RefinedBMV.Audit
python3 -B scripts/verify.py refined-bmv-d3-m5 --in-tree-only
```

## Contents

- `paper/` — 18-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — contains `phase6_design/probes/certificate_dagger4_false.json` (the `dagger4` witness); superseded drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

- Lean sources: [`lean/FormalChemResearch/RefinedBMV/`](../../lean/FormalChemResearch/RefinedBMV/)
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
