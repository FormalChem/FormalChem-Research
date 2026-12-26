# From Local Potential-Surface Error to Catalytic Observables

Machine-checked transfer bounds from local MLIP potential-surface budgets to saddle persistence, correlated error certification, OER/HER ranking, and physical degree-of-rate control.

- **Domain:** MLIP error transfer / electrocatalysis
- **Verification:** Lean 4.36.0 kernel-verified (`nonstandard=0`)
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (35 pages) · [`paper/main.tex`](paper/main.tex) · [`paper/references.bib`](paper/references.bib)
- **Figures:** [`paper/figures/`](paper/figures/) (vector PDFs + [`make_figures.py`](paper/figures/make_figures.py))
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/MLIPFaithfulness/`](../../lean/FormalChemResearch/MLIPFaithfulness/) (12 modules, 2,059 lines, 133 public theorems, 217 public source declarations; `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0`)
- **CPU benchmark tools:** [`tools/mlip_faithfulness/`](tools/mlip_faithfulness/) · [`tools/README.md`](tools/README.md)
- **Evidence:** [`evidence/benchmark_results.json`](evidence/benchmark_results.json) (`literature_dft_with_synthetic_error_box`)

## Key result

The paper builds an explicit two-block transfer theory. Pillar A turns local potential-surface budgets $(\varepsilon_E,\varepsilon_F,\varepsilon_H)$ on a finite-dimensional slice into a unique continued critical point, preserved Morse inertia, and explicit value and barrier error bounds; analytic counterexamples mark the sharp failure thresholds $\varepsilon_F=\gamma^2/(2L)$, index flips at arbitrarily small energy/force errors, and relative barrier error $1$ under vanishing absolute errors. Pillar B distinguishes exact OER criteria, a necessary-and-sufficient physical DRC criterion for independent row and state boxes, a sufficient shared-error DRC criterion, and exact symmetric Volmer–Heyrovsky–Tafel (HER) ranking criteria. The asymmetric HER benchmark uses numerical certification on a fixed grid with a proven Lipschitz remainder. Transfer theorems compose these blocks through free-energy decompositions.

## Trust boundaries

- The 133 public theorems in `lean/FormalChemResearch/MLIPFaithfulness/` (217 public source declarations; 9 private helper theorems) are kernel-checked with zero `sorry`, zero `native_decide`, and only `[propext, Classical.choice, Quot.sound]`; `Audit.lean` carries 133 `#print axioms` entries and the audit reports `nonstandard=0`.
- The benchmark reads literature DFT adsorption free energies (17 OER oxides; 10 HER metals), applies synthetic uniform error boxes, and uses assumed kinetic parameters. It runs no MLIP inference and makes no wet-lab rate claim.
- Molecular-dynamics collapse and collision-free long-time stability are outside scope and are listed as an independent follow-up.

## Verify

```bash
# Lean development and axiom audit (chemlib@v0.29.0 + FormalChem@v0.6.3 + Lean 4.36.0)
lake build FormalChemResearch.MLIPFaithfulness.Main FormalChemResearch.MLIPFaithfulness.Audit

# Repository verification driver (rebuilds Main + Audit and checks every axiom report)
python3 -B scripts/verify.py mlip-mechanism-faithfulness --in-tree-only

# Reproduce the paper PDF (tectonic)
(cd studies/mlip-mechanism-faithfulness/paper && "${TECTONIC:-tectonic}" -X compile main.tex)

# Regenerate the three vector figures from the persisted JSON evidence
python3 -B studies/mlip-mechanism-faithfulness/paper/figures/make_figures.py

# Reproduce the CPU benchmark
PYTHONPATH=studies/mlip-mechanism-faithfulness/tools \
python3 -B -m mlip_faithfulness.cli benchmark \
  --trials 131072 --seed 20261223 \
  --out studies/mlip-mechanism-faithfulness/evidence/benchmark_results.json
```

Compile verification on 2026-12-26: `tectonic -X compile main.tex` exit 0, 0 errors, 0 undefined references/citations, 0 `??` in `pdftotext`; the only warnings are two Underfull `\hbox` notices and a `main.bbl` rerun notice. The local TinyTeX installation lacks `xurl.sty`, so stock `pdflatex` stops at that package; a temporary local shim outside the repository lets `pdflatex` + `bibtex` complete with 0 errors.

## Contents

- `paper/main.tex` — manuscript source (35 pages including complete declaration correspondence).
- `paper/main.pdf` — compiled manuscript.
- `paper/references.bib` — bibliography (10 external references).
- `paper/figures/fig1_architecture.pdf` — end-to-end error-transfer architecture.
- `paper/figures/fig2_certification.pdf` — 131,072-trial coverage and safety benchmark.
- `paper/figures/fig3_counterexamples.pdf` — counterexample and sharpness geometry.
- `paper/figures/make_figures.py` — reproducible vector figure generator reading the JSON evidence directly.
- `evidence/benchmark_results.json` — persisted CPU benchmark results.
- `tools/mlip_faithfulness/` — certifier and benchmark modules with CLI.
- `paper/formalchem-paper.sty` — byte-identical copy of `templates/formalchem-paper.sty`.

## Page guide (`main.pdf`, 35 pages)

- p. 1 Title and abstract; p. 2 Trust boundary and contents; pp. 3–4 Introduction; pp. 4–8 Preliminaries.
- p. 5 Figure 1; p. 8 Pillar A start; p. 13 Pillar B start; p. 21 Transfer start.
- p. 26 CPU benchmark start; p. 27 Table 1 and Discussion; p. 28 Table 2 and Conclusion; p. 29 Figure 2 and Formal Verification; p. 30 Figure 3.
- p. 31 Table 3 and Table 4 start; p. 32 Tables 4 (cont.)–5; p. 33 Tables 6–7; p. 34 Code and data availability and References; p. 35 References (cont.).

## See also

- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Lean sources: [`lean/FormalChemResearch/MLIPFaithfulness/`](../../lean/FormalChemResearch/MLIPFaithfulness/)
- Publication templates: [`templates/README.md`](../../templates/README.md)
