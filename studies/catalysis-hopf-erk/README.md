# Tristability and Five Positive Steady States in the Full ERK Dual-Site Phosphorylation Network: Disproof of Conjecture 5.10

Tristability and five positive steady states in the full ERK dual-site phosphorylation network: disproof of Conjecture 5.10 and a complete Lean 4 formalization. An explicit rate vector gives five positive steady states, three of them stable.

- **Domain (chemlib):** `Kinetics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/CatalysisHopfERK/`](../../lean/FormalChemResearch/CatalysisHopfERK/) ([`Main.lean`](../../lean/FormalChemResearch/CatalysisHopfERK/Main.lean), [`Audit.lean`](../../lean/FormalChemResearch/CatalysisHopfERK/Audit.lean))
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Proven upper bounds show the exact maximum is $(5,3)$; the $k_{\mathrm{on}} = 0$ sub-network meets its predicted $(3,2)$. The ERK development comprises 69 modules (5,258 lines; 239 theorem and lemma declarations, of which 237 public theorems are audited by `#print axioms` and 2 are private helpers) with 11 exported main theorems, built natively on `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0` with zero `sorry` and only the standard three axioms. For the two full-network saddles ($u_2,u_4$) and the one $k_{\mathrm{on}}=0$ saddle ($u_2$), the corresponding Lean theorems prove `IndexOne` under the original root-interval and `poly u = 0` hypotheses: exactly one eigenvalue has positive real part, no imaginary-axis eigenvalue, and eight have negative real part, all counted with algebraic multiplicity. The Hurwitz-to-nonlinear-LAS implication, attraction basins, hysteresis, and other global dynamics remain outside the Lean formalization.

## Verify

```bash
lake build FormalChemResearch.CatalysisHopfERK.Main FormalChemResearch.CatalysisHopfERK.Audit
python3 -B scripts/verify.py catalysis-hopf-erk --in-tree-only
```

## Contents

- `paper/` — 16-page manuscript source, figure and table sources, bibliography and compiled `main.pdf`.
- No `evidence/` directory is distributed; superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`lean/FormalChemResearch/CatalysisHopfERK/`](../../lean/FormalChemResearch/CatalysisHopfERK/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
