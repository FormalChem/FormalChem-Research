# Quantitative Hohenberg-Kohn Inversion for Three-Dimensional Coulomb Systems: An Essential-Spectrum Theory of Pure-State v-Representability

Quantitative Hohenberg-Kohn inversion for three-dimensional Coulomb systems: an essential-spectrum theory of pure-state $v$-representability. The paper develops the response theory, global ensemble $v$-representability on the three-dimensional torus, and a pure-state diffeomorphism for interacting two-electron singlets.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Lean Cert + Analytic Paper
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/CoulombHKVRep/`](../../lean/FormalChemResearch/CoulombHKVRep/)
- **Toolchain and upstream libraries:** Lean 4.36.0 · Mathlib v4.36.0 · `chemlib@v0.29.0` · `FormalChem@v0.6.3`
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

A kernel-verified Lean 4 certificate suite (233 audited declarations across 17 modules: 6 axiom-free and 227 on the standard axioms; 239 theorem and lemma declarations in total (including 46 private helper declarations; 193 public), 4,928 lines) accompanies the analytic continuum PDE development. The continuum PDE pillars are proved in the paper; the representability regimes left open are classified in `evidence/docs/DERIVATION.md` §4.5 and Sections 9--11 of the paper.

## Verify

```bash
lake build FormalChemResearch.CoulombHKVRep.Main FormalChemResearch.CoulombHKVRep.Audit
python3 -B scripts/verify.py coulomb-hk-vrep --in-tree-only
```

## Contents

- `paper/` — 59-page manuscript source, figures and compiled `main.pdf`.
- `evidence/` — derivation notes, handoff specification, numerical scripts and logs, and superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/FormalChemResearch/CoulombHKVRep/`](../../lean/FormalChemResearch/CoulombHKVRep/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
