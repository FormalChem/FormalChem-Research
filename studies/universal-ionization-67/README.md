# Unconditional Asymptotic Neutrality with an Explicit Excess: N_c(Z) <= Z + 160 Z^(6/7) for Every Nuclear Charge

Unconditional asymptotic neutrality with an explicit excess: $N_c(Z) \le Z + 160\,Z^{6/7}$ for every nuclear charge $Z \ge 1$. The headline Lean declaration takes only `Z : ℕ` and `1 ≤ Z`.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/UniversalIonization/`](../../lean/FormalChemResearch/UniversalIonization/) (entry points [`Main.lean`](../../lean/FormalChemResearch/UniversalIonization/Main.lean) and [`Audit.lean`](../../lean/FormalChemResearch/UniversalIonization/Audit.lean); the 15 Stage 9 modules are in [`Neutrality/`](../../lean/FormalChemResearch/UniversalIonization/Neutrality/))
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The native study under `lean/FormalChemResearch/UniversalIonization/` comprises **727 modules, 229,326 lines, and 9,133 theorem/lemma declarations** on Lean 4.36.0, Mathlib v4.36.0, `chemlib@v0.29.0`, and `FormalChem@v0.6.3`. It directly consumes upstream `Chemlib.QuantumChemistry.Operators.HamiltonianClass`, `Chemlib.QuantumChemistry.HydrogenSpectrum`, and `FormalChem.QuantumChemistry.VirialTheorem` (together with `Chemlib.QuantumChemistry.VariationalPrinciple` and `FormalChem.QuantumChemistry.{CoordinateScaling.Dilation,ThomasFermi.Energy}`).

The 15-module Stage 9 unconditional suite now lives in `Neutrality/` (1,687 lines, 93 declarations); `Audit.lean` audits **238 public declarations**, all using only the standard axioms `{propext, Classical.choice, Quot.sound}`. The result does not prove $N_c(Z) \le Z+1$ and does not beat Fefferman-Seco $Z+CZ^{5/7}$ asymptotically.

## Verify

```bash
lake build FormalChemResearch.UniversalIonization.Main FormalChemResearch.UniversalIonization.Audit
python3 -B scripts/verify.py universal-ionization-67 --in-tree-only
```

## Contents

- `paper/` — manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — certificate scripts and probes; superseded Stage 7/8 design notes and `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

- Lean sources: [`lean/FormalChemResearch/UniversalIonization/`](../../lean/FormalChemResearch/UniversalIonization/)
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
