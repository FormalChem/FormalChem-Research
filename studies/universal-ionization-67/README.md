# Unconditional Asymptotic Neutrality with an Explicit Excess: N_c(Z) <= Z + 160 Z^(6/7) for Every Nuclear Charge

Unconditional asymptotic neutrality with an explicit excess: $N_c(Z) \le Z + 160\,Z^{6/7}$ for every nuclear charge $Z \ge 1$. The headline Lean declaration takes only `Z : ℕ` and `1 ≤ Z`.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/UniversalIonization/`](../../lean/Conjectures/UniversalIonization/) · [`lean/Conjectures/UniversalIonization/Stage9Unconditional67/`](../../lean/Conjectures/UniversalIonization/Stage9Unconditional67/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The Stage 9 unconditional suite comprises 15 modules (1,655 lines, 182 declarations); the axiom union over the transitive closure is the standard three. The result does not prove $N_c(Z) \le Z+1$ and does not beat Fefferman-Seco $Z+CZ^{5/7}$ asymptotically.

## Verify

```bash
python3 -B lean/Conjectures/UniversalIonization/Stage9Unconditional67/verify.py .
```

## Contents

- `paper/` — 16-page manuscript source, bibliography and compiled `main.pdf`.
- `evidence/` — certificate scripts and probes; superseded Stage 7/8 design notes and `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`lean/Conjectures/UniversalIonization/`](../../lean/Conjectures/UniversalIonization/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
