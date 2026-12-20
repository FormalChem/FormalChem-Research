# Unconditional Machine-Checked Proof of the Global Perdew-Sun Exact-Exchange Bounds (F_x < 1.174 and C / 2^(1/3) < 0.867)

Unconditional machine-checked proof of the global Perdew-Sun exact-exchange bounds $F_x < 1.174$ and $C/2^{1/3} < 0.867$ for all finite-rank, trace-class, and compact one-body density matrices. Stage 7C closes $C < 1.09235112$ over 5,237 Lean 4.36.0 modules (122,460 audited declarations); the merged Stage 8 developments are archived alongside it: `Stage8N2Sharp` (sharp two-electron bound) and `Stage8Universal` (universal $D=128$ profile proof, $C < 1.091996806736$).

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/PerdewSunFx/`](../../lean/Conjectures/PerdewSunFx/) · [`workspaces/Stage7CClosure/`](workspaces/Stage7CClosure/) · [`workspaces/Stage8N2Sharp/`](workspaces/Stage8N2Sharp/) · [`workspaces/Stage8Universal/`](workspaces/Stage8Universal/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Stage 7C proves the full-rank and compact-operator bound with standard axioms only and zero external numerical oracles. Stage 8 universal phase 1 is an unconditional pure Lean 4.36.0 proof with $C < 1.091996806736$. Sharp attainment at $C_1$ for $N \ge 3$ and the many-body Lieb-Oxford constant remain open.

## Verify

```bash
python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure/verify.py .lake/packages
python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8N2Sharp/verify.py .lake/packages
python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify.py .lake/packages
```

## Contents

- `paper/` — 19-page manuscript source, bibliography and compiled `main.pdf`.
- `workspaces/` — `Stage7CClosure/`, `Stage8N2Sharp/`, `Stage8Universal/`, `SchurPSD/lean/`, and `Stage7BridgeRepair/`.
- `evidence/` — Schur PSD certificates and replay records, historical `paper_archive/`, and audit artifacts.

## See also

See also the root-Lake companion suite [`lean/Conjectures/PerdewSunFx/`](../../lean/Conjectures/PerdewSunFx/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
