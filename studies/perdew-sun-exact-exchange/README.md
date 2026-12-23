# Unconditional Machine-Checked Proof of the Global Perdew-Sun Exact-Exchange Bounds (F_x < 1.174 and C / 2^(1/3) < 0.867) for All Finite-Rank, Trace-Class, and Compact Spectral Densities of Positive Contractions

Unconditional machine-checked proof of the global Perdew-Sun exact-exchange bounds $F_x < 1.174$ and $C/2^{1/3} < 0.867$ for all finite-rank, trace-class, and compact positive contractions (via spectral representations, in extended-real form; no finite-trace or finite Bochner functional is asserted without the stated integrability hypotheses). Stage 8 closes $C < 1.091839549855 < 1.091840$ (unpolarized $C/2^{1/3} < 0.866593625011$, enhancement $F_x < 1.173357712963$) over a 3,585-module pure Lean 4.36.0 closure (3,555 $D=512$ modules plus 30 shared prerequisites; 248,610 audited declarations), together with the intermediate $D=128$ bound $C < 1.091996806736$ (204 Stage 8 modules, 21,498 declarations) and the exact two-electron constant $C_2 = C_1 > 1.091817185$ (`Stage8N2Sharp`, 19 modules, 476 declarations). The superseded Stage 7C closure ($C < 1.09235112$, 5,237 modules, 122,460 declarations) is preserved in the immutable tag `v2.0-pre-cleanup-archive`.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/PerdewSunFx/`](../../lean/Conjectures/PerdewSunFx/) · `workspaces/Stage8Universal/` (archived in tag `v3.0-pre-overhaul-archive`; see [`workspaces/Stage8Universal.ARCHIVE.md`](workspaces/Stage8Universal.ARCHIVE.md)) · [`workspaces/Stage8N2Sharp/`](workspaces/Stage8N2Sharp/) · [`workspaces/Stage7CClosure/`](workspaces/Stage7CClosure/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Stage 8 proves, in pure Lean 4.36.0 with standard axioms only and zero external numerical oracles, strict rational upper bounds (`limit`) on the real Stage 8 constant $C_D = \mathrm{cost}\,\alpha_D\,I_D = \alpha_D + 2\pi I_D / \alpha_D^2$: the universal all-rank and compact-operator bound $C_{512} < 1091839549855 / 10^{12} = 1.091839549855 < 1.091840$ ($D=512$, $F_x < 1.173357712963 < 1.17335772$), matching Ye Li's six-decimal rounded headline ($\le 1.091840$; eq. S41 gives $1.091839180624$) while covering all compact positive contractions $0 \le S \le 1$ via their spectral representations, in extended-real form (no finite-trace or finite Bochner functional is asserted without the stated integrability hypotheses). `Stage8N2Sharp` proves the exact two-electron sharp constant $C_2 = C_1 > 1.091817185$ for orthonormal complex orbital pairs via the equal-diagonal reduction `fillmore3D` (orthogonally reducing a trace-2 real symmetric $3 \times 3$ matrix to have all three diagonal entries equal to $2/3$). Sharp attainment at $C_1$ for $N \ge 3$ and all compact $0 \le T \le 1$, the remaining gap $1.091839549855 - C_1 \approx 2.24 \times 10^{-5}$, and the many-body Lieb-Oxford constant remain open.

## Verify

In-tree (`Stage8N2Sharp`, 19 modules):

```bash
python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8N2Sharp/verify.py .lake/packages
```

`workspaces/Stage8Universal/` (3,768 files, 92 MB) is archived in the tag
`v3.0-pre-overhaul-archive`; see [`workspaces/Stage8Universal.ARCHIVE.md`](workspaces/Stage8Universal.ARCHIVE.md).
Restore it before running the Stage 8 universal commands:

```bash
git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal
python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify.py .lake/packages
python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify_d512.py .lake/packages -j 6
```

`scripts/verify.py perdew-sun-exact-exchange` validates the complete 3,768-file
set before starting and refuses a missing or partial restore; `--in-tree-only`
runs only the Stage8N2Sharp command. The preserved verification records are
[`evidence/Stage8Universal/Verification.txt`](evidence/Stage8Universal/Verification.txt) (D=128)
and [`evidence/Stage8Universal/Verification.D512.txt`](evidence/Stage8Universal/Verification.D512.txt) (D=512).

`workspaces/SchurPSD/lean/` is registered as `audit_prebuilt`: its
`verify_all.sh` audits against prebuilt `.olean` artifacts and is not an
unconditional from-scratch in-tree rerun.

## Contents

- `paper/` — 26-page manuscript source, bibliography and compiled `main.pdf`.
- `workspaces/` — `Stage8N2Sharp/`, `SchurPSD/lean/` (`audit_prebuilt`, requires prebuilt `.olean` artifacts), and `Stage7CClosure/TraceClass.lean`; `Stage8Universal/` (including `D512/`, 3,768 files, 92 MB) is archived in the tag `v3.0-pre-overhaul-archive` with sibling pointer `workspaces/Stage8Universal.ARCHIVE.md`; the superseded bulk Stage 7C closure and `Stage7BridgeRepair/` analytic bridge are preserved in the tag `v2.0-pre-cleanup-archive`.
- `evidence/` — Schur PSD certificates, replay records, audit artifacts, and the preserved Stage 8 verification records `Stage8Universal/Verification.txt` (D=128) and `Stage8Universal/Verification.D512.txt` (D=512); superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

See also the root-Lake companion suite [`lean/Conjectures/PerdewSunFx/`](../../lean/Conjectures/PerdewSunFx/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
