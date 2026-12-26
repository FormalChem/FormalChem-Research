# Unconditional Machine-Checked Proof of the Global Perdew-Sun Exact-Exchange Bounds (F_x < 1.174 and C / 2^(1/3) < 0.867) for All Finite-Rank, Trace-Class, and Compact Spectral Densities of Positive Contractions

Unconditional machine-checked proof of the global Perdew-Sun exact-exchange bounds $F_x < 1.174$ and $C/2^{1/3} < 0.867$ for all finite-rank, trace-class, and compact positive contractions (via spectral representations, in extended-real form; no finite-trace or finite Bochner functional is asserted without the stated integrability hypotheses).

In the v4 root library `lean/FormalChemResearch/PerdewSunFx/` (1,235 modules, 87,134 lines, 6,905 theorem declarations including 124 private, 6,781 audited declarations: 9 axiom-free, 6,772 standard-only), the $D=128$ universal certificate is unconditionally closed: $C < 1.091996806736$, unpolarized $C/2^{1/3} < 0.866718439880 < 0.867$, enhancement $F_x < 1.173526710847 < 1.174$. The same library unconditionally proves the sub-120 companion `Sub120.exchange_of_interior` ($C_{\mathrm{pol}} \le 1.1158556$, $F_x < 1.20$) and the exact two-electron constant $C_2 = C_1 > 1.091817185$ (`Sharp.sharp_constant`). The tighter high-resolution $D=512$ companion ($C < 1.091839549855 < 1.091840$, unpolarized $C/2^{1/3} < 0.866593625011$, enhancement $F_x < 1.173357712963$; 3,585-module closure, 3,555 $D=512$ modules plus 30 shared prerequisites, 248,610 audited declarations) is preserved in the immutable archive tags `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive` and was **not re-run in the v4 root library**. The superseded Stage 7C closure ($C < 1.09235112$, 5,237 modules, 122,460 declarations) is preserved in the immutable tag `v2.0-pre-cleanup-archive`.

- **Domain (chemlib):** `QuantumChemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/PerdewSunFx/`](../../lean/FormalChemResearch/PerdewSunFx/) · `workspaces/Stage8Universal/` (archived in tags `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive`; see `workspaces/Stage8Universal.ARCHIVE.md`) · `workspaces/Stage8N2Sharp/` · `workspaces/Stage7CClosure/`
- **Toolchain and upstream libraries:** Lean 4.36.0 · Mathlib v4.36.0 · `chemlib@v0.29.0` · `FormalChem@v0.6.3`
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The v4 root library formalizes [Ye Li’s universal construction and two-electron equality](https://arxiv.org/abs/2612.19596v2) in Lean 4.36.0 at the $D=128$ resolution. The $D=128$ certificate proves $C_{128} < 1.091996806736$, $C_{128}/2^{1/3} < 0.866718439880$, $F_x < 1.173526710847$; `Sharp.sharp_constant` proves $C_2=C_1$ and $C_1 > 1.091817185$ with a Bernstein trial density; `Sub120.exchange_of_interior` proves the earlier sub-120 bound $C_{\mathrm{pol}} \le 1.1158556$ ($F_x < 1.20$). The universal result extends from Slater determinants to finite-rank, countable-rank and trace-class Pauli 1-RDMs and all compact positive contractions $0\le S\le1$ via spectral representations. Extended-real bounds are unconditional; finite Bochner bounds require the stated density hypotheses. The tighter $D=512$ companion ($C_{512}<1.091839549855<1.091840$, $F_x<1.173357712963$; Li’s Eq. S41 gives the slightly tighter $1.091839180624$) re-encodes Li’s rational Gram factors and checks a new piecewise-quintic Bernstein profile and its error budget; it is preserved in the immutable archive tags `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive` and was not re-run in the v4 root library. Sharp attainment at $C_1$ for $N\ge3$ and all compact positive contractions remains open, as does the many-body Lieb–Oxford constant.

## Verify

In-tree (v4 root library, 1,235 modules, 6,905 theorem declarations including 124 private, 6,781 audited declarations):

```bash
lake build FormalChemResearch.PerdewSunFx.Main FormalChemResearch.PerdewSunFx.Audit
python3 -B scripts/verify.py perdew-sun-exact-exchange --in-tree-only
```

The archived companions keep their own drivers. `workspaces/Stage8Universal/` (3,768 files, 92 MB) is archived in the tags `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive`; see `workspaces/Stage8Universal.ARCHIVE.md`. Restore it before running the archived Stage 8 universal commands:

```bash
git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal
python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify.py .lake/packages
python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify_d512.py .lake/packages -j 6
```

`scripts/verify.py perdew-sun-exact-exchange` validates the complete 3,768-file archived set before running those commands and refuses a missing or partial restore; `--in-tree-only` runs only the v4 root-library command above. The preserved verification records are [`evidence/Stage8Universal/Verification.txt`](evidence/Stage8Universal/Verification.txt) (D=128) and [`evidence/Stage8Universal/Verification.D512.txt`](evidence/Stage8Universal/Verification.D512.txt) (D=512).

`workspaces/SchurPSD/lean/` is registered as `audit_prebuilt`: its `verify_all.sh` audits against prebuilt `.olean` artifacts and is not an unconditional from-scratch in-tree rerun.

## Contents

- `paper/` — 30-page manuscript source, bibliography and compiled `main.pdf`.
- `workspaces/` — `Stage8N2Sharp/`, `SchurPSD/lean/` (`audit_prebuilt`, requires prebuilt `.olean` artifacts), and `Stage7CClosure/TraceClass.lean`; `Stage8Universal/` (including `D512/`, 3,768 files, 92 MB) is archived in the tags `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive` with sibling pointer `workspaces/Stage8Universal.ARCHIVE.md`; the superseded bulk Stage 7C closure and `Stage7BridgeRepair/` analytic bridge are preserved in the tag `v2.0-pre-cleanup-archive`.
- `evidence/` — Schur PSD certificates, replay records, audit artifacts, and the preserved Stage 8 verification records `Stage8Universal/Verification.txt` (D=128) and `Stage8Universal/Verification.D512.txt` (D=512); superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

See also the v4 root library [`lean/FormalChemResearch/PerdewSunFx/`](../../lean/FormalChemResearch/PerdewSunFx/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
